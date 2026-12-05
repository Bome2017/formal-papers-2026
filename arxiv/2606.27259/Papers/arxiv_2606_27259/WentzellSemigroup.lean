module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27259.SemigroupOperators
public import Papers.arxiv_2606_27259.WentzellComplex
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import PaperLib.Analysis.SectorialCalculus.Generation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Papers.arxiv_2606_27259.WentzellResolvent
import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Unrestricted-Parameter Wentzell Semigroup Generation on `[0, L]`

This file proves strongly continuous semigroup generation and right-half-line resolvent bounds for
`wentzellHalfLaplacian L κ βL γL hL` on `C([0, L], ℝ)` for arbitrary real boundary parameters
`βL, γL : ℝ` (removing the `0 ≤ βL` restriction used for unweighted `M = 1` contraction bounds in
`SemigroupOperators.lean`), under standard Lean axioms (`arXiv:2606.27259v1`).

## Main declarations

* `exists_semigroup_wentzellHalfLaplacian`: `wentzellHalfLaplacian L κ βL γL hL` generates a
  strongly continuous semigroup on `C([0, L], ℝ)` for all `L > 0`, `κ ≥ 0`, and `βL, γL : ℝ`.
* `mem_resolventSet_wentzellHalfLaplacian`: every `λ > wentzellResolventAbscissa L κ βL γL` lies
  in the resolvent set of `wentzellHalfLaplacian L κ βL γL hL`.
* `norm_resolvent_wentzellHalfLaplacian_le`: uniform bound `‖R(λ, A)‖ ≤ 18 / λ` above
  `wentzellResolventAbscissa`.
* `exists_resolvent_bound_wentzellHalfLaplacian`: exponential-growth resolvent bound on `(ω, ∞)`.

## Source correspondence

* Section 3.5 of `main.tex` (lines 1495--1514,
  `remark:wentzell_extension_compact`; cf. lines 777--783).
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff NNReal

namespace Papers.arxiv_2606_27259

private lemma completeSpace_continuousMap_Icc_real (L : ℝ) :
    CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) L) ℝ).completeSpace

private lemma completeSpace_continuousMap_Icc_complex (L : ℝ) :
    CompleteSpace C(Set.Icc (0 : ℝ) L, ℂ) :=
  (ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) L) ℂ).completeSpace

private def ofRealCM (L : ℝ) : C(Set.Icc (0 : ℝ) L, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) L, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
    1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      simpa using f.norm_coe_le_norm x)

private def reCM (L : ℝ) : C(Set.Icc (0 : ℝ) L, ℂ) →L[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
    1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      exact (Complex.abs_re_le_norm (f x)).trans (f.norm_coe_le_norm x))

private def imCM (L : ℝ) : C(Set.Icc (0 : ℝ) L, ℂ) →L[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
    1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      exact (Complex.abs_im_le_norm (f x)).trans (f.norm_coe_le_norm x))

private def conjCM (L : ℝ) : C(Set.Icc (0 : ℝ) L, ℂ) →L[ℝ] C(Set.Icc (0 : ℝ) L, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => starRingEnd ℂ (f x), Complex.continuous_conj.comp f.continuous⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun c f => by ext; simp [Complex.real_smul] }
    1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro x
      simpa [Complex.norm_conj] using f.norm_coe_le_norm x)

private def conjCLE (L : ℝ) : C(Set.Icc (0 : ℝ) L, ℂ) ≃L[ℝ] C(Set.Icc (0 : ℝ) L, ℂ) where
  toLinearEquiv :=
    { toFun := conjCM L
      invFun := conjCM L
      map_add' := (conjCM L).map_add
      map_smul' := (conjCM L).map_smul
      left_inv := fun f => by ext; simp [conjCM]
      right_inv := fun f => by ext; simp [conjCM] }
  continuous_toFun := (conjCM L).continuous
  continuous_invFun := (conjCM L).continuous

@[simp] private lemma ofRealCM_apply {L : ℝ} (f : C(Set.Icc (0 : ℝ) L, ℝ))
    (x : Set.Icc (0 : ℝ) L) : ofRealCM L f x = (f x : ℂ) := rfl

@[simp] private lemma reCM_apply {L : ℝ} (f : C(Set.Icc (0 : ℝ) L, ℂ))
    (x : Set.Icc (0 : ℝ) L) : reCM L f x = (f x).re := rfl

@[simp] private lemma imCM_apply {L : ℝ} (f : C(Set.Icc (0 : ℝ) L, ℂ))
    (x : Set.Icc (0 : ℝ) L) : imCM L f x = (f x).im := rfl

@[simp] private lemma conjCLE_apply {L : ℝ} (f : C(Set.Icc (0 : ℝ) L, ℂ))
    (x : Set.Icc (0 : ℝ) L) : conjCLE L f x = starRingEnd ℂ (f x) := rfl

@[simp] private lemma reCM_ofRealCM (L : ℝ) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    reCM L (ofRealCM L f) = f := by ext x; simp

@[simp] private lemma conjCLE_ofRealCM (L : ℝ) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
    conjCLE L (ofRealCM L f) = ofRealCM L f := by ext x; simp

@[simp] private lemma conjCLE_conjCLE (L : ℝ) (f : C(Set.Icc (0 : ℝ) L, ℂ)) :
    conjCLE L (conjCLE L f) = f := by ext x; simp

private lemma decomp_complexCM (L : ℝ) (g : C(Set.Icc (0 : ℝ) L, ℂ)) :
    g = ofRealCM L (reCM L g) + Complex.I • ofRealCM L (imCM L g) := by
  ext x; simp [mul_comm Complex.I, Complex.re_add_im]

private lemma eq_ofRealCM_reCM_of_conjCLE_eq {L : ℝ} {g : C(Set.Icc (0 : ℝ) L, ℂ)}
    (hg : conjCLE L g = g) : ofRealCM L (reCM L g) = g := by
  ext x
  have hx := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℂ) => (f x).im) hg
  simp only [conjCLE_apply, Complex.conj_im] at hx
  have him : (g x).im = 0 := by linarith
  exact Complex.ext rfl him.symm

private lemma iteratedDerivWithin_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ} (hL : 0 < L) (T : E →L[ℝ] F) :
    ∀ (n : ℕ) {φ : ℝ → E}, ContDiffOn ℝ n φ (Set.Icc 0 L) →
      ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) L →
        iteratedDerivWithin n (fun t => T (φ t)) (Set.Icc 0 L) x =
          T (iteratedDerivWithin n φ (Set.Icc 0 L) x)
  | 0, φ, _, x, _ => by simp [iteratedDerivWithin_zero]
  | n + 1, φ, hφ, x, hx => by
    have hs := uniqueDiffOn_Icc hL
    have hφn : ContDiffOn ℝ n φ (Set.Icc 0 L) :=
      hφ.of_le (by exact_mod_cast Nat.le_succ n)
    have hcongr : Set.EqOn (iteratedDerivWithin n (fun t => T (φ t)) (Set.Icc 0 L))
        (fun t => T (iteratedDerivWithin n φ (Set.Icc 0 L) t)) (Set.Icc 0 L) :=
      fun _ hy => iteratedDerivWithin_comp_clm hL T n hφn hy
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr hcongr (hcongr hx)]
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin n φ (Set.Icc 0 L))
        (Set.Icc 0 L) x :=
      hφ.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n) hs x hx
    exact (T.hasFDerivAt.comp_hasDerivWithinAt x hdiff.hasDerivWithinAt).derivWithin (hs x hx)

private lemma ofRealCM_mem_complexDomain {L κ βL γL : ℝ} (hL : 0 < L)
    {f : C(Set.Icc (0 : ℝ) L, ℝ)} (hf : f ∈ (wentzellHalfLaplacian L κ βL γL hL).domain) :
    ofRealCM L f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain := by
  rw [mem_wentzellHalfLaplacian_domain_iff] at hf
  rw [mem_wentzellComplexHalfLaplacian_domain_iff]
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  have heq : Set.EqOn (extIccC hL (ofRealCM L f))
      (fun x => Complex.ofRealCLM (extIcc hL f x)) (Set.Icc 0 L) := fun x hx => by
    dsimp only; rw [extIccC_apply hL _ hx, extIcc_apply hL _ hx]; rfl
  have d_eq (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      iteratedDerivWithin n (extIccC hL (ofRealCM L f)) (Set.Icc 0 L) x =
        ((iteratedDerivWithin n (extIcc hL f) (Set.Icc 0 L) x : ℝ) : ℂ) := by
    rw [iteratedDerivWithin_congr heq hx]
    exact iteratedDerivWithin_comp_clm hL Complex.ofRealCLM n (hf.1.of_le hn) hx
  refine ⟨?_, ?_, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hf.1).congr heq
  · rw [d_eq 1 one_le_two h0m, d_eq 2 le_rfl h0m, hf.2.1]; push_cast; rfl
  · rw [d_eq 1 one_le_two hLm, d_eq 2 le_rfl hLm, ofRealCM_apply]
    have hbc := congrArg (fun r : ℝ => (r : ℂ)) hf.2.2
    simpa [add_assoc] using hbc

private lemma ofRealCM_complex_apply {L κ βL γL : ℝ} (hL : 0 < L)
    {f : C(Set.Icc (0 : ℝ) L, ℝ)} (hf : f ∈ (wentzellHalfLaplacian L κ βL γL hL).domain) :
    wentzellComplexHalfLaplacian L κ βL γL hL ⟨ofRealCM L f, ofRealCM_mem_complexDomain hL hf⟩ =
      ofRealCM L (wentzellHalfLaplacian L κ βL γL hL ⟨f, hf⟩) := by
  rw [mem_wentzellHalfLaplacian_domain_iff] at hf
  ext x
  rw [wentzellComplexHalfLaplacian_apply, ofRealCM_apply, wentzellHalfLaplacian_apply]
  have heq : Set.EqOn (extIccC hL (ofRealCM L f))
      (fun t => Complex.ofRealCLM (extIcc hL f t)) (Set.Icc 0 L) := fun t ht => by
    dsimp only; rw [extIccC_apply hL _ ht, extIcc_apply hL _ ht]; rfl
  have hd := iteratedDerivWithin_comp_clm hL Complex.ofRealCLM 2 hf.1 x.2
  rw [iteratedDerivWithin_congr heq x.2, hd]; simp

private lemma reCM_mem_realDomain {L κ βL γL : ℝ} (hL : 0 < L)
    {f : C(Set.Icc (0 : ℝ) L, ℝ)}
    (hf : ofRealCM L f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain) :
    f ∈ (wentzellHalfLaplacian L κ βL γL hL).domain := by
  rw [mem_wentzellComplexHalfLaplacian_domain_iff] at hf
  rw [mem_wentzellHalfLaplacian_domain_iff]
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  have heq : Set.EqOn (extIcc hL f)
      (fun x => Complex.reCLM (extIccC hL (ofRealCM L f) x)) (Set.Icc 0 L) := fun x hx => by
    dsimp only; rw [extIcc_apply hL _ hx, extIccC_apply hL _ hx]; rfl
  have hc2 : ContDiffOn ℝ 2 (extIcc hL f) (Set.Icc 0 L) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hf.1).congr heq
  have d_eq (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      iteratedDerivWithin n (extIcc hL f) (Set.Icc 0 L) x =
        (iteratedDerivWithin n (extIccC hL (ofRealCM L f)) (Set.Icc 0 L) x).re := by
    rw [iteratedDerivWithin_congr heq hx]
    exact iteratedDerivWithin_comp_clm hL Complex.reCLM n (hf.1.of_le hn) hx
  refine ⟨hc2, ?_, ?_⟩
  · rw [d_eq 1 one_le_two h0m, d_eq 2 le_rfl h0m, hf.2.1]; simp
  · rw [d_eq 1 one_le_two hLm, d_eq 2 le_rfl hLm]
    have hbc := congrArg Complex.re hf.2.2
    simpa [ofRealCM_apply, Complex.add_re, Complex.mul_re] using hbc

private lemma conjCLE_mem_complexDomain_iff {L κ βL γL : ℝ} (hL : 0 < L)
    (f : C(Set.Icc (0 : ℝ) L, ℂ)) :
    conjCLE L f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain ↔
      f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain := by
  suffices h : ∀ g : C(Set.Icc (0 : ℝ) L, ℂ),
      g ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain →
      conjCLE L g ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain by
    refine ⟨fun hg => ?_, h f⟩
    simpa only [conjCLE_conjCLE] using h (conjCLE L f) hg
  intro g hg
  rw [mem_wentzellComplexHalfLaplacian_domain_iff] at hg ⊢
  obtain ⟨hg, hg0, hgL⟩ := hg
  have h0m := Set.left_mem_Icc.mpr hL.le; have hLm := Set.right_mem_Icc.mpr hL.le
  have heq : Set.EqOn (extIccC hL (conjCLE L g))
      (fun x => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (extIccC hL g x)) (Set.Icc 0 L) := fun x hx => by
    dsimp only; rw [extIccC_apply hL _ hx, extIccC_apply hL _ hx]; rfl
  have d_eq (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) L) :
      iteratedDerivWithin n (extIccC hL (conjCLE L g)) (Set.Icc 0 L) x =
        starRingEnd ℂ (iteratedDerivWithin n (extIccC hL g) (Set.Icc 0 L) x) := by
    rw [iteratedDerivWithin_congr heq hx]
    exact iteratedDerivWithin_comp_clm hL (Complex.conjCLE : ℂ →L[ℝ] ℂ) n (hg.of_le hn) hx
  refine ⟨?_, ?_, ?_⟩
  · exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hg).congr heq
  · rw [d_eq 1 one_le_two h0m, d_eq 2 le_rfl h0m, hg0]; simp
  · rw [d_eq 1 one_le_two hLm, d_eq 2 le_rfl hLm, conjCLE_apply]
    have h2 : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_ofReal 2
    have hbc := congrArg (starRingEnd ℂ) hgL
    simpa [map_add, map_mul, h2] using hbc

private lemma conjCLE_complex_apply {L κ βL γL : ℝ} (hL : 0 < L)
    (f : C(Set.Icc (0 : ℝ) L, ℂ))
    (hf : f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain) :
    wentzellComplexHalfLaplacian L κ βL γL hL
        ⟨conjCLE L f, (conjCLE_mem_complexDomain_iff hL f).mpr hf⟩ =
      conjCLE L (wentzellComplexHalfLaplacian L κ βL γL hL ⟨f, hf⟩) := by
  have hf_mem := (mem_wentzellComplexHalfLaplacian_domain_iff L κ βL γL hL f).mp hf
  ext x
  rw [wentzellComplexHalfLaplacian_apply, conjCLE_apply, wentzellComplexHalfLaplacian_apply]
  have heq : Set.EqOn (extIccC hL (conjCLE L f))
      (fun t => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (extIccC hL f t)) (Set.Icc 0 L) := fun t ht => by
    dsimp only; rw [extIccC_apply hL _ ht, extIccC_apply hL _ ht]; rfl
  rw [iteratedDerivWithin_congr heq x.2,
    iteratedDerivWithin_comp_clm hL (Complex.conjCLE : ℂ →L[ℝ] ℂ) 2 hf_mem.1 x.2]
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_ofReal 2
  simp [map_mul, h2]

private lemma dense_wentzellComplex_domain (L κ βL γL : ℝ) (hL : 0 < L) :
    Dense ((wentzellComplexHalfLaplacian L κ βL γL hL).domain :
      Set C(Set.Icc (0 : ℝ) L, ℂ)) := by
  rw [Metric.dense_iff]; intro g ε hε
  obtain ⟨u, hu_dist, hu_mem⟩ :=
    Metric.dense_iff.mp (dense_wentzellHalfLaplacian_domain L κ βL γL hL)
      (reCM L g) (ε / 2) (half_pos hε)
  obtain ⟨v, hv_dist, hv_mem⟩ :=
    Metric.dense_iff.mp (dense_wentzellHalfLaplacian_domain L κ βL γL hL)
      (imCM L g) (ε / 2) (half_pos hε)
  let f := ofRealCM L u + Complex.I • ofRealCM L v
  have hf_mem : f ∈ (wentzellComplexHalfLaplacian L κ βL γL hL).domain :=
    Submodule.add_mem _ (ofRealCM_mem_complexDomain hL hu_mem)
      (Submodule.smul_mem _ _ (ofRealCM_mem_complexDomain hL hv_mem))
  refine ⟨f, ?_, hf_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖f - g‖
      = ‖(ofRealCM L u - ofRealCM L (reCM L g)) +
          Complex.I • (ofRealCM L v - ofRealCM L (imCM L g))‖ := by
        congr 1
        dsimp only [f]
        nth_rw 1 [decomp_complexCM L g]
        ext x; simp; ring
    _ ≤ ‖ofRealCM L (u - reCM L g)‖ + ‖Complex.I • ofRealCM L (v - imCM L g)‖ := by
        rw [← (ofRealCM L).map_sub, ← (ofRealCM L).map_sub]
        exact norm_add_le _ _
    _ = ‖u - reCM L g‖ + ‖v - imCM L g‖ := by
        have hnorm_ofReal (w : C(Set.Icc (0 : ℝ) L, ℝ)) : ‖ofRealCM L w‖ = ‖w‖ := by
          apply le_antisymm
          · have hop : ‖ofRealCM L‖ ≤ 1 := by
              dsimp only [ofRealCM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
            exact ((ofRealCM L).le_opNorm w).trans
              (by simpa using mul_le_mul_of_nonneg_right hop (norm_nonneg w))
          · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
            intro x
            simpa using (ofRealCM L w).norm_coe_le_norm x
        rw [norm_smul, Complex.norm_I, one_mul, hnorm_ofReal, hnorm_ofReal]
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm])
    _ = ε := add_halves ε

private lemma exists_complex_semigroup_wentzell {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) :
    ∃ (S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℂ))
      (hS : S.IsComplexLinear),
      S.IsAnalyticSemigroup hS ∧
        S.complexGenerator hS = wentzellComplexHalfLaplacian L κ βL γL hL := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℂ) := completeSpace_continuousMap_Icc_complex L
  let G := wentzellComplexHalfLaplacian L κ βL γL hL
  have hres : {z : ℂ | wentzellResolventAbscissa L κ βL γL < z.re} ⊆ G.resolventSet := fun z hz =>
    (isResolventAt_wentzellComplex hL hκ hz).choose_spec.1.mem_resolventSet
  have hbd : ∃ M : ℝ, ∀ z : ℂ, wentzellResolventAbscissa L κ βL γL < z.re →
      ‖z • G.resolvent z‖ ≤ M := ⟨18, fun z hz => by
    obtain ⟨R, hR, hRbd⟩ := isResolventAt_wentzellComplex hL hκ hz
    rwa [LinearPMap.resolvent_eq_of_isResolventAt hR]⟩
  open TauCeti.Semigroups.StronglyContinuousSemigroup in
  exact exists_stronglyContinuousSemigroup_isAnalyticSemigroup_of_re_gt
    (dense_wentzellComplex_domain L κ βL γL hL) hres hbd

/-- **Unrestricted-parameter Wentzell semigroup generation**: for every `0 < L`, `0 ≤ κ`, and
arbitrary real parameters `βL, γL : ℝ`, `wentzellHalfLaplacian L κ βL γL hL` is the
infinitesimal generator of a strongly continuous semigroup on `C([0, L], ℝ)`. -/
theorem exists_semigroup_wentzellHalfLaplacian {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ),
      S.generator = wentzellHalfLaplacian L κ βL γL hL := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc_real L
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℂ) := completeSpace_continuousMap_Icc_complex L
  obtain ⟨Sℂ, hSℂ, _, hGen⟩ := exists_complex_semigroup_wentzell (L := L) (κ := κ) (βL := βL)
    (γL := γL) hL hκ
  let G := wentzellComplexHalfLaplacian L κ βL γL hL
  have hGenR : Sℂ.generator = G.restrictScalars ℝ := by
    rw [← Sℂ.complexGenerator_restrictScalars hSℂ, hGen]
  have hdom : ∀ g, conjCLE L g ∈ Sℂ.domain ↔ g ∈ Sℂ.domain := fun g => by
    rw [Sℂ.mem_domain_iff_of_generator_eq_restrictScalars hGenR,
      Sℂ.mem_domain_iff_of_generator_eq_restrictScalars hGenR]
    exact conjCLE_mem_complexDomain_iff hL g
  have hcomm : ∀ (g : C(Set.Icc (0 : ℝ) L, ℂ)) (hg : g ∈ Sℂ.generator.domain),
      Sℂ.generator
          ⟨conjCLE L g, by rw [Sℂ.generator_domain, hdom, ← Sℂ.generator_domain]; exact hg⟩ =
        conjCLE L (Sℂ.generator ⟨g, hg⟩) := fun g hg => by
    have hgG : g ∈ G.domain :=
      (Sℂ.mem_domain_iff_of_generator_eq_restrictScalars hGenR).mp
        (by rwa [Sℂ.generator_domain] at hg)
    have hcgG : conjCLE L g ∈ G.domain := (conjCLE_mem_complexDomain_iff hL g).mpr hgG
    rw [LinearPMap.congr_fun_restrictScalars ℝ hGenR _ hcgG,
      LinearPMap.congr_fun_restrictScalars ℝ hGenR hg hgG]
    exact conjCLE_complex_apply hL g hgG
  have hconj (t : ℝ≥0) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
      ofRealCM L (reCM L (Sℂ t (ofRealCM L f))) = Sℂ t (ofRealCM L f) := by
    refine eq_ofRealCM_reCM_of_conjCLE_eq ?_
    calc conjCLE L (Sℂ t (ofRealCM L f))
        = Sℂ t (conjCLE L (ofRealCM L f)) :=
          (Sℂ.map_comm_of_generator_comm (conjCLE L) hdom hcomm t (ofRealCM L f)).symm
      _ = Sℂ t (ofRealCM L f) := by rw [conjCLE_ofRealCM]
  have hconj_real (t : ℝ) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
      ofRealCM L (reCM L (Sℂ.realOperator t (ofRealCM L f))) =
        Sℂ.realOperator t (ofRealCM L f) := by
    rcases le_total t 0 with ht | ht
    · simp [Sℂ.realOperator_of_nonpos ht]
    · rw [Sℂ.realOperator_def]; exact hconj t.toNNReal f
  let Sℝ : TauCeti.Semigroups.StronglyContinuousSemigroup C(Set.Icc (0 : ℝ) L, ℝ) :=
    { toFun := fun t => (reCM L).comp ((Sℂ t).comp (ofRealCM L))
      map_zero' := by ext f x; simp
      map_add' := fun s t => by
        ext f x
        simp only [ContinuousLinearMap.comp_apply, Sℂ.map_add, hconj t f]
      continuousAt_zero' := fun f =>
        (reCM L).continuous.continuousAt.comp (Sℂ.continuousAt_zero (ofRealCM L f)) }
  have hSℝ_realOp (t : ℝ) (f : C(Set.Icc (0 : ℝ) L, ℝ)) :
      Sℝ.realOperator t f = reCM L (Sℂ.realOperator t (ofRealCM L f)) := by
    rw [Sℝ.realOperator_def, Sℂ.realOperator_def]; rfl
  let A := wentzellHalfLaplacian L κ βL γL hL
  refine ⟨Sℝ, LinearPMap.ext ?_ ?_⟩
  · ext f
    rw [Sℝ.generator_domain, Sℝ.mem_domain_iff_tendsto]
    constructor
    · rintro ⟨g, hg⟩
      have htend : Filter.Tendsto
          (fun t : ℝ => (1 / t) • (Sℂ.realOperator t (ofRealCM L f) - ofRealCM L f))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (ofRealCM L g)) := by
        have hcomp := ((ofRealCM L).continuous.tendsto g).comp hg
        refine hcomp.congr fun t => ?_
        dsimp [Function.comp_def]
        rw [hSℝ_realOp, map_smul, map_sub, hconj_real t f]
      have hmemℂ : ofRealCM L f ∈ G.domain :=
        (Sℂ.mem_domain_iff_of_generator_eq_restrictScalars hGenR).mp
          ((Sℂ.mem_domain_iff_tendsto _).mpr ⟨ofRealCM L g, htend⟩)
      exact reCM_mem_realDomain hL hmemℂ
    · intro hf
      have hfℂ : ofRealCM L f ∈ G.domain := ofRealCM_mem_complexDomain hL hf
      have hfSℂ : ofRealCM L f ∈ Sℂ.domain :=
        (Sℂ.mem_domain_iff_of_generator_eq_restrictScalars hGenR).mpr hfℂ
      have htendℂ := Sℂ.generator_tendsto ⟨ofRealCM L f, hfSℂ⟩
      have htend : Filter.Tendsto (fun t : ℝ => (1 / t) • (Sℝ.realOperator t f - f))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (reCM L (Sℂ.generator ⟨ofRealCM L f, by
            rw [Sℂ.generator_domain]; exact hfSℂ⟩))) := by
        have hcomp := ((reCM L).continuous.tendsto _).comp htendℂ
        refine hcomp.congr fun t => ?_
        dsimp [Function.comp_def]
        rw [hSℝ_realOp, map_smul, map_sub, reCM_ofRealCM]
      exact ⟨_, htend⟩
  · intro f hfS hfA
    have hfℂ : ofRealCM L f ∈ G.domain := ofRealCM_mem_complexDomain hL hfA
    have hfSℂ : ofRealCM L f ∈ Sℂ.domain :=
      (Sℂ.mem_domain_iff_of_generator_eq_restrictScalars hGenR).mpr hfℂ
    have htendℂ := Sℂ.generator_tendsto ⟨ofRealCM L f, hfSℂ⟩
    have hgen_eq : Sℂ.generator ⟨ofRealCM L f, by rw [Sℂ.generator_domain]; exact hfSℂ⟩ =
        ofRealCM L (A ⟨f, hfA⟩) := by
      rw [LinearPMap.congr_fun_restrictScalars ℝ hGenR _ hfℂ]
      exact ofRealCM_complex_apply hL hfA
    rw [hgen_eq] at htendℂ
    have htend : Filter.Tendsto (fun t : ℝ => (1 / t) • (Sℝ.realOperator t f - f))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (A ⟨f, hfA⟩)) := by
      have hcomp := ((reCM L).continuous.tendsto (ofRealCM L (A ⟨f, hfA⟩))).comp htendℂ
      rw [reCM_ofRealCM] at hcomp
      refine hcomp.congr fun t => ?_
      dsimp [Function.comp_def]
      rw [hSℝ_realOp, map_smul, map_sub, reCM_ofRealCM]
    exact Sℝ.generator_eq_of_tendsto (by rwa [← Sℝ.generator_domain]) htend

private lemma isResolventAt_wentzellReal {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    {lam : ℝ} (hlam : wentzellResolventAbscissa L κ βL γL < lam) :
    ∃ R : C(Set.Icc (0 : ℝ) L, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) L, ℝ),
      LinearPMap.IsResolventAt (wentzellHalfLaplacian L κ βL γL hL) lam R ∧
      ‖R‖ ≤ 18 / lam := by
  have hzre : wentzellResolventAbscissa L κ βL γL < (lam : ℂ).re := by simpa using hlam
  have hlam_pos : 0 < lam :=
    lt_of_lt_of_le (by linarith [wentzellResolventAbscissa_ge_32 L κ βL γL]) hlam.le
  obtain ⟨Rℂ, hRℂ, hRℂbd⟩ := isResolventAt_wentzellComplex (L := L) (κ := κ) (βL := βL)
    (γL := γL) hL hκ hzre
  have hreal_mem (g : C(Set.Icc (0 : ℝ) L, ℝ)) :
      conjCLE L (Rℂ (ofRealCM L g)) = Rℂ (ofRealCM L g) := by
    have hu_mem := hRℂ.mem_domain (ofRealCM L g)
    have hconj_mem := (conjCLE_mem_complexDomain_iff hL _).mpr hu_mem
    have hu_eq := hRℂ.smul_sub_apply (ofRealCM L g)
    have hconj_eq : (lam : ℂ) • conjCLE L (Rℂ (ofRealCM L g)) -
        wentzellComplexHalfLaplacian L κ βL γL hL ⟨conjCLE L (Rℂ (ofRealCM L g)), hconj_mem⟩ =
        ofRealCM L g := by
      rw [conjCLE_complex_apply hL _ hu_mem]
      calc (lam : ℂ) • conjCLE L (Rℂ (ofRealCM L g)) -
            conjCLE L (wentzellComplexHalfLaplacian L κ βL γL hL ⟨Rℂ (ofRealCM L g), hu_mem⟩)
          = conjCLE L ((lam : ℂ) • Rℂ (ofRealCM L g) -
              wentzellComplexHalfLaplacian L κ βL γL hL ⟨Rℂ (ofRealCM L g), hu_mem⟩) := by
            ext x; simp [Complex.real_smul, map_sub]
        _ = conjCLE L (ofRealCM L g) := by rw [hu_eq]
        _ = ofRealCM L g := conjCLE_ofRealCM L g
    let d : (wentzellComplexHalfLaplacian L κ βL γL hL).domain :=
      ⟨conjCLE L (Rℂ (ofRealCM L g)), hconj_mem⟩ - ⟨Rℂ (ofRealCM L g), hu_mem⟩
    have hd_eq : (lam : ℂ) • d.1 - wentzellComplexHalfLaplacian L κ βL γL hL d = 0 := by
      have hmap := (wentzellComplexHalfLaplacian L κ βL γL hL).map_sub
        ⟨conjCLE L (Rℂ (ofRealCM L g)), hconj_mem⟩ ⟨Rℂ (ofRealCM L g), hu_mem⟩
      change (lam : ℂ) • (_ - _) - _ = 0
      rw [hmap, smul_sub]
      calc _ = ((lam : ℂ) • conjCLE L (Rℂ (ofRealCM L g)) -
            wentzellComplexHalfLaplacian L κ βL γL hL ⟨_, hconj_mem⟩) -
            ((lam : ℂ) • Rℂ (ofRealCM L g) -
              wentzellComplexHalfLaplacian L κ βL γL hL ⟨_, hu_mem⟩) := by abel
        _ = 0 := by rw [hconj_eq, hu_eq, sub_self]
    have h0 := hRℂ.apply_smul_sub d
    rw [hd_eq, map_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hofReal_R (g : C(Set.Icc (0 : ℝ) L, ℝ)) :
      ofRealCM L (reCM L (Rℂ (ofRealCM L g))) = Rℂ (ofRealCM L g) :=
    eq_ofRealCM_reCM_of_conjCLE_eq (hreal_mem g)
  let R : C(Set.Icc (0 : ℝ) L, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) L, ℝ) :=
    (reCM L).comp ((Rℂ.restrictScalars ℝ).comp (ofRealCM L))
  have hmem (g : C(Set.Icc (0 : ℝ) L, ℝ)) : R g ∈ (wentzellHalfLaplacian L κ βL γL hL).domain := by
    apply reCM_mem_realDomain hL
    change ofRealCM L (reCM L (Rℂ (ofRealCM L g))) ∈ _
    rw [hofReal_R g]
    exact hRℂ.mem_domain (ofRealCM L g)
  have hright (g : C(Set.Icc (0 : ℝ) L, ℝ)) :
      lam • R g - wentzellHalfLaplacian L κ βL γL hL ⟨R g, hmem g⟩ = g := by
    have h1 := hRℂ.smul_sub_apply (ofRealCM L g)
    have h2 : ofRealCM L (wentzellHalfLaplacian L κ βL γL hL ⟨R g, hmem g⟩) =
        wentzellComplexHalfLaplacian L κ βL γL hL
          ⟨Rℂ (ofRealCM L g), hRℂ.mem_domain (ofRealCM L g)⟩ := by
      rw [← ofRealCM_complex_apply hL (hmem g)]
      congr 1; exact Subtype.ext (hofReal_R g)
    ext x
    have hx := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℂ) => (f x).re) h1
    have hx' := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℂ) => (f x).re) h2
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ofRealCM_apply, Complex.ofReal_re] at hx hx'
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← hx'] at hx
    simpa [R, reCM_apply] using hx
  refine ⟨R, ⟨hmem, hright, fun d => ?_⟩, ?_⟩
  · let dℂ : (wentzellComplexHalfLaplacian L κ βL γL hL).domain :=
      ⟨ofRealCM L d.1, ofRealCM_mem_complexDomain hL d.2⟩
    have hsub : (lam : ℂ) • dℂ.1 - wentzellComplexHalfLaplacian L κ βL γL hL dℂ =
        ofRealCM L (lam • d.1 - wentzellHalfLaplacian L κ βL γL hL d) := by
      dsimp only [dℂ]
      rw [ofRealCM_complex_apply hL d.2]
      ext x; simp
    have h1 := congrArg (reCM L) (hRℂ.apply_smul_sub dℂ)
    rw [hsub, reCM_ofRealCM] at h1
    exact h1
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have hRℂ_norm : ‖Rℂ‖ ≤ 18 / lam := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le] at hRℂbd
      exact (le_div_iff₀' hlam_pos).mpr hRℂbd
    have hop_ofReal : ‖ofRealCM L‖ ≤ 1 := by
      dsimp only [ofRealCM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hop_re : ‖reCM L‖ ≤ 1 := by
      dsimp only [reCM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hofReal_norm : ‖ofRealCM L g‖ ≤ ‖g‖ :=
      ((ofRealCM L).le_opNorm g).trans
        (by simpa using mul_le_mul_of_nonneg_right hop_ofReal (norm_nonneg g))
    have hre_norm : ‖reCM L (Rℂ (ofRealCM L g))‖ ≤ ‖Rℂ (ofRealCM L g)‖ :=
      ((reCM L).le_opNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_right hop_re (norm_nonneg _))
    calc ‖R g‖ = ‖reCM L (Rℂ (ofRealCM L g))‖ := rfl
      _ ≤ ‖Rℂ (ofRealCM L g)‖ := hre_norm
      _ ≤ ‖Rℂ‖ * ‖ofRealCM L g‖ := Rℂ.le_opNorm _
      _ ≤ (18 / lam) * ‖g‖ := mul_le_mul hRℂ_norm hofReal_norm (norm_nonneg _) (by positivity)

/-- Every real `λ > wentzellResolventAbscissa L κ βL γL` lies in the resolvent set of
`wentzellHalfLaplacian`, for arbitrary `βL, γL : ℝ`. -/
theorem mem_resolventSet_wentzellHalfLaplacian {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    {lam : ℝ} (hlam : wentzellResolventAbscissa L κ βL γL < lam) :
    lam ∈ LinearPMap.resolventSet (wentzellHalfLaplacian L κ βL γL hL) :=
  (isResolventAt_wentzellReal hL hκ hlam).choose_spec.1.mem_resolventSet

/-- Uniform right-half-line resolvent bound `‖R(λ, A)‖ ≤ 18 / λ` for `wentzellHalfLaplacian`
above `wentzellResolventAbscissa L κ βL γL`, for arbitrary `βL, γL : ℝ`. -/
theorem norm_resolvent_wentzellHalfLaplacian_le {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    {lam : ℝ} (hlam : wentzellResolventAbscissa L κ βL γL < lam) :
    ‖LinearPMap.resolvent (wentzellHalfLaplacian L κ βL γL hL) lam‖ ≤ 18 / lam := by
  obtain ⟨R, hR, hRbd⟩ := isResolventAt_wentzellReal (L := L) (κ := κ) (βL := βL) (γL := γL)
    hL hκ hlam
  rwa [LinearPMap.resolvent_eq_of_isResolventAt hR]

/-- Exponential-growth resolvent bound `‖R(λ, A)‖ ≤ M / (λ - ω)` for `wentzellHalfLaplacian`
above some `ω : ℝ` and `M ≥ 1`, for arbitrary `βL, γL : ℝ`. -/
theorem exists_resolvent_bound_wentzellHalfLaplacian {L κ βL γL : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) :
    ∃ omega : ℝ, ∃ M : ℝ, 1 ≤ M ∧ ∀ {lam : ℝ}, omega < lam →
      lam ∈ LinearPMap.resolventSet (wentzellHalfLaplacian L κ βL γL hL) ∧
      ‖LinearPMap.resolvent (wentzellHalfLaplacian L κ βL γL hL) lam‖ ≤ M / (lam - omega) := by
  let : CompleteSpace C(Set.Icc (0 : ℝ) L, ℝ) := completeSpace_continuousMap_Icc_real L
  obtain ⟨S, hS⟩ := exists_semigroup_wentzellHalfLaplacian (L := L) (κ := κ) (βL := βL)
    (γL := γL) hL hκ
  obtain ⟨omega, M, hb⟩ := S.existsGrowthBound
  refine ⟨omega, M, hb.one_le, fun {lam} hlam => ⟨?_, ?_⟩⟩
  · rw [← hS]; exact S.mem_resolventSet_generator hb hlam
  · rw [← hS]; exact S.norm_generator_resolvent_le hb hlam

end Papers.arxiv_2606_27259

end
