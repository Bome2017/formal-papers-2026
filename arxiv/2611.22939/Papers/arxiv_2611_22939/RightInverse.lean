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

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

/-!
# Surjectivity and Continuous Right Inverses on Compact Sets

This module formalizes Section 3 ("Surjectivity") of M. Hamamdjiev and N. Zlateva,
*Hadamard inverse mapping theorem for certain continuously Gâteaux differentiable mappings*
(`arXiv:2611.22939v1`).

For a globally `C^1_G` mapping `f : X → Y` between real Banach spaces whose Gâteaux derivatives are
invertible everywhere with uniformly bounded inverses `‖[f'(x)]⁻¹‖ ≤ M`, we construct a continuous
right inverse `g ∈ C(Y, X)` on any nonempty compact set `K ⊆ Y` (preserving `0` when `0 ∈ K` and
`f 0 = 0`) and deduce global surjectivity of `f`.

## Main declarations

* `IsContGateauxDiff.exists_continuous_rightInverse_on_compact`: existence of a continuous global
  right inverse `g : C(Y, X)` on any nonempty compact set `K ⊆ Y` (`\label{prop:RightInv}`).
* `IsContGateauxDiff.surjective`: Hadamard–Lévy surjectivity theorem for globally `C^1_G` mappings
  between Banach spaces (`\label{thm:surj}`).

## Source correspondence

* `main_NNNMC.tex` (`arXiv:2611.22939v1`, Section 3
  `\label{sec:Surj}`):
  - `\label{prop:RightInv}` (`IsContGateauxDiff.exists_continuous_rightInverse_on_compact`)
  - `\label{thm:surj}` (`IsContGateauxDiff.surjective`)
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ENNReal

namespace Papers.arxiv_2611_22939

section Surjectivity

private lemma pos_of_inv_norm_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    {D : X → X →L[ℝ] Y} {M : ℝ}
    (hinv : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = D x ∧ ‖(e.symm : Y →L[ℝ] X)‖ ≤ M) :
    0 < M := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  obtain ⟨e, _, heM⟩ := hinv 0
  have hne : e.symm y₀ ≠ 0 := fun heq ↦
    hy₀ (e.symm.injective (heq.trans (map_zero e.symm).symm))
  have hpos : 0 < ‖e.symm y₀‖ := norm_pos_iff.mpr hne
  have hle : ‖e.symm y₀‖ ≤ ‖(e.symm : Y →L[ℝ] X)‖ * ‖y₀‖ :=
    (e.symm : Y →L[ℝ] X).le_opNorm y₀
  have hnorm_pos : 0 < ‖(e.symm : Y →L[ℝ] X)‖ := by
    by_contra! hle0
    have : ‖e.symm y₀‖ ≤ 0 := hle.trans (mul_nonpos_of_nonpos_of_nonneg hle0 (norm_nonneg _))
    linarith
  exact hnorm_pos.trans_le heM

private def zeroSubmodule
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [TopologicalSpace Y] [Zero Y]
    (f : X → Y) (K : Set Y) : Submodule ℝ C(K, X) where
  carrier := {g : C(K, X) | ∀ h0K : (0 : Y) ∈ K, f 0 = 0 → g ⟨0, h0K⟩ = 0}
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb h0K hf0 := by simp [ha h0K hf0, hb h0K hf0]
  smul_mem' c {a} ha h0K hf0 := by simp [ha h0K hf0]

private lemma isClosed_zeroSubmodule
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [TopologicalSpace Y] [Zero Y]
    (f : X → Y) (K : Set Y) :
    IsClosed (zeroSubmodule f K : Set C(K, X)) := by
  by_cases h : (0 : Y) ∈ K ∧ f 0 = 0
  · have hG_eq : (zeroSubmodule f K : Set C(K, X)) =
        (fun g : C(K, X) ↦ g ⟨0, h.1⟩) ⁻¹' {0} := by
      ext g
      exact ⟨fun hg ↦ hg h.1 h.2, fun hg _ _ ↦ hg⟩
    rw [hG_eq]
    exact isClosed_singleton.preimage (continuous_eval_const (⟨0, h.1⟩ : K))
  · have hG_eq : (zeroSubmodule f K : Set C(K, X)) = univ := by
      ext g
      exact ⟨fun _ ↦ mem_univ _, fun _ h0K hf0 ↦ absurd ⟨h0K, hf0⟩ h⟩
    rw [hG_eq]
    exact isClosed_univ

private def residualMap
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y]
    {f : X → Y} (hf : Continuous f) {K : Set Y} (g : zeroSubmodule f K) : C(K, Y) :=
  ⟨Subtype.val, continuous_subtype_val⟩ - ContinuousMap.comp ⟨f, hf⟩ g.1

private noncomputable def basisSqNorm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] (w : W) : ℝ :=
  ∑ i, ((Module.finBasis ℝ W).repr w i) ^ 2

private lemma basisSqNorm_nonneg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] (w : W) :
    0 ≤ basisSqNorm W w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma basisSqNorm_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] :
    basisSqNorm W 0 = 0 := by
  simp [basisSqNorm]

private lemma basisSqNorm_pos_of_ne
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] {w : W} (hw : w ≠ 0) :
    0 < basisSqNorm W w := by
  refine lt_of_le_of_ne (basisSqNorm_nonneg W w) (fun h0 ↦ hw ?_)
  have hcomp : ∀ i, (Module.finBasis ℝ W).repr w i = 0 := fun i ↦ by
    have hsq : ((Module.finBasis ℝ W).repr w i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  exact (Module.finBasis ℝ W).repr.injective (Finsupp.ext fun i ↦ by simpa using hcomp i)

private lemma basisSqNorm_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] (a : ℝ) (w : W) :
    basisSqNorm W (a • w) = a ^ 2 * basisSqNorm W w := by
  simp only [basisSqNorm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]

private lemma continuous_basisSqNorm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] :
    Continuous (basisSqNorm W) := by
  refine continuous_finsetSum _ fun i _ ↦ Continuous.pow ?_ 2
  let eval_i : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ (Module.finBasis ℝ W).repr w i
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  exact eval_i.continuous_of_finiteDimensional

private lemma basisSqNorm_strictConvex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W]
    {w₁ w₂ : W} (hw : w₁ ≠ w₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    basisSqNorm W (a • w₁ + b • w₂) < a * basisSqNorm W w₁ + b * basisSqNorm W w₂ := by
  let repr := (Module.finBasis ℝ W).repr
  have hne_i : ∃ i₀, repr w₁ i₀ ≠ repr w₂ i₀ := by
    by_contra! heq
    exact hw (repr.injective (Finsupp.ext heq))
  obtain ⟨i₀, hi₀⟩ := hne_i
  have hdiff : ∀ i, a * (repr w₁ i) ^ 2 + b * (repr w₂ i) ^ 2 -
      (a * repr w₁ i + b * repr w₂ i) ^ 2 = a * b * (repr w₁ i - repr w₂ i) ^ 2 := fun i ↦ by
    calc a * (repr w₁ i) ^ 2 + b * (repr w₂ i) ^ 2 - (a * repr w₁ i + b * repr w₂ i) ^ 2
      _ = (a + b) * (a * (repr w₁ i) ^ 2 + b * (repr w₂ i) ^ 2) -
            (a * repr w₁ i + b * repr w₂ i) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (repr w₁ i - repr w₂ i) ^ 2 := by ring
  simp only [basisSqNorm, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have := hdiff i
    nlinarith [sq_nonneg (repr w₁ i - repr w₂ i), mul_pos ha hb]
  · have := hdiff i₀
    have hpos_sq : 0 < (repr w₁ i₀ - repr w₂ i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
    nlinarith [mul_pos ha hb]

private lemma exists_pos_mul_norm_sq_le_basisSqNorm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] [Nontrivial W] :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : W, c₀ * ‖w‖ ^ 2 ≤ basisSqNorm W w := by
  have hsphere_ne : (sphere (0 : W) 1).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    refine ⟨‖w₀‖⁻¹ • w₀, ?_⟩
    simp only [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    (isCompact_sphere (0 : W) 1).exists_isMinOn hsphere_ne (continuous_basisSqNorm W).continuousOn
  refine ⟨basisSqNorm W w_min, basisSqNorm_pos_of_ne W fun h0 ↦ ?_, fun w ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hw_min_mem
    exact zero_ne_one hw_min_mem
  · rcases eq_or_ne w 0 with rfl | hw
    · simp [basisSqNorm_zero]
    · have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hmem : ‖w‖⁻¹ • w ∈ sphere (0 : W) 1 := by
        simp only [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnorm_ne
      have hle : basisSqNorm W w_min ≤ basisSqNorm W (‖w‖⁻¹ • w) := hw_min hmem
      rw [basisSqNorm_smul, inv_pow] at hle
      exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w‖)).trans_eq (by field_simp [hnorm_ne])

private noncomputable def regObj
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Type*} [TopologicalSpace K]
    (f : X → Y) (g : C(K, X)) (u : C(K, Y))
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] (c : ℝ) (y : K) (w : W) : ℝ :=
  ‖gateauxDeriv ℝ f (g y) w.1 - u y‖ + c * basisSqNorm W w

private lemma continuous_regObj
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Type*} [TopologicalSpace K]
    {f : X → Y} (hd_cont : Continuous (fun p : X × X ↦ gateauxDeriv ℝ f p.1 p.2))
    (g : C(K, X)) (u : C(K, Y)) (W : Submodule ℝ X) [FiniteDimensional ℝ W] (c : ℝ) :
    Continuous (fun q : K × W ↦ regObj f g u W c q.1 q.2) :=
  ((hd_cont.comp ((g.continuous.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).sub
    (u.continuous.comp continuous_fst)).norm.add
    (continuous_const.mul ((continuous_basisSqNorm W).comp continuous_snd))

private lemma regObj_strictConvex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Type*} [TopologicalSpace K]
    (f : X → Y) (g : C(K, X)) (u : C(K, Y))
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] {c : ℝ} (hc : 0 < c) (y : K)
    {w₁ w₂ : W} (hw : w₁ ≠ w₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    regObj f g u W c y (a • w₁ + b • w₂) <
      a * regObj f g u W c y w₁ + b * regObj f g u W c y w₂ := by
  have hlin : gateauxDeriv ℝ f (g y) (a • w₁ + b • w₂).1 - u y =
      a • (gateauxDeriv ℝ f (g y) w₁.1 - u y) +
      b • (gateauxDeriv ℝ f (g y) w₂.1 - u y) := by
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul]
    calc a • gateauxDeriv ℝ f (g y) w₁.1 + b • gateauxDeriv ℝ f (g y) w₂.1 - u y
      _ = a • gateauxDeriv ℝ f (g y) w₁.1 + b • gateauxDeriv ℝ f (g y) w₂.1 -
            (a + b) • u y := by rw [hab, one_smul]
      _ = a • (gateauxDeriv ℝ f (g y) w₁.1 - u y) +
            b • (gateauxDeriv ℝ f (g y) w₂.1 - u y) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm_le : ‖gateauxDeriv ℝ f (g y) (a • w₁ + b • w₂).1 - u y‖ ≤
      a * ‖gateauxDeriv ℝ f (g y) w₁.1 - u y‖ +
      b * ‖gateauxDeriv ℝ f (g y) w₂.1 - u y‖ := by
    rw [hlin]
    calc ‖a • (gateauxDeriv ℝ f (g y) w₁.1 - u y) +
            b • (gateauxDeriv ℝ f (g y) w₂.1 - u y)‖
      _ ≤ ‖a • (gateauxDeriv ℝ f (g y) w₁.1 - u y)‖ +
            ‖b • (gateauxDeriv ℝ f (g y) w₂.1 - u y)‖ := norm_add_le _ _
      _ = a * ‖gateauxDeriv ℝ f (g y) w₁.1 - u y‖ +
            b * ‖gateauxDeriv ℝ f (g y) w₂.1 - u y‖ := by
        simp [norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hsq_lt := mul_lt_mul_of_pos_left (basisSqNorm_strictConvex W hw ha hb hab) hc
  dsimp only [regObj]
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at hnorm_le ⊢
  linarith

private lemma regObj_unique_min
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Type*} [TopologicalSpace K]
    {f : X → Y} {g : C(K, X)} {u : C(K, Y)}
    {W : Submodule ℝ X} [FiniteDimensional ℝ W] {c : ℝ} (hc : 0 < c) {y : K}
    {w₁ w₂ : W} (hw₁ : ∀ w : W, regObj f g u W c y w₁ ≤ regObj f g u W c y w)
    (hw₂ : ∀ w : W, regObj f g u W c y w₂ ≤ regObj f g u W c y w) :
    w₁ = w₂ := by
  by_contra hne
  have hlt := regObj_strictConvex f g u W hc y hne
    (a := 1 / 2) (b := 1 / 2) one_half_pos one_half_pos (by norm_num)
  have hm1 := hw₁ ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂)
  have hm2 := hw₂ ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂)
  linarith

private lemma exists_regObj_min
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {f : X → Y} (hd_cont : Continuous (fun p : X × X ↦ gateauxDeriv ℝ f p.1 p.2))
    (g : C(K, X)) (u : C(K, Y))
    (W : Submodule ℝ X) [FiniteDimensional ℝ W] [Nontrivial W] {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y : K,
      ∃ w₀ ∈ closedBall (0 : W) R, ∀ w : W, regObj f g u W c y w₀ ≤ regObj f g u W c y w := by
  obtain ⟨c₀, hc₀_pos, hcoercive⟩ := exists_pos_mul_norm_sq_le_basisSqNorm W
  let R : ℝ := Real.sqrt ((‖u‖ + 1) / (c * c₀))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨R, hR_nonneg, fun y ↦ ?_⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_closedBall (0 : W) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR_nonneg⟩
    ((continuous_regObj hd_cont g u W c).comp (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨w₀, hw₀_mem, fun w ↦ ?_⟩
  by_cases hw_ball : w ∈ closedBall (0 : W) R
  · exact hw₀_min hw_ball
  · rw [mem_closedBall_zero_iff, not_le] at hw_ball
    have hR_sq : R ^ 2 = (‖u‖ + 1) / (c * c₀) := Real.sq_sqrt (by positivity)
    have hpow_lt : R ^ 2 < ‖w‖ ^ 2 := sq_lt_sq' (by linarith) hw_ball
    have hcoeff_pos : 0 < c * c₀ := mul_pos hc hc₀_pos
    have hgt : regObj f g u W c y 0 < regObj f g u W c y w := by
      have hp0 : regObj f g u W c y 0 = ‖u y‖ := by simp [regObj, basisSqNorm_zero]
      have hpw : c * c₀ * ‖w‖ ^ 2 ≤ regObj f g u W c y w := by
        calc c * c₀ * ‖w‖ ^ 2 = c * (c₀ * ‖w‖ ^ 2) := by ring
          _ ≤ c * basisSqNorm W w := mul_le_mul_of_nonneg_left (hcoercive w) hc.le
          _ ≤ regObj f g u W c y w := le_add_of_nonneg_left (norm_nonneg _)
      have hR_val : c * c₀ * R ^ 2 = ‖u‖ + 1 := by
        rw [hR_sq]
        field_simp [hc.ne', hc₀_pos.ne']
      have hu_le : ‖u y‖ ≤ ‖u‖ := u.norm_coe_le_norm y
      nlinarith [mul_lt_mul_of_pos_left hpow_lt hcoeff_pos]
    exact (hw₀_min (mem_closedBall_self hR_nonneg)).trans hgt.le

private lemma continuous_regObj_argmin
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Type*} [TopologicalSpace K]
    {f : X → Y} (hd_cont : Continuous (fun p : X × X ↦ gateauxDeriv ℝ f p.1 p.2))
    {g : C(K, X)} {u : C(K, Y)} {W : Submodule ℝ X} [FiniteDimensional ℝ W]
    {c : ℝ} (hc : 0 < c) {R : ℝ} {zFun : K → W}
    (hz_ball : ∀ y : K, zFun y ∈ closedBall (0 : W) R)
    (hz_min : ∀ y : K, ∀ w : W, regObj f g u W c y (zFun y) ≤ regObj f g u W c y w) :
    Continuous zFun := by
  let B : Set W := closedBall (0 : W) R
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : W) R)
  let zB : K → B := fun y ↦ ⟨zFun y, hz_ball y⟩
  let G_graph : Set (K × B) := {q | ∀ w : W, regObj f g u W c q.1 q.2.1 ≤ regObj f g u W c q.1 w}
  have hp_cont := continuous_regObj hd_cont g u W c
  have hG_graph_closed : IsClosed G_graph := by
    have h_eq : G_graph = ⋂ w : W,
        {q : K × B | regObj f g u W c q.1 q.2.1 ≤ regObj f g u W c q.1 w} := by
      ext q; simp [G_graph]
    rw [h_eq]
    refine isClosed_iInter fun w ↦ isClosed_le
      (hp_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (hp_cont.comp (continuous_fst.prodMk continuous_const))
  have hzB_cont : Continuous zB := by
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : zB ⁻¹' F = Prod.fst '' (G_graph ∩ (univ ×ˢ F)) := by
      ext y
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and,
        G_graph, mem_ofPred_eq]
      constructor
      · intro hyF
        exact ⟨(y, zB y), ⟨hz_min y, hyF⟩, rfl⟩
      · rintro ⟨⟨y', b⟩, ⟨hbmin, hbF⟩, hfst⟩
        have hy_eq : y' = y := hfst
        subst hy_eq
        have hbeq : b = zB y' := Subtype.ext (regObj_unique_min hc hbmin (hz_min y'))
        rwa [← hbeq]
    rw [hpre]
    exact isClosedMap_fst_of_compactSpace _ (hG_graph_closed.inter (isClosed_univ.prod hF))
  exact continuous_subtype_val.comp hzB_cont

private lemma exists_approx_dir
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf : IsContGateauxDiff f)
    (hsurj : ∀ x : X, ∃ e : X ≃L[ℝ] Y, (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x)
    {K : Set Y} [CompactSpace K] [Nonempty K]
    (g : zeroSubmodule f K) (hu_pos : 0 < ‖residualMap hf.continuous g‖) :
    ∃ (W : Submodule ℝ X) (_ : FiniteDimensional ℝ W) (zG : zeroSubmodule f K),
      (∀ y : K, zG.1 y ∈ W) ∧
        ∀ y : K, ‖gateauxDeriv ℝ f (g.1 y) (zG.1 y) - residualMap hf.continuous g y‖ <
          ‖residualMap hf.continuous g‖ / 12 := by
  classical
  let u := residualMap hf.continuous g
  let ε : ℝ := ‖u‖ / 8
  have hε_pos : 0 < ε := by positivity
  have hd_cont : Continuous (fun p : X × X ↦ gateauxDeriv ℝ f p.1 p.2) := by
    have hprod := (isContGateauxDiff_iff.mp hf).continuousOn_gateauxDeriv_prod
    rw [univ_prod_univ] at hprod
    exact continuousOn_univ.mp hprod
  let wFun : K → X := fun y ↦ (hsurj (g.1 y)).choose.symm (u y)
  have hwFun_eq : ∀ y : K, gateauxDeriv ℝ f (g.1 y) (wFun y) = u y := fun y ↦ by
    have he := (hsurj (g.1 y)).choose_spec
    have happly := (hsurj (g.1 y)).choose.apply_symm_apply (u y)
    change ((hsurj (g.1 y)).choose : X →L[ℝ] Y) (wFun y) = u y at happly
    rwa [he] at happly
  let V : K → Set K := fun y ↦ {y' : K | ‖gateauxDeriv ℝ f (g.1 y') (wFun y) - u y'‖ < ε / 3}
  have hV_open : ∀ y : K, IsOpen (V y) := fun y ↦
    isOpen_lt ((hd_cont.comp ((g.1.continuous).prodMk continuous_const)).sub u.continuous).norm
      continuous_const
  have hy_mem_V : ∀ y : K, y ∈ V y := fun y ↦ by
    simp only [V, mem_ofPred_eq, hwFun_eq, sub_self, norm_zero]
    positivity
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open fun y _ ↦ mem_iUnion.mpr
    ⟨y, hy_mem_V y⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty K›
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y₀))
    exact ⟨y, hy⟩
  have hw_nontriv : ∃ y ∈ s, wFun y ≠ 0 := by
    by_contra! hzero
    have hle_u : ∀ y' : K, ‖u y'‖ ≤ ε / 3 := fun y' ↦ by
      obtain ⟨y, hys, hy'V⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y'))
      simp only [V, mem_ofPred_eq, hzero y hys, map_zero, zero_sub, norm_neg] at hy'V
      exact hy'V.le
    have hu_le : ‖u‖ ≤ ε / 3 := (ContinuousMap.norm_le u (by positivity)).mpr hle_u
    dsimp [ε] at hu_le
    linarith
  let W : Submodule ℝ X := Submodule.span ℝ (wFun '' (s : Set K))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (s.finite_toSet.image wFun)
  have : Nontrivial W := by
    obtain ⟨y₀, hy₀s, hy₀ne⟩ := hw_nontriv
    have hw_mem : wFun y₀ ∈ W := Submodule.subset_span (Set.mem_image_of_mem wFun hy₀s)
    exact ⟨⟨⟨wFun y₀, hw_mem⟩, 0, fun h ↦ hy₀ne (congrArg Subtype.val h)⟩⟩
  let wSub : ∀ y ∈ s, W := fun y hy ↦
    ⟨wFun y, Submodule.subset_span (Set.mem_image_of_mem wFun hy)⟩
  let L : ℝ := s.attach.sup' (by obtain ⟨y, hy⟩ := hs_ne; exact ⟨⟨y, hy⟩, Finset.mem_attach _ _⟩)
    (fun y ↦ basisSqNorm W (wSub y.1 y.2))
  have hL_pos : 0 < L := by
    obtain ⟨y₀, hy₀s, hy₀ne⟩ := hw_nontriv
    exact (basisSqNorm_pos_of_ne W fun h ↦ hy₀ne (congrArg Subtype.val h)).trans_le
      (Finset.le_sup' (f := fun y : s ↦ basisSqNorm W (wSub y.1 y.2))
        (Finset.mem_attach s ⟨y₀, hy₀s⟩))
  have hL_ge : ∀ y (hy : y ∈ s), basisSqNorm W (wSub y hy) ≤ L := fun y hy ↦
    Finset.le_sup' (f := fun y : s ↦ basisSqNorm W (wSub y.1 y.2)) (Finset.mem_attach s ⟨y, hy⟩)
  let c : ℝ := ε / (3 * L)
  have hc_pos : 0 < c := by positivity
  obtain ⟨R, _, hp_exists⟩ := exists_regObj_min hd_cont g.1 u W hc_pos
  let zFun : K → W := fun y ↦ (hp_exists y).choose
  have hz_mem_ball : ∀ y : K, zFun y ∈ closedBall (0 : W) R := fun y ↦ (hp_exists y).choose_spec.1
  have hz_min : ∀ y : K, ∀ w : W, regObj f g.1 u W c y (zFun y) ≤ regObj f g.1 u W c y w :=
    fun y ↦ (hp_exists y).choose_spec.2
  have hz_lt : ∀ y : K, regObj f g.1 u W c y (zFun y) < 2 * ε / 3 := fun y ↦ by
    obtain ⟨yi, hyis, hyiV⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y))
    have h1 := hz_min y (wSub yi hyis)
    have h2 : ‖gateauxDeriv ℝ f (g.1 y) (wSub yi hyis).1 - u y‖ < ε / 3 := hyiV
    have h3 : c * basisSqNorm W (wSub yi hyis) ≤ ε / 3 := by
      calc c * basisSqNorm W (wSub yi hyis)
        _ ≤ c * L := mul_le_mul_of_nonneg_left (hL_ge yi hyis) hc_pos.le
        _ = ε / 3 := by dsimp [c]; field_simp [hL_pos.ne']
    dsimp [regObj] at h1 ⊢
    linarith
  have hz_zero : ∀ h0K : (0 : Y) ∈ K, f 0 = 0 → zFun ⟨0, h0K⟩ = 0 := fun h0K hf0 ↦ by
    have hg0 : g.1 ⟨0, h0K⟩ = 0 := g.2 h0K hf0
    have hu0 : u ⟨0, h0K⟩ = 0 := by simp [u, residualMap, hg0, hf0]
    have hp0 : regObj f g.1 u W c ⟨0, h0K⟩ 0 = 0 := by
      simp [regObj, hu0, basisSqNorm_zero]
    refine regObj_unique_min hc_pos (hz_min ⟨0, h0K⟩) fun w ↦ ?_
    rw [hp0]
    exact add_nonneg (norm_nonneg _) (mul_nonneg hc_pos.le (basisSqNorm_nonneg W w))
  have hz_cont : Continuous zFun :=
    continuous_regObj_argmin hd_cont hc_pos hz_mem_ball hz_min
  let zG : zeroSubmodule f K :=
    ⟨⟨fun y ↦ (zFun y).1, continuous_subtype_val.comp hz_cont⟩,
      fun h0K hf0 ↦ congrArg Subtype.val (hz_zero h0K hf0)⟩
  refine ⟨W, inferInstance, zG, fun y ↦ (zFun y).2, fun y ↦ ?_⟩
  have hle : ‖gateauxDeriv ℝ f (g.1 y) (zG.1 y) - u y‖ ≤ regObj f g.1 u W c y (zFun y) :=
    le_add_of_nonneg_right (mul_nonneg hc_pos.le (basisSqNorm_nonneg W _))
  calc ‖gateauxDeriv ℝ f (g.1 y) (zG.1 y) - u y‖
    _ ≤ regObj f g.1 u W c y (zFun y) := hle
    _ < 2 * ε / 3 := hz_lt y
    _ = ‖u‖ / 12 := by dsimp [ε]; ring

private lemma exists_decrease_of_pos
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf : IsContGateauxDiff f)
    {M : ℝ} (hM_pos : 0 < M)
    (hinv : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x ∧ ‖(e.symm : Y →L[ℝ] X)‖ ≤ M)
    {K : Set Y} [CompactSpace K] [Nonempty K]
    (g : zeroSubmodule f K)
    (hg_pos : 0 < ENNReal.ofReal ‖residualMap hf.continuous g‖) :
    ∃ g' : zeroSubmodule f K,
      ENNReal.ofReal ‖residualMap hf.continuous g'‖ <
        ENNReal.ofReal ‖residualMap hf.continuous g‖ -
          ENNReal.ofReal ((2 / (5 * M)) * ‖g' - g‖) := by
  let u := residualMap hf.continuous g
  have hu_pos : 0 < ‖u‖ := by
    by_contra! hle
    have h0 : ‖u‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact hg_pos.ne' (by rw [show ‖residualMap hf.continuous g‖ = 0 from h0, ENNReal.ofReal_zero])
  obtain ⟨W, _, zG, hz_mem_W, hz_lt⟩ :=
    exists_approx_dir hf (fun x ↦ let ⟨e, he, _⟩ := hinv x; ⟨e, he⟩) g hu_pos
  let K_X : Set X := Set.range (fun y : K ↦ g.1 y)
  let r_val : ℝ := max 1 ‖zG.1‖
  obtain ⟨α, _, hα_tend, hα_est, _⟩ :=
    hf.exists_tendsto_approx_le (Set.range_nonempty _) (isCompact_range g.1.continuous) W
      (r := r_val) (lt_of_lt_of_le one_pos (le_max_left _ _))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hα_tend (‖u‖ / 4) (by positivity))
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hα_t : α t < ‖u‖ / 4 := by
    have ht_delta : |t| < δ := by
      rw [abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have h := hδ (by simpa [Real.dist_eq] using ht_delta)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  let g_t : zeroSubmodule f K := g + t • zG
  have h_ugt_le : ‖residualMap hf.continuous g_t‖ ≤ ‖u‖ - (2 / 3) * t * ‖u‖ := by
    rw [ContinuousMap.norm_le _ (by nlinarith [ht_pos, ht_le_one, hu_pos])]
    intro y
    have hz_norm : ‖zG.1 y‖ ≤ r_val := (zG.1.norm_coe_le_norm y).trans (le_max_right _ _)
    have hest := hα_est t ⟨by linarith, ht_le_one⟩ (g.1 y) ⟨y, rfl⟩ (zG.1 y) (hz_mem_W y) hz_norm
    rw [abs_of_pos ht_pos] at hest
    let qy : Y := gateauxDeriv ℝ f (g.1 y) (zG.1 y)
    have hsplit : residualMap hf.continuous g_t y = (1 - t) • u y + t • (u y - qy) -
        (f (g.1 y + t • zG.1 y) - f (g.1 y) - t • qy) := by
      have hu_y : u y = (y : Y) - f (g.1 y) := rfl
      have hgt_y : residualMap hf.continuous g_t y = (y : Y) - f (g.1 y + t • zG.1 y) := rfl
      rw [hgt_y, hu_y, sub_smul, one_smul]
      simp only [smul_sub]
      abel
    have hqy_lt : ‖u y - qy‖ < ‖u‖ / 12 := by
      rw [norm_sub_rev]
      exact hz_lt y
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
    calc ‖residualMap hf.continuous g_t y‖
      _ = ‖((1 - t) • u y + t • (u y - qy)) -
            (f (g.1 y + t • zG.1 y) - f (g.1 y) - t • qy)‖ := by rw [hsplit]
      _ ≤ ‖(1 - t) • u y + t • (u y - qy)‖ +
            ‖f (g.1 y + t • zG.1 y) - f (g.1 y) - t • qy‖ := norm_sub_le _ _
      _ ≤ ‖(1 - t) • u y‖ + ‖t • (u y - qy)‖ + t * α t := by gcongr; exact norm_add_le _ _
      _ = (1 - t) * ‖u y‖ + t * ‖u y - qy‖ + t * α t := by
        simp [norm_smul, Real.norm_of_nonneg h1t_nonneg, Real.norm_of_nonneg ht_pos.le]
      _ ≤ (1 - t) * ‖u‖ + t * (‖u‖ / 12) + t * (‖u‖ / 4) := by
        gcongr
        exact u.norm_coe_le_norm y
      _ = ‖u‖ - (2 / 3) * t * ‖u‖ := by ring
  have hz_norm_le : ‖zG.1‖ ≤ (5 * M / 4) * ‖u‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro y
    obtain ⟨e, he_deriv, heM⟩ := hinv (g.1 y)
    let qy : Y := gateauxDeriv ℝ f (g.1 y) (zG.1 y)
    have hez : zG.1 y = e.symm qy := by
      have h1 : e (zG.1 y) = qy := by
        change (e : X →L[ℝ] Y) (zG.1 y) = qy
        rw [he_deriv]
      rw [← h1, e.symm_apply_apply]
    have hqy_lt : ‖qy - u y‖ < ‖u‖ / 12 := hz_lt y
    calc ‖zG.1 y‖ = ‖e.symm qy‖ := by rw [hez]
      _ ≤ ‖(e.symm : Y →L[ℝ] X)‖ * ‖qy‖ := (e.symm : Y →L[ℝ] X).le_opNorm qy
      _ ≤ M * ‖qy‖ := mul_le_mul_of_nonneg_right heM (norm_nonneg _)
      _ ≤ M * (‖qy - u y‖ + ‖u y‖) := by
        gcongr
        calc ‖qy‖ = ‖(qy - u y) + u y‖ := by abel_nf
          _ ≤ ‖qy - u y‖ + ‖u y‖ := norm_add_le _ _
      _ ≤ M * (‖u‖ / 12 + ‖u‖) := by
        gcongr
        exact u.norm_coe_le_norm y
      _ ≤ (5 * M / 4) * ‖u‖ := by nlinarith [hM_pos, hu_pos]
  have hnorm_diff : ‖g_t - g‖ = t * ‖zG.1‖ := by
    have hsub : g_t - g = t • zG := by simp [g_t]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rfl
  have h_dec_real : ‖residualMap hf.continuous g_t‖ < ‖u‖ - (2 / (5 * M)) * ‖g_t - g‖ := by
    have h1 : (2 / (5 * M)) * ‖g_t - g‖ ≤ (1 / 2) * t * ‖u‖ := by
      rw [hnorm_diff]
      calc (2 / (5 * M)) * (t * ‖zG.1‖)
        _ ≤ (2 / (5 * M)) * (t * ((5 * M / 4) * ‖u‖)) := by gcongr
        _ = (1 / 2) * t * ‖u‖ := by field_simp [hM_pos.ne']; ring
    have h2 : ‖u‖ - (2 / 3) * t * ‖u‖ < ‖u‖ - (1 / 2) * t * ‖u‖ :=
      sub_lt_sub_left (by have := mul_pos ht_pos hu_pos; linarith) ‖u‖
    exact h_ugt_le.trans_lt (h2.trans_le (sub_le_sub_left h1 _))
  refine ⟨g_t, ?_⟩
  have hlt_enn : ENNReal.ofReal ‖residualMap hf.continuous g_t‖ <
      ENNReal.ofReal (‖u‖ - (2 / (5 * M)) * ‖g_t - g‖) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) h_dec_real)).mpr h_dec_real
  rwa [ENNReal.ofReal_sub _ (by positivity)] at hlt_enn

/-- Let `X` and `Y` be real Banach spaces and let `f : X → Y` be globally `C^1_G`
(`IsContGateauxDiff f`). Suppose there exists `M : ℝ` such that at every `x : X`, the Gâteaux
derivative `gateauxDeriv ℝ f x` is realized by a continuous linear equivalence `e : X ≃L[ℝ] Y`
with `‖(e.symm : Y →L[ℝ] X)‖ ≤ M`. Then for every nonempty compact set `K ⊆ Y`, there exists a
continuous map `g : C(Y, X)` such that `f (g y) = y` for all `y ∈ K`, and moreover `g 0 = 0`
whenever `0 ∈ K` and `f 0 = 0`. -/
theorem IsContGateauxDiff.exists_continuous_rightInverse_on_compact
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf : IsContGateauxDiff f)
    {M : ℝ} (hinv : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x ∧ ‖(e.symm : Y →L[ℝ] X)‖ ≤ M)
    {K : Set Y} (hKne : K.Nonempty) (hKcomp : IsCompact K) :
    ∃ g : C(Y, X), (∀ y ∈ K, f (g y) = y) ∧ (0 ∈ K → f 0 = 0 → g 0 = 0) := by
  classical
  rcases subsingleton_or_nontrivial Y with _ | _
  · refine ⟨ContinuousMap.const Y 0, fun y _ ↦ Subsingleton.elim _ _, fun _ _ ↦ rfl⟩
  have hM_pos : 0 < M := pos_of_inv_norm_le hinv
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
  have : Nonempty K := hKne.to_subtype
  have : CompleteSpace C(K, X) :=
    (ContinuousMap.isometryEquivBoundedOfCompact K X).completeSpace_iff.mpr inferInstance
  have : CompleteSpace (zeroSubmodule f K) := (isClosed_zeroSubmodule f K).completeSpace_coe
  let μ : zeroSubmodule f K → ℝ≥0∞ := fun g ↦ ENNReal.ofReal ‖residualMap hf.continuous g‖
  have hμ_cont : Continuous μ := by
    refine ENNReal.continuous_ofReal.comp (continuous_norm.comp ?_)
    exact continuous_const.sub ((ContinuousMap.continuous_postcomp ⟨f, hf.continuous⟩).comp
      continuous_subtype_val)
  obtain ⟨g_bar, hμ_zero, _⟩ := exists_eq_zero_of_lowerSemicontinuous
    hμ_cont.lowerSemicontinuous (show (0 : ℝ) < 2 / (5 * M) by positivity)
    (fun g hg _ ↦ exists_decrease_of_pos hf hM_pos hinv g hg)
    (x := (0 : zeroSubmodule f K)) ENNReal.ofReal_lt_top
  have hu_zero : residualMap hf.continuous g_bar = 0 := by
    have hofReal : ENNReal.ofReal ‖residualMap hf.continuous g_bar‖ = 0 := hμ_zero
    rw [ENNReal.ofReal_eq_zero] at hofReal
    exact norm_eq_zero.mp (le_antisymm hofReal (norm_nonneg _))
  obtain ⟨g_ext, hg_ext, _⟩ :=
    TopologicalSpace.dugundji_extension_space hKcomp.isClosed g_bar.1
  refine ⟨g_ext, fun y hy ↦ ?_, fun h0K hf0 ↦ ?_⟩
  · have hgy : g_ext y = g_bar.1 ⟨y, hy⟩ := DFunLike.congr_fun hg_ext ⟨y, hy⟩
    have huy : residualMap hf.continuous g_bar ⟨y, hy⟩ = 0 := by simp [hu_zero]
    simp only [residualMap, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, sub_eq_zero] at huy
    rw [hgy, ← huy]
  · have hg0 : g_ext 0 = g_bar.1 ⟨0, h0K⟩ := DFunLike.congr_fun hg_ext ⟨0, h0K⟩
    rw [hg0, g_bar.2 h0K hf0]

/-- Let `X` and `Y` be real Banach spaces and let `f : X → Y` be globally `C^1_G`
(`IsContGateauxDiff f`). If there exists `M : ℝ` such that at every `x : X`, the Gâteaux
derivative `gateauxDeriv ℝ f x` is realized by a continuous linear equivalence `e : X ≃L[ℝ] Y`
with `‖(e.symm : Y →L[ℝ] X)‖ ≤ M`, then `f` is surjective. -/
theorem IsContGateauxDiff.surjective
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf : IsContGateauxDiff f)
    {M : ℝ} (hinv : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x ∧ ‖(e.symm : Y →L[ℝ] X)‖ ≤ M) :
    Function.Surjective f := fun y ↦ by
  obtain ⟨g, hg, _⟩ := hf.exists_continuous_rightInverse_on_compact hinv
    (singleton_nonempty y) isCompact_singleton
  exact ⟨g y, hg y (mem_singleton y)⟩

end Surjectivity

end Papers.arxiv_2611_22939
