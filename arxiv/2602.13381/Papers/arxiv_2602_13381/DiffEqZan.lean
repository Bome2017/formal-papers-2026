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

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Polyannulus Cauchy Deformation and `L(X)` Kernel Bounds (`arXiv:2602.13381`, Example `zan`)

Formalizes the Cauchy contour deformation and strong-topology `L(X)` seminorm estimates and
$Z$-transform existence for `resolventKernel` and `A_j ∘ resolventKernel` in Example `zan`
(`L694–L711`) inside `namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section PrivateZanHelpers

private lemma sphere_pi_subset_annulus {n : ℕ} {r' r'' s : Fin n → ℝ}
    (hr' : ∀ i, 0 < r' i) (hs : ∀ i, r' i < s i ∧ s i < r'' i) :
    (Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |s i|) ⊆
      {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i} := fun z hz i ↦ by
  have hzn : ‖z i‖ = s i := by
    simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos ((hr' i).trans (hs i).1)] using
      hz i (Set.mem_univ i)
  rw [hzn]; exact hs i

private lemma circleIntegral_annulus_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) {g : ℂ → ℂ}
    (hcont : ContinuousOn g {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b})
    (hdiff : DifferentiableOn ℂ g {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}) :
    (∮ w in C(0, b), g w) = (∮ w in C(0, a), g w) := by
  let h : ℂ → ℂ := fun ζ ↦ g (Complex.exp ζ) * Complex.exp ζ
  let z₀ : ℂ := (Real.log a : ℂ)
  let w₀ : ℂ := (Real.log b : ℂ) + (2 * Real.pi : ℂ) * Complex.I
  have hlog_lt : Real.log a < Real.log b := Real.log_lt_log ha hab
  have hcont_h : ContinuousOn h (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := by
    refine (hcont.comp Complex.continuous_exp.continuousOn fun ζ hζ ↦ ?_).mul
      Complex.continuous_exp.continuousOn
    rw [Complex.mem_reProdIm, show z₀.re = Real.log a by simp [z₀],
      show w₀.re = Real.log b by simp [w₀], Set.uIcc_of_le hlog_lt.le] at hζ
    exact ⟨by rw [Complex.norm_exp, ← Real.exp_log ha]; exact Real.exp_le_exp.2 hζ.1.1,
      by rw [Complex.norm_exp, ← Real.exp_log (ha.trans hab)]; exact Real.exp_le_exp.2 hζ.1.2⟩
  have hdiff_h : ∀ ζ ∈ Set.Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
      Set.Ioo (min z₀.im w₀.im) (max z₀.im w₀.im) \ (∅ : Set ℂ), DifferentiableAt ℂ h ζ := by
    intro ζ hζ
    rw [Set.sdiff_empty, Complex.mem_reProdIm, show z₀.re = Real.log a by simp [z₀],
      show w₀.re = Real.log b by simp [w₀], min_eq_left hlog_lt.le, max_eq_right hlog_lt.le] at hζ
    have hopen : IsOpen {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    exact ((hdiff.differentiableAt (hopen.mem_nhds
      ⟨by rw [Complex.norm_exp, ← Real.exp_log ha]; exact Real.exp_lt_exp.2 hζ.1.1,
        by rw [Complex.norm_exp, ← Real.exp_log (ha.trans hab)]
           exact Real.exp_lt_exp.2 hζ.1.2⟩)).comp
      ζ Complex.differentiableAt_exp).mul Complex.differentiableAt_exp
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    h z₀ w₀ ∅ Set.countable_empty hcont_h hdiff_h
  rw [show z₀.re = Real.log a by simp [z₀], show z₀.im = 0 by simp [z₀],
    show w₀.re = Real.log b by simp [w₀], show w₀.im = 2 * Real.pi by simp [w₀]] at hrect
  have hhoriz : (∫ x : ℝ in Real.log a..Real.log b, h ((x : ℂ) + (0 : ℝ) * Complex.I)) =
      ∫ x : ℝ in Real.log a..Real.log b, h ((x : ℂ) + (2 * Real.pi : ℝ) * Complex.I) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      have hexp : Complex.exp ((x : ℂ) + (2 * Real.pi : ℝ) * Complex.I) = Complex.exp (x : ℂ) := by
        rw [Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
          mul_one]
      dsimp only [h]; rw [hexp]; simp
  have hvert : ∀ R : ℝ, 0 < R →
      Complex.I • (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
        h ((Real.log R : ℂ) + (y : ℂ) * Complex.I)) = ∮ w in C(0, R), g w := fun R hR ↦ by
    rw [circleIntegral, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hexp : Complex.exp ((Real.log R : ℂ) + (y : ℂ) * Complex.I) = circleMap 0 R y := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, circleMap, zero_add]
    rw [deriv_circleMap]; dsimp only [h]; rw [hexp, smul_eq_mul, smul_eq_mul]; ring
  rw [hhoriz, sub_self, zero_add, hvert b (ha.trans hab), hvert a ha, sub_eq_zero] at hrect
  exact hrect

private lemma iteratedCircleIntegralAt_deform_annulus_scalar {n : ℕ}
    {r' r'' r ρ : Fin n → ℝ} (hr' : ∀ i, 0 < r' i) (hρ : ∀ i, r' i < ρ i)
    (hρr : ∀ i, ρ i ≤ r i) (hr'' : ∀ i, r i < r'' i) {g : (Fin n → ℂ) → ℂ}
    (hdiff : DifferentiableOn ℂ g {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i}) :
    iteratedCircleIntegralAt 0 r g = iteratedCircleIntegralAt 0 ρ g := by
  induction n with
  | zero => simp [iteratedCircleIntegralAt_zero]
  | succ n ih =>
    let A₀ : Set ℂ := {w | r' 0 < ‖w‖ ∧ ‖w‖ < r'' 0}
    have hA₀_open : IsOpen A₀ :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hstep1 : iteratedCircleIntegralAt (0 : Fin (n + 1) → ℂ) r g =
        LocallyConvex.lcsContourIntegral
          (fun ζ₀ ↦ iteratedCircleIntegralAt (0 : Fin n → ℂ) (Fin.tail ρ)
            (fun ζ' ↦ g (Fin.cons ζ₀ ζ'))) (circleMap 0 (r 0)) 0 (2 * Real.pi) := by
      rw [iteratedCircleIntegralAt_succ]
      have hslice := continuousOn_iteratedCircleIntegralAt_slice (0 : Fin (n + 1) → ℂ) r
        (hdiff.continuousOn.mono
          (sphere_pi_subset_annulus hr' fun i ↦ ⟨(hρ i).trans_le (hρr i), hr'' i⟩))
      refine LocallyConvex.lcsContourIntegral_congr_of_seqComplete
        (LocallyConvex.isPiecewiseC1On_circleMap 0 (r 0))
        (hslice.mono fun _ ⟨θ, _, hθ⟩ ↦ hθ ▸ circleMap_mem_sphere' 0 (r 0) θ) ?_
      rintro ζ₀ ⟨θ, _, rfl⟩
      have hζ₀ : circleMap 0 (r 0) θ ∈ A₀ := by
        have hn : ‖circleMap 0 (r 0) θ‖ = r 0 := by
          simp [abs_of_pos ((hr' 0).trans ((hρ 0).trans_le (hρr 0)))]
        exact ⟨hn.symm ▸ (hρ 0).trans_le (hρr 0), hn.symm ▸ hr'' 0⟩
      exact ih (fun j ↦ hr' j.succ) (fun j ↦ hρ j.succ) (fun j ↦ hρr j.succ)
        (fun j ↦ hr'' j.succ)
        (hdiff.comp (differentiable_pi.2 fun i ↦ Fin.cases (differentiable_const _)
          (fun j ↦ differentiable_apply j) i).differentiableOn fun ζ' hζ' i ↦
          Fin.cases hζ₀ (fun j ↦ hζ' j) i)
    let φ : ℂ → ℂ := fun ζ₀ ↦
      iteratedCircleIntegralAt (0 : Fin n → ℂ) (Fin.tail ρ) (fun ζ' ↦ g (Fin.cons ζ₀ ζ'))
    have hS'_sub := sphere_pi_subset_annulus (fun j : Fin n ↦ hr' j.succ)
      (fun j ↦ ⟨hρ j.succ, (hρr j.succ).trans_lt (hr'' j.succ)⟩)
    have hG_cont : ContinuousOn (fun q : ℂ × (Fin n → ℂ) ↦ g (Fin.cons q.1 q.2))
        (A₀ ×ˢ Set.pi Set.univ fun j : Fin n ↦ Metric.sphere (0 : ℂ) |Fin.tail ρ j|) :=
      hdiff.continuousOn.comp
        (continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i).continuousOn
        fun q ⟨hq1, hq2⟩ i ↦ Fin.cases hq1 (fun j ↦ hS'_sub hq2 j) i
    have hφ_diff : DifferentiableOn ℂ φ A₀ := fun ζ₀ hζ₀ ↦
      (hasDerivAt_iteratedCircleIntegralAt_param hA₀_open (0 : Fin n → ℂ) (Fin.tail ρ) hG_cont
        (fun ζ' hζ' ↦ hdiff.comp (differentiable_pi.2 fun i ↦
          Fin.cases differentiable_id (fun j ↦ differentiable_const (ζ' j)) i).differentiableOn
          fun w hw i ↦ Fin.cases hw (fun j ↦ hS'_sub hζ' j) i) hζ₀
        ).differentiableAt.differentiableWithinAt
    have hlcs : ∀ R : ℝ, r' 0 < R → R < r'' 0 →
        LocallyConvex.lcsContourIntegral φ (circleMap 0 R) 0 (2 * Real.pi) =
          ∮ w in C(0, R), φ w := fun R hR1 hR2 ↦ by
      simpa using LocallyConvex.map_lcsContourIntegral_circleMap_of_seqComplete
        (hφ_diff.continuousOn.mono fun w hw ↦ by
          have hwn : ‖w‖ = R := by
            simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos ((hr' 0).trans hR1)] using hw
          exact ⟨hwn.symm ▸ hR1, hwn.symm ▸ hR2⟩) (ContinuousLinearMap.id ℂ ℂ)
    rw [hstep1, iteratedCircleIntegralAt_succ]
    change LocallyConvex.lcsContourIntegral φ (circleMap 0 (r 0)) 0 (2 * Real.pi) =
      LocallyConvex.lcsContourIntegral φ (circleMap 0 (ρ 0)) 0 (2 * Real.pi)
    rw [hlcs (r 0) ((hρ 0).trans_le (hρr 0)) (hr'' 0),
      hlcs (ρ 0) (hρ 0) ((hρr 0).trans_lt (hr'' 0))]
    rcases eq_or_lt_of_le (hρr 0) with heq | hlt
    · rw [heq]
    · exact circleIntegral_annulus_eq ((hr' 0).trans (hρ 0)) hlt
        (hφ_diff.continuousOn.mono fun w ⟨h1, h2⟩ ↦ ⟨(hρ 0).trans_le h1, h2.trans_lt (hr'' 0)⟩)
        (hφ_diff.mono fun w ⟨h1, h2⟩ ↦ ⟨(hρ 0).trans h1, h2.trans (hr'' 0)⟩)

private lemma iteratedCircleIntegral_deform_annulus {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {r' r'' r ρ : Fin n → ℝ} (hr' : ∀ i, 0 < r' i) (hρ : ∀ i, r' i < ρ i)
    (hρr : ∀ i, ρ i ≤ r i) (hr'' : ∀ i, r i < r'' i) {F : (Fin n → ℂ) → X}
    (hF : IsWeaklyHolomorphicOnMV F {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i}) :
    iteratedCircleIntegral r F = iteratedCircleIntegral ρ F := by
  rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ
  have hF_cont := continuousOn_of_isWeaklyHolomorphicOnMV hF
  rw [iteratedCircleIntegral_def, iteratedCircleIntegral_def,
    map_iteratedCircleIntegralAt 0 r (hF_cont.mono
      (sphere_pi_subset_annulus hr' fun i ↦ ⟨(hρ i).trans_le (hρr i), hr'' i⟩)) ℓ,
    map_iteratedCircleIntegralAt 0 ρ (hF_cont.mono
      (sphere_pi_subset_annulus hr' fun i ↦ ⟨hρ i, (hρr i).trans_lt (hr'' i)⟩)) ℓ]
  exact iteratedCircleIntegralAt_deform_annulus_scalar hr' hρ hρr hr''
    (((isWeaklyHolomorphicOnMV_def F _).1 hF).2 ℓ)

private lemma summable_pi_prod_of_nonneg_zan {n : ℕ} {α : Type*} {g : Fin n → α → ℝ}
    (hnn : ∀ i a, 0 ≤ g i a) (hg : ∀ i, Summable (g i)) :
    Summable fun k : Fin n → α ↦ ∏ i : Fin n, g i (k i) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).summable_iff]
    refine ((hg 0).mul_of_nonneg (ih (fun j ↦ hnn j.succ) (fun j ↦ hg j.succ))
      (fun _ ↦ hnn 0 _) (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ _)).congr fun q ↦ ?_
    simp [Fin.prod_univ_succ]

end PrivateZanHelpers

section ZanKernelBounds

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
  [T2Space X] [SeqCompleteSpace X]

omit [T2Space X] [SeqCompleteSpace X] in
private lemma clm_seminorm_bound_of_pointwise (P : Seminorm ℂ (X →L[ℂ] X)) (hP : Continuous P) :
    ∃ (S : Set X) (p : Seminorm ℂ X), Bornology.IsVonNBounded ℂ S ∧ Continuous p ∧
      ∀ (T : X →L[ℂ] X) {c : ℝ}, 0 ≤ c → (∀ x ∈ S, p (T x) ≤ c) → P T ≤ c := by
  have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
  have hP_mem : P.ball 0 1 ∈ 𝓝 (0 : X →L[ℂ] X) := by
    have heq : P.ball 0 1 = P ⁻¹' Set.Iio 1 := by ext T; simp
    rw [heq]
    exact hP.continuousAt.preimage_mem_nhds
      (by simpa [map_zero] using Iio_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨⟨S, p⟩, ⟨hS_bdd, hp_cont⟩, hsub⟩ :=
    (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
      (PolynormableSpace.hasBasis_zero_ball ℂ X)).mem_iff.1 hP_mem
  refine ⟨S, p, hS_bdd, hp_cont, fun T c hc hT ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  let t : ℝ := c + ε
  have ht_pos : 0 < t := add_pos_of_nonneg_of_pos hc hε
  have hnorm_t : ‖((t : ℂ)⁻¹)‖ = t⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hmem : ((t : ℂ)⁻¹ • T) ∈ P.ball 0 1 := hsub fun x hx ↦ by
    rw [Seminorm.mem_ball_zero, smul_apply, map_smul_eq_mul, hnorm_t]
    calc t⁻¹ * p (T x)
        ≤ t⁻¹ * c := mul_le_mul_of_nonneg_left (hT x hx) (inv_nonneg.2 ht_pos.le)
      _ < t⁻¹ * t := mul_lt_mul_of_pos_left (lt_add_of_pos_right c hε) (inv_pos.2 ht_pos)
      _ = 1 := inv_mul_cancel₀ ht_pos.ne'
  rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hnorm_t] at hmem
  have h1 := mul_lt_mul_of_pos_left hmem ht_pos
  rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_one] at h1
  exact h1.le

omit [Module ℝ X] [IsScalarTower ℝ ℂ X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
  [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] in
private lemma vonNBounded_seminorm_bound {S : Set X} (hS : Bornology.IsVonNBounded ℂ S)
    {q : Seminorm ℂ X} (hq : Continuous q) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, q x ≤ B := by
  have hq_mem : q.ball 0 1 ∈ 𝓝 (0 : X) := by
    have heq : q.ball 0 1 = q ⁻¹' Set.Iio 1 := by ext x; simp
    rw [heq]
    exact hq.continuousAt.preimage_mem_nhds
      (by simpa [map_zero] using Iio_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨r₀, hr₀⟩ := absorbs_iff_norm.1 (hS hq_mem)
  let B : ℝ := max r₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  refine ⟨B, hB_pos, fun x hx ↦ ?_⟩
  have hnormB : ‖(B : ℂ)‖ = B := by rw [Complex.norm_real, Real.norm_of_nonneg hB_pos.le]
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1
    (hr₀ (B : ℂ) (by rw [hnormB]; exact le_max_left r₀ 1) hx)
  rw [map_smul_eq_mul, hnormB]
  exact mul_le_of_le_one_right hB_pos.le ((Seminorm.mem_ball_zero q).1 hy).le

private lemma zan_pointwise_bounds {n : ℕ} {D : Finset (Fin n → ℤ)}
    {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X)))
    {r' r r'' : Fin n → ℝ} (hr' : ∀ i, 0 < r' i) (hr_lo : ∀ i, r' i < r i)
    (hr_hi : ∀ i, r i < r'' i) {R : (Fin n → ℂ) → (X →L[ℂ] X)}
    (hR_hol : ∀ x : X, IsWeaklyHolomorphicOnMV (fun z ↦ R z x)
      {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i})
    (hAR_dom : ∀ j ∈ D, ∀ x : X, ∀ z ∈ {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i},
      R z x ∈ (A j).domain)
    (hAR_cont : ∀ j ∈ D, ∀ x : X, ContinuousOn (fun z ↦ applyLinearPMap (A j) (R z x))
      {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i})
    (hre : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : ℝ, 0 ≤ M ∧ ∃ q : Seminorm ℂ X,
      Continuous q ∧ ∀ x : X, ∀ z ∈ {z | ∀ i, r' i ≤ ‖z i‖ ∧ ‖z i‖ ≤ r'' i},
        p (R z x) + ∑ j ∈ D, p (applyLinearPMap (A j) (R z x)) ≤ M * q x) :
    (∀ j ∈ D, ∀ x : X, ∀ k ∈ natOrthant n, resolventKernelVec r R k x ∈ (A j).domain) ∧
    (∀ p : Seminorm ℂ X, Continuous p → ∃ M : ℝ, 0 ≤ M ∧ ∃ q : Seminorm ℂ X,
      Continuous q ∧ ∀ x : X, ∀ k ∈ natOrthant n,
        p (resolventKernelVec r R k x) ≤ M * (∏ i, r' i ^ k i) * q x ∧
        ∀ j ∈ D, p (applyLinearPMap (A j) (resolventKernelVec r R k x)) ≤
          M * (∏ i, r' i ^ k i) * q x) := by
  let Ω : Set (Fin n → ℂ) := {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i}
  have hΩ_open : IsOpen Ω := by
    rw [show Ω = ⋂ i : Fin n, ((fun z : Fin n → ℂ ↦ ‖z i‖) ⁻¹' Set.Ioi (r' i) ∩
        (fun z : Fin n → ℂ ↦ ‖z i‖) ⁻¹' Set.Iio (r'' i)) from by ext z; simp [Ω]]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_Ioi.preimage (continuous_norm.comp (continuous_apply i))).inter
        (isOpen_Iio.preimage (continuous_norm.comp (continuous_apply i)))
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := fun z hz i ↦ norm_pos_iff.1 ((hr' i).trans (hz i).1)
  have hdeform : ∀ (x : X) (ρ : Fin n → ℝ), (∀ i, r' i < ρ i) → (∀ i, ρ i ≤ r i) →
      ∀ k : Fin n → ℤ, resolventKernelVec r R k x = resolventKernelVec ρ R k x := by
    intro x ρ hρ1 hρ2 k; rw [resolventKernelVec_apply, resolventKernelVec_apply]; congr 1
    refine iteratedCircleIntegral_deform_annulus hr' hρ1 hρ2 hr_hi
      ((isWeaklyHolomorphicOnMV_def _ _).2 ⟨hΩ_open, fun ℓ ↦ ?_⟩)
    rw [show (fun z : Fin n → ℂ ↦ ℓ ((∏ i : Fin n, z i ^ (k i - 1)) • R z x)) =
        fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) * ℓ (R z x) from
        funext fun z ↦ by rw [map_smul, smul_eq_mul]]
    exact DifferentiableOn.mul (fun z hz ↦ (HasFDerivAt.finsetProd fun i _ ↦
      (((differentiableAt_apply i z).zpow (Or.inl (hΩ_nz z hz i))).hasFDerivAt)
      ).differentiableAt.differentiableWithinAt)
      (((isWeaklyHolomorphicOnMV_def _ _).1 (hR_hol x)).2 ℓ)
  let ρt : ℝ → Fin n → ℝ := fun t i ↦ r' i + t * (r i - r' i)
  have hlim_deform : ∀ (k : Fin n → ℤ) (v c : ℝ),
      (∀ (ρ : Fin n → ℝ), (∀ i, r' i < ρ i) → (∀ i, ρ i ≤ r i) →
        v ≤ (∏ i : Fin n, ρ i ^ k i) * c) → v ≤ (∏ i : Fin n, r' i ^ k i) * c := by
    intro k v c hρ_le
    have hprod : Tendsto (fun t : ℝ ↦ ∏ i : Fin n, ρt t i ^ k i) (𝓝[>] (0 : ℝ))
        (𝓝 (∏ i : Fin n, r' i ^ k i)) := by
      have hcoord : ∀ i : Fin n, Tendsto (fun t : ℝ ↦ ρt t i ^ k i) (𝓝[>] (0 : ℝ))
          (𝓝 (r' i ^ k i)) := fun i ↦
        (continuousAt_zpow₀ (r' i) (k i) (Or.inl (hr' i).ne')).tendsto.comp (by
          have hc : Continuous (fun t : ℝ ↦ r' i + t * (r i - r' i)) := by fun_prop
          simpa [ρt] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds)
      have hprod_aux : ∀ {m : ℕ} (f : Fin m → ℝ → ℝ) (L : Fin m → ℝ),
          (∀ i, Tendsto (f i) (𝓝[>] (0 : ℝ)) (𝓝 (L i))) →
          Tendsto (fun t ↦ ∏ i : Fin m, f i t) (𝓝[>] (0 : ℝ)) (𝓝 (∏ i : Fin m, L i)) := by
        intro m
        induction m with
        | zero => intro _ _ _; simp
        | succ m ih =>
          intro f L hf
          simp_rw [Fin.prod_univ_succ]
          exact (hf 0).mul (ih (fun j ↦ f j.succ) (fun j ↦ L j.succ) fun j ↦ hf j.succ)
      exact hprod_aux (fun i t ↦ ρt t i ^ k i) (fun i ↦ r' i ^ k i) hcoord
    refine ge_of_tendsto (hprod.mul_const c) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    exact hρ_le (ρt t) (fun i ↦ by dsimp [ρt]; nlinarith [hr_lo i])
      (fun i ↦ by dsimp [ρt]; nlinarith [hr_lo i])
  have hρ_sub_of : ∀ {ρ : Fin n → ℝ}, (∀ i, r' i < ρ i) → (∀ i, ρ i ≤ r i) → torus ρ ⊆ Ω :=
    fun hρ1 hρ2 z hz i ↦ by rw [mem_torus.1 hz i]; exact ⟨hρ1 i, (hρ2 i).trans_lt (hr_hi i)⟩
  have hΩ_sub_Λ : Ω ⊆ {z | ∀ i, r' i ≤ ‖z i‖ ∧ ‖z i‖ ≤ r'' i} := fun z hz i ↦
    ⟨(hz i).1.le, (hz i).2.le⟩
  refine ⟨fun j hj x k _ ↦ ?_, fun p hp ↦ ?_⟩
  · have htorus := hρ_sub_of hr_lo fun _ ↦ le_rfl
    exact (seminorm_applyLinearPMap_resolventKernelVec_le (hA_closed j hj)
      (fun i ↦ (hr' i).trans (hr_lo i))
      ((continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono htorus)
      (fun z hz ↦ hAR_dom j hj x z (htorus hz)) ((hAR_cont j hj x).mono htorus) k 0 continuous_const
      fun _ _ ↦ le_rfl).1
  · obtain ⟨M, hM, q, hq, hMq⟩ := hre p hp
    refine ⟨M, hM, q, hq, fun x k _ ↦ ⟨?_, fun j hj ↦ ?_⟩⟩
    · have hle := hlim_deform k (p (resolventKernelVec r R k x)) (M * q x) fun ρ hρ1 hρ2 ↦ by
        rw [hdeform x ρ hρ1 hρ2 k]
        exact seminorm_resolventKernelVec_le (fun i ↦ (hr' i).trans (hρ1 i))
          ((continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono (hρ_sub_of hρ1 hρ2)) k p hp
          fun z hz ↦ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg p _)).trans
            (hMq x z (hΩ_sub_Λ (hρ_sub_of hρ1 hρ2 hz)))
      linarith
    · have hle := hlim_deform k (p (applyLinearPMap (A j) (resolventKernelVec r R k x))) (M * q x)
        fun ρ hρ1 hρ2 ↦ by
          have hρs := hρ_sub_of hρ1 hρ2
          rw [hdeform x ρ hρ1 hρ2 k]
          refine (seminorm_applyLinearPMap_resolventKernelVec_le (hA_closed j hj)
            (fun i ↦ (hr' i).trans (hρ1 i))
            ((continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono hρs)
            (fun z hz ↦ hAR_dom j hj x z (hρs hz)) ((hAR_cont j hj x).mono hρs) k p hp
            fun z hz ↦ ?_).2
          have h1 : p (applyLinearPMap (A j) (R z x)) ≤
              ∑ j' ∈ D, p (applyLinearPMap (A j') (R z x)) :=
            Finset.single_le_sum (f := fun j' ↦ p (applyLinearPMap (A j') (R z x)))
              (fun _ _ ↦ apply_nonneg p _) hj
          linarith [apply_nonneg p (R z x), hMq x z (hΩ_sub_Λ (hρs hz))]
      linarith

private lemma hasZTransformOn_natOrthant_of_geom {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] {n : ℕ} {r' r r'' : Fin n → ℝ} (hr' : ∀ i, 0 < r' i)
    (hr_lo : ∀ i, r' i < r i) (hr_hi : ∀ i, r i < r'' i) {g : (Fin n → ℤ) → E}
    (hbd : ∀ P : Seminorm ℂ E, Continuous P → ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ natOrthant n,
      P (g k) ≤ C * ∏ i : Fin n, r' i ^ k i) :
    HasZTransformOn (natOrthant n) {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i} g := by
  let Ω : Set (Fin n → ℂ) := {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i}
  have hΩ_ne : Ω.Nonempty := ⟨fun i ↦ (r i : ℂ), fun i ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg ((hr' i).trans (hr_lo i)).le]
    exact ⟨hr_lo i, hr_hi i⟩⟩
  have hΩ_nz : ∀ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := fun z hz i ↦ norm_pos_iff.1 ((hr' i).trans (hz i).1)
  refine (hasZTransformOn_def (natOrthant n) Ω g).2
    ⟨⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩, hΩ_ne, fun z hz ↦
      (hasZTransformAt_def (natOrthant n) g z).2
        ⟨fun k _ ↦ zPowDefined_of_ne_zero (hΩ_nz z hz) (-k), fun P hP ↦ ?_⟩⟩
  obtain ⟨C, _, hCg⟩ := hbd P hP
  let e : natOrthant n ≃ (Fin n → ℕ) :=
    { toFun := fun k i ↦ (k.1 i).toNat
      invFun := fun m ↦ ⟨fun i ↦ (m i : ℤ), mem_natOrthant.2 fun _ ↦ Int.natCast_nonneg _⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦
        Int.toNat_of_nonneg (mem_natOrthant.1 k.2 i))
      right_inv := fun m ↦ funext fun i ↦ Int.toNat_natCast (m i) }
  have hpi : Summable fun m : Fin n → ℕ ↦ ∏ i : Fin n, (r' i / ‖z i‖) ^ m i :=
    summable_pi_prod_of_nonneg_zan (fun i m ↦
      pow_nonneg (div_nonneg (hr' i).le ((hr' i).trans (hz i).1).le) m) fun i ↦
      summable_geometric_of_lt_one (div_nonneg (hr' i).le ((hr' i).trans (hz i).1).le)
        ((div_lt_one ((hr' i).trans (hz i).1)).2 (hz i).1)
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg P _) (mvNormZPow_nonneg _ _))
    (fun k ↦ ?_) ((e.summable_iff.2 (hpi.mul_left C)).congr fun _ ↦ rfl)
  have hprod_eq : (∏ i : Fin n, r' i ^ k.1 i) * mvNormZPow z (-k.1) =
      ∏ i : Fin n, (r' i / ‖z i‖) ^ (k.1 i).toNat := by
    rw [mvNormZPow_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hk_eq : k.1 i = ((k.1 i).toNat : ℤ) :=
      (Int.toNat_of_nonneg (mem_natOrthant.1 k.2 i)).symm
    conv_lhs => rw [Pi.neg_apply, hk_eq, zpow_neg, zpow_natCast, zpow_natCast]
    rw [div_pow, div_eq_mul_inv]
  calc P (g k.1) * mvNormZPow z (-k.1)
      ≤ (C * ∏ i : Fin n, r' i ^ k.1 i) * mvNormZPow z (-k.1) :=
        mul_le_mul_of_nonneg_right (hCg k.1 k.2) (mvNormZPow_nonneg _ _)
    _ = C * ∏ i : Fin n, (r' i / ‖z i‖) ^ (k.1 i).toNat := by rw [mul_assoc, hprod_eq]

/-- Cauchy contour deformation from `torus r` to `torus r'` on an open polyannulus
`Ω = {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i}` yields bounded operators `AG j k ∈ L(X)` representing
`A_j G(k)` on `natOrthant n`, the operator-level strong-topology seminorm bound
`P (G k) + ∑ j ∈ D, P (AG j k) ≤ M_P * ∏ i, r' i ^ k i` (`M_P > 0`), and existence of the
`L(X)`-valued multidimensional $Z$-transforms of `G` and `AG j` on `Ω` (`Example zan`, `L694–L711`).
Explicitly assumes `hAR_cont` (`z ↦ A_j (R z x)` continuous on `Ω`) to commute `A_j` under the
weak torus contour integral in a general barrelled `SCLCS`. -/
theorem example_zan_kernel_bound [BarrelledSpace ℂ X] {n : ℕ} {D : Finset (Fin n → ℤ)}
    {A : (Fin n → ℤ) → (X →ₗ.[ℂ] X)}
    (hA_closed : ∀ j ∈ D, IsClosed ((A j).graph : Set (X × X)))
    {r' r r'' : Fin n → ℝ} (hr' : ∀ i, 0 < r' i) (hr_lo : ∀ i, r' i < r i)
    (hr_hi : ∀ i, r i < r'' i) {R : (Fin n → ℂ) → (X →L[ℂ] X)}
    (hR_hol : ∀ x : X, IsWeaklyHolomorphicOnMV (fun z ↦ R z x)
      {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i})
    (hAR_dom : ∀ j ∈ D, ∀ x : X, ∀ z ∈ {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i},
      R z x ∈ (A j).domain)
    (hAR_cont : ∀ j ∈ D, ∀ x : X, ContinuousOn (fun z ↦ applyLinearPMap (A j) (R z x))
      {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i})
    (hre : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : ℝ, 0 ≤ M ∧ ∃ q : Seminorm ℂ X,
      Continuous q ∧ ∀ x : X, ∀ z ∈ {z | ∀ i, r' i ≤ ‖z i‖ ∧ ‖z i‖ ≤ r'' i},
        p (R z x) + ∑ j ∈ D, p (applyLinearPMap (A j) (R z x)) ≤ M * q x) :
    let Ω : Set (Fin n → ℂ) := {z | ∀ i, r' i < ‖z i‖ ∧ ‖z i‖ < r'' i}
    let G := resolventKernel r R (fun i ↦ (hr' i).trans (hr_lo i)) fun x ↦
      (continuousOn_of_isWeaklyHolomorphicOnMV (hR_hol x)).mono
        fun z hz i ↦ by rw [mem_torus.1 hz i]; exact ⟨hr_lo i, hr_hi i⟩
    ∃ AG : (Fin n → ℤ) → (Fin n → ℤ) → (X →L[ℂ] X),
      (∀ j ∈ D, ∀ k ∈ natOrthant n, ∀ x : X,
        G k x ∈ (A j).domain ∧ applyLinearPMap (A j) (G k x) = AG j k x) ∧
      (∀ P : Seminorm ℂ (X →L[ℂ] X), Continuous P → ∃ M_P : ℝ, 0 < M_P ∧
        ∀ k ∈ natOrthant n, P (G k) + ∑ j ∈ D, P (AG j k) ≤ M_P * ∏ i, r' i ^ k i) ∧
      HasZTransformOn (natOrthant n) Ω G ∧
      ∀ j ∈ D, HasZTransformOn (natOrthant n) Ω (AG j) := by
  intro Ω G
  classical
  have hG_val : ∀ k x, G k x = resolventKernelVec r R k x := fun k x ↦
    resolventKernel_apply r R _ _ k x
  obtain ⟨hdom_vec, hpt_vec⟩ :=
    zan_pointwise_bounds hA_closed hr' hr_lo hr_hi hR_hol hAR_dom hAR_cont hre
  have hdom_A : ∀ j ∈ D, ∀ x : X, ∀ k ∈ natOrthant n, G k x ∈ (A j).domain :=
    fun j hj x k hk ↦ by rw [hG_val]; exact hdom_vec j hj x k hk
  let L (j : Fin n → ℤ) (hj : j ∈ D) (k : Fin n → ℤ) (hk : k ∈ natOrthant n) : X →ₗ[ℂ] X :=
    { toFun := fun x ↦ applyLinearPMap (A j) (G k x)
      map_add' := fun x y ↦ by
        have hx := hdom_A j hj x k hk
        have hy := hdom_A j hj y k hk
        have hxy := hdom_A j hj (x + y) k hk
        rw [applyLinearPMap_of_mem hxy, applyLinearPMap_of_mem hx, applyLinearPMap_of_mem hy,
          show (⟨G k (x + y), hxy⟩ : (A j).domain) = ⟨G k x, hx⟩ + ⟨G k y, hy⟩ from
            Subtype.ext (map_add (G k) x y), (A j).map_add]
      map_smul' := fun c x ↦ by
        have hx := hdom_A j hj x k hk
        have hcx := hdom_A j hj (c • x) k hk
        rw [RingHom.id_apply, applyLinearPMap_of_mem hcx, applyLinearPMap_of_mem hx,
          show (⟨G k (c • x), hcx⟩ : (A j).domain) = c • ⟨G k x, hx⟩ from
            Subtype.ext (map_smul (G k) c x), (A j).map_smul] }
  let mkAG (j : Fin n → ℤ) (hj : j ∈ D) (k : Fin n → ℤ) (hk : k ∈ natOrthant n) : X →L[ℂ] X :=
    { toLinearMap := L j hj k hk
      cont := continuous_of_continuousAt_zero (L j hj k hk) (by
        rw [ContinuousAt, map_zero]
        have _ : PolynormableSpace ℂ X := LocallyConvex.polynormableSpace_complex
        rw [(PolynormableSpace.hasBasis_zero_ball ℂ X).tendsto_iff
          (PolynormableSpace.hasBasis_zero_ball ℂ X)]
        intro p hp
        obtain ⟨M, hM, q, hq, hbd⟩ := hpt_vec p hp
        let C : NNReal := ⟨M * (∏ i : Fin n, r' i ^ k i) + 1,
          add_nonneg (mul_nonneg hM (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (hr' _).le _))
            zero_le_one⟩
        refine ⟨C • q, continuous_const.mul hq, fun x hx ↦ ?_⟩
        rw [Seminorm.mem_ball_zero] at hx ⊢
        calc p (L j hj k hk x)
            = p (applyLinearPMap (A j) (resolventKernelVec r R k x)) := by
              change p (applyLinearPMap (A j) (G k x)) = _; rw [hG_val]
          _ ≤ M * (∏ i : Fin n, r' i ^ k i) * q x := (hbd x k hk).2 j hj
          _ ≤ (C : ℝ) * q x := mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right zero_le_one) (apply_nonneg q x)
          _ < 1 := hx) }
  let AG : (Fin n → ℤ) → (Fin n → ℤ) → (X →L[ℂ] X) := fun j k ↦
    if h : j ∈ D ∧ k ∈ natOrthant n then mkAG j h.1 k h.2 else 0
  have hAG_rep : ∀ j ∈ D, ∀ k ∈ natOrthant n, ∀ x : X,
      G k x ∈ (A j).domain ∧ applyLinearPMap (A j) (G k x) = AG j k x := fun j hj k hk x ↦
    ⟨hdom_A j hj x k hk, by
      dsimp only [AG]
      split_ifs with h
      · rfl
      · exact absurd ⟨hj, hk⟩ h⟩
  have hP_bound : ∀ P : Seminorm ℂ (X →L[ℂ] X), Continuous P → ∃ M_P : ℝ, 0 < M_P ∧
      ∀ k ∈ natOrthant n, P (G k) + ∑ j ∈ D, P (AG j k) ≤ M_P * ∏ i, r' i ^ k i := by
    intro P hP
    obtain ⟨S, p, hS_bdd, hp_cont, hP_le⟩ := clm_seminorm_bound_of_pointwise P hP
    obtain ⟨M, hM, q, hq_cont, hbd⟩ := hpt_vec p hp_cont
    obtain ⟨B, hB_pos, hqS⟩ := vonNBounded_seminorm_bound hS_bdd hq_cont
    have hM_nn : 0 ≤ (1 + (D.card : ℝ)) * (M * B) :=
      mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) (mul_nonneg hM hB_pos.le)
    refine ⟨(1 + (D.card : ℝ)) * (M * B) + 1, by linarith, fun k hk ↦ ?_⟩
    have hprod_nn : 0 ≤ ∏ i : Fin n, r' i ^ k i :=
      Finset.prod_nonneg fun i _ ↦ zpow_nonneg (hr' i).le (k i)
    let c : ℝ := M * B * ∏ i : Fin n, r' i ^ k i
    have hc_nn : 0 ≤ c := mul_nonneg (mul_nonneg hM hB_pos.le) hprod_nn
    have hPG : P (G k) ≤ c := hP_le (G k) hc_nn fun x hx ↦ by
      rw [hG_val]
      exact (hbd x k hk).1.trans (by
        change M * (∏ i : Fin n, r' i ^ k i) * q x ≤ M * B * ∏ i : Fin n, r' i ^ k i
        rw [mul_right_comm M B]
        exact mul_le_mul_of_nonneg_left (hqS x hx) (mul_nonneg hM hprod_nn))
    have hPAG : ∀ j ∈ D, P (AG j k) ≤ c := fun j hj ↦ hP_le (AG j k) hc_nn fun x hx ↦ by
      rw [← (hAG_rep j hj k hk x).2, hG_val]
      exact ((hbd x k hk).2 j hj).trans (by
        change M * (∏ i : Fin n, r' i ^ k i) * q x ≤ M * B * ∏ i : Fin n, r' i ^ k i
        rw [mul_right_comm M B]
        exact mul_le_mul_of_nonneg_left (hqS x hx) (mul_nonneg hM hprod_nn))
    calc P (G k) + ∑ j ∈ D, P (AG j k)
        ≤ c + ∑ _j ∈ D, c := add_le_add hPG (Finset.sum_le_sum hPAG)
      _ = (1 + (D.card : ℝ)) * (M * B) * ∏ i : Fin n, r' i ^ k i := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [c]; ring
      _ ≤ ((1 + (D.card : ℝ)) * (M * B) + 1) * ∏ i : Fin n, r' i ^ k i :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hprod_nn
  refine ⟨AG, hAG_rep, hP_bound,
    hasZTransformOn_natOrthant_of_geom hr' hr_lo hr_hi fun P hP ↦ ?_,
    fun j hj ↦ hasZTransformOn_natOrthant_of_geom hr' hr_lo hr_hi fun P hP ↦ ?_⟩
  · obtain ⟨M_P, hM_P, hle⟩ := hP_bound P hP
    exact ⟨M_P, hM_P.le, fun k hk ↦
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ apply_nonneg P _)).trans (hle k hk)⟩
  · obtain ⟨M_P, hM_P, hle⟩ := hP_bound P hP
    refine ⟨M_P, hM_P.le, fun k hk ↦ ?_⟩
    have h1 : P (AG j k) ≤ ∑ j' ∈ D, P (AG j' k) :=
      Finset.single_le_sum (f := fun j' ↦ P (AG j' k)) (fun _ _ ↦ apply_nonneg P _) hj
    linarith [apply_nonneg P (G k), hle k hk]

end ZanKernelBounds

end Papers.arxiv_2602_13381
