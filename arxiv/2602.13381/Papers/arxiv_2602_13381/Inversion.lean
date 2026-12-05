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

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Multidimensional $Z$-Transform Inversion, Uniqueness, and Binomial Example (`arXiv:2602.13381`)

This module formalizes the multidimensional vector-valued $Z$-transform inversion formula on a
polydisc torus, uniqueness of the multidimensional and one-dimensional vector-valued
$Z$-transforms on nonempty open domains, and both the literal counterexample and the repaired
formulation of the 2D binomial $Z$-transform example inside `namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

section PrivateInversionHelpers

private lemma hasZTransformOn_at {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (hf : HasZTransformOn D Ω f) {z : Fin n → ℂ} (hz : z ∈ Ω) : HasZTransformAt D f z :=
  ((hasZTransformOn_def D Ω f).1 hf).2.2 z hz

private lemma hasZTransformAt_seminorm {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} {D : Set (Fin n → ℤ)} {f : (Fin n → ℤ) → X} {z : Fin n → ℂ}
    (hz : HasZTransformAt D f z) (p : Seminorm ℂ X) (hp : Continuous p) :
    Summable fun k : D ↦ p (f k.1) * mvNormZPow z (-k.1) :=
  ((hasZTransformAt_def D f z).1 hz).2 p hp

private lemma exists_forall_ne_zero_of_isOpen {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) : ∃ z ∈ Ω, ∀ i : Fin n, z i ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen z₀ hz₀
  let z : Fin n → ℂ := fun i ↦ if z₀ i = 0 then ((ε / 2 : ℝ) : ℂ) else z₀ i
  have hdist : dist z z₀ < ε := (dist_pi_lt_iff hε).2 fun i ↦ by
    dsimp [z]
    split_ifs with hzi
    · rw [hzi, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · simpa [dist_self] using hε
  exact ⟨z, hsub hdist, fun i ↦ by
    dsimp [z]; split_ifs with hzi; exacts [Complex.ofReal_ne_zero.2 (half_pos hε).ne', hzi]⟩

private lemma exists_pos_lt_norm_and_lt {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ i : Fin n, δ < ‖z i‖ := by
  induction n with
  | zero => exact ⟨ε / 2, half_pos hε, half_lt_self hε, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨δ', hδ'_pos, hδ'_lt, hδ'_norm⟩ := ih (Fin.tail z) (fun j ↦ hz j.succ)
    have hz0 : 0 < ‖z 0‖ := norm_pos_iff.2 (hz 0)
    refine ⟨min δ' (‖z 0‖ / 2), lt_min hδ'_pos (half_pos hz0),
      (min_le_left _ _).trans_lt hδ'_lt, fun i ↦ Fin.cases ?_ ?_ i⟩
    · exact (min_le_right _ _).trans_lt (half_lt_self hz0)
    · exact fun j ↦ (min_le_left _ _).trans_lt (hδ'_norm j)

private lemma pi_sphere_zero_abs_eq_torus {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    (Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|) = torus r := by
  ext z
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Metric.mem_sphere, dist_zero_right,
    mem_torus]
  exact forall_congr' fun i ↦ by rw [abs_of_pos (hr i)]

private lemma iteratedCircleIntegralAt_smul_const {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) {φ : (Fin n → ℂ) → ℂ}
    (hφ : ContinuousOn φ (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|)) (x : X) :
    iteratedCircleIntegralAt c r (fun ζ ↦ φ ζ • x) = (iteratedCircleIntegralAt c r φ) • x := by
  rw [LocallyConvex.eq_iff_forall_strongDual]
  intro ℓ
  rw [map_iteratedCircleIntegralAt c r (hφ.fun_smul continuousOn_const) ℓ, map_smul, smul_eq_mul]
  have hφ' : ContinuousOn (fun ζ ↦ ℓ (φ ζ • x))
      (Set.pi Set.univ fun i ↦ Metric.sphere (c i) |r i|) :=
    ℓ.continuous.comp_continuousOn (hφ.fun_smul continuousOn_const)
  rw [iteratedCircleIntegralAt_congr (X := ℂ) c r hφ' (fun ζ _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm])]
  simpa only [smul_eq_mul, mul_comm (ℓ x)] using
    iteratedCircleIntegralAt_const_smul (X := ℂ) (ℓ x) c r hφ

private lemma iteratedCircleIntegral_zero_const {X : Type*} [AddCommGroup X] [Module ℂ X]
    [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {n : ℕ} (r : Fin n → ℝ) :
    iteratedCircleIntegral r (fun _ ↦ (0 : X)) = 0 := by
  have heq : (fun _ : Fin n → ℂ ↦ (0 : X)) = fun _ ↦ (0 : ℂ) • (0 : X) := funext fun _ ↦ by simp
  rw [iteratedCircleIntegral_def, heq, iteratedCircleIntegralAt_smul_const 0 r continuousOn_const]
  simp

private lemma circleIntegral_zero_zpow {r : ℝ} (hr : 0 < r) (m : ℤ) :
    (∮ z in C(0, r), z ^ m) = if m = -1 then 2 * Real.pi * Complex.I else 0 := by
  by_cases hm : m = -1
  · subst hm; simp only [↓reduceIte, zpow_neg_one]
    simpa only [sub_zero] using
      circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (Metric.mem_ball_self hr)
  · simp only [hm, ↓reduceIte]
    simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne hm 0 0 r

private lemma two_pi_I_pow_ne_zero (n : ℕ) : (2 * (Real.pi : ℂ) * Complex.I) ^ n ≠ 0 :=
  pow_ne_zero n (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)

private lemma polydisc_eq_ball_of_pos {n : ℕ} (lam : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε) :
    polydisc lam ε = Metric.ball lam ε := by
  ext z; rw [mem_polydisc, Metric.mem_ball, dist_pi_lt_iff hε]
  exact forall_congr' fun i ↦ by rw [dist_eq_norm]

private lemma isPathConnected_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsPathConnected {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
  let S : Set ℂ := {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}
  let r : ℝ := (a + b) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt ha har
  let base : ℂ := (r : ℂ)
  have hbase_norm : ‖base‖ = r := by simp [base, abs_of_pos hr_pos]
  have hrot : ∀ θ : ℝ, JoinedIn S base ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := fun θ ↦ by
    let γ : unitInterval → ℂ := fun t ↦ (r : ℂ) * Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)
    refine ⟨⟨⟨γ, by dsimp [γ]; fun_prop⟩, by simp [γ, base], by simp [γ]⟩, fun t ↦ ?_⟩
    have hnt : ‖γ t‖ = r := by
      dsimp [γ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨hnt.symm ▸ har, hnt.symm ▸ hrb⟩
  refine ⟨base, ⟨hbase_norm.symm ▸ har, hbase_norm.symm ▸ hrb⟩, fun w hw ↦ ?_⟩
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt ha hw.1
  let u : ℂ := ((r / ‖w‖ : ℝ) : ℂ) * w
  have hu_norm : ‖u‖ = r := by
    dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos hw_pos), div_mul_cancel₀ _ hw_pos.ne']
  have hu_eq : u = (r : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, hu_norm]
  have hbu : JoinedIn S base u := by
    have h := hrot (Complex.arg u)
    rwa [← hu_eq] at h
  let η : unitInterval → ℂ := fun t ↦
    ((((1 - (t : ℝ)) * r + (t : ℝ) * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w
  refine hbu.trans
    ⟨⟨⟨η, by dsimp [η]; fun_prop⟩, by simp [η, u], by simp [η, hw_pos.ne']⟩, fun t ↦ ?_⟩
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  let ρ : ℝ := (1 - (t : ℝ)) * r + (t : ℝ) * ‖w‖
  have hρ_lo : a < ρ := by
    have hmin : a < min r ‖w‖ := lt_min har hw.1
    calc a = (1 - (t : ℝ)) * a + (t : ℝ) * a := by ring
      _ < (1 - (t : ℝ)) * min r ‖w‖ + (t : ℝ) * min r ‖w‖ := by nlinarith
      _ ≤ ρ := by dsimp [ρ]; gcongr; exacts [min_le_left _ _, min_le_right _ _]
  have hρ_hi : ρ < b := by
    have hmax : max r ‖w‖ < b := max_lt hrb hw.2
    calc ρ ≤ (1 - (t : ℝ)) * max r ‖w‖ + (t : ℝ) * max r ‖w‖ := by
          dsimp [ρ]; gcongr; exacts [le_max_left _ _, le_max_right _ _]
      _ < (1 - (t : ℝ)) * b + (t : ℝ) * b := by nlinarith
      _ = b := by ring
  have hnt : ‖η t‖ = ρ := by
    dsimp [η, ρ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (lt_of_le_of_lt ha hρ_lo) hw_pos), div_mul_cancel₀ _ hw_pos.ne']
  exact ⟨hnt.symm ▸ hρ_lo, hnt.symm ▸ hρ_hi⟩

private lemma zpow_le_zpow_of_sign {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℤ}
    (hle : if 0 ≤ m then a ≤ b else b ≤ a) : a ^ m ≤ b ^ m := by
  by_cases hm : 0 ≤ m
  · simp only [hm, ↓reduceIte] at hle
    lift m to ℕ using hm
    exact_mod_cast pow_le_pow_left₀ ha.le hle m
  · simp only [hm, ↓reduceIte] at hle
    have hm_neg : 0 ≤ -m := by omega
    lift -m to ℕ using hm_neg with k hk
    have hmk : m = -(k : ℤ) := by omega
    rw [hmk, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hb k) (pow_le_pow_left₀ hb.le hle k)

private lemma isWeaklyHolomorphicOnMV_zTransform_of_ne_zero {X : Type*} [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {U : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (hU_open : IsOpen U) (hU_ne : ∀ z ∈ U, ∀ i : Fin n, z i ≠ 0)
    (hf : HasZTransformOn D U f) :
    IsWeaklyHolomorphicOnMV (zTransform D f) U := by
  classical
  rw [isWeaklyHolomorphicOnMV_def]
  refine ⟨hU_open, fun ℓ ζ hζ ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open ζ hζ
  have hpolyε : polydisc ζ ε ⊆ U := by rwa [polydisc_eq_ball_of_pos ζ hε]
  obtain ⟨ρ, hρ_pos, hρε, hρ_lt_norm⟩ := exists_pos_lt_norm_and_lt ζ (hU_ne ζ hζ) hε
  let w : (Fin n → Bool) → Fin n → ℂ := fun s i ↦
    (((if s i then ‖ζ i‖ + ρ else ‖ζ i‖ - ρ) / ‖ζ i‖ : ℝ) : ℂ) * ζ i
  have hw_mem : ∀ s : Fin n → Bool, w s ∈ U := fun s ↦ hpolyε (mem_polydisc.2 fun i ↦ by
    have hζi : ‖ζ i‖ ≠ 0 := (norm_pos_iff.2 (hU_ne ζ hζ i)).ne'
    have hsub : w s i - ζ i = (((if s i then ρ else -ρ) / ‖ζ i‖ : ℝ) : ℂ) * ζ i := by
      dsimp [w]; split_ifs <;> push_cast <;> field_simp [hζi] <;> ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (norm_pos_iff.2 (hU_ne ζ hζ i)), div_mul_cancel₀ _ hζi]
    split_ifs <;> simp [abs_of_pos hρ_pos, hρε])
  have hw_norm : ∀ (s : Fin n → Bool) (i : Fin n),
      ‖w s i‖ = if s i then ‖ζ i‖ + ρ else ‖ζ i‖ - ρ := fun s i ↦ by
    have hζi : 0 < ‖ζ i‖ := norm_pos_iff.2 (hU_ne ζ hζ i)
    have hnum_pos : 0 < if s i then ‖ζ i‖ + ρ else ‖ζ i‖ - ρ := by
      split_ifs <;> linarith [hρ_lt_norm i]
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hnum_pos hζi), div_mul_cancel₀ _ hζi.ne']
  let p : Seminorm ℂ X := (normSeminorm ℂ ℂ).comp ℓ.toLinearMap
  let M : D → ℝ := fun k ↦ ∑ s : Fin n → Bool, ‖ℓ (f k.1)‖ * mvNormZPow (w s) (-k.1)
  have hM : Summable M := summable_sum fun s _ ↦ by
    simpa [p] using hasZTransformAt_seminorm (hasZTransformOn_at hf (hw_mem s))
      p (continuous_norm.comp ℓ.continuous)
  let g : D → (Fin n → ℂ) → ℂ := fun k z ↦ mvZPow z (-k.1) * ℓ (f k.1)
  have hbd : ∀ z ∈ polydisc ζ ρ, ∀ k : D, ‖g k z‖ ≤ M k := fun z hz k ↦ by
    have hz_pos : ∀ i : Fin n, 0 < ‖z i‖ := fun i ↦ by
      have h1 : ‖ζ i‖ - ‖z i‖ ≤ ‖z i - ζ i‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le (ζ i) (z i)
      linarith [(mem_polydisc.1 hz) i, hρ_lt_norm i]
    let s₀ : Fin n → Bool := fun i ↦ decide (0 ≤ (-k.1) i)
    have hnorm_prod : mvNormZPow z (-k.1) ≤ mvNormZPow (w s₀) (-k.1) := by
      rw [mvNormZPow_def, mvNormZPow_def]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ zpow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
      have hws_pos : 0 < ‖w s₀ i‖ := by rw [hw_norm]; split_ifs <;> linarith [hρ_lt_norm i]
      refine zpow_le_zpow_of_sign (hz_pos i) hws_pos ?_
      rw [hw_norm]
      by_cases hm : 0 ≤ (-k.1) i
      · have hs₀ : s₀ i = true := decide_eq_true hm
        simp only [hm, hs₀, ↓reduceIte]
        have htri := norm_add_le (z i - ζ i) (ζ i); rw [sub_add_cancel] at htri
        linarith [(mem_polydisc.1 hz) i]
      · have hs₀ : s₀ i = false := decide_eq_false hm
        simp only [hm, hs₀, ↓reduceIte, Bool.false_eq_true]
        have h1 : ‖ζ i‖ - ‖z i‖ ≤ ‖z i - ζ i‖ := by
          simpa only [norm_sub_rev] using norm_sub_norm_le (ζ i) (z i)
        linarith [(mem_polydisc.1 hz) i]
    calc ‖g k z‖ = ‖ℓ (f k.1)‖ * mvNormZPow z (-k.1) := by rw [norm_mul, norm_mvZPow, mul_comm]
      _ ≤ ‖ℓ (f k.1)‖ * mvNormZPow (w s₀) (-k.1) :=
          mul_le_mul_of_nonneg_left hnorm_prod (norm_nonneg _)
      _ ≤ M k := Finset.single_le_sum (fun s _ ↦
          mul_nonneg (norm_nonneg _) (mvNormZPow_nonneg (w s) (-k.1))) (Finset.mem_univ s₀)
  have hg_diff : ∀ k : D, DifferentiableOn ℂ (g k) (polydisc ζ ρ) := fun k z hz ↦ by
    have hzU : z ∈ U := hpolyε (mem_polydisc.2 fun i ↦ ((mem_polydisc.1 hz) i).trans hρε)
    have hprod : DifferentiableAt ℂ (fun y : Fin n → ℂ ↦ ∏ i : Fin n, y i ^ (-k.1 i)) z :=
      (HasFDerivAt.finsetProd fun i _ ↦
        (((differentiableAt_apply i z).zpow (Or.inl (hU_ne z hzU i))).hasFDerivAt)).differentiableAt
    have hfn : g k = fun y : Fin n → ℂ ↦ (∏ i : Fin n, y i ^ (-k.1 i)) * ℓ (f k.1) :=
      funext fun y ↦ by dsimp [g]; simp only [mvZPow_def, Pi.neg_apply]
    rw [hfn]; exact (hprod.mul_const (ℓ (f k.1))).differentiableWithinAt
  have hunif : TendstoUniformlyOn (fun s : Finset D ↦ fun z ↦ ∑ k ∈ s, g k z)
      (fun z ↦ ℓ (zTransform D f z)) atTop (polydisc ζ ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hM (δ / 2) (half_pos hδ)
    refine eventually_atTop.2 ⟨s₀, fun s hs z hz ↦ ?_⟩
    have hzU : z ∈ U := hpolyε (mem_polydisc.2 fun i ↦ ((mem_polydisc.1 hz) i).trans hρε)
    have hsum_ℓ := ((hasZTransformOn_at hf hzU).summable.hasSum).map ℓ ℓ.continuous
    have hts_ℓ : Summable fun k : D ↦ g k z := by
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using hsum_ℓ.summable
    have hheq : ℓ (zTransform D f z) = ∑' k : D, g k z := by
      simpa only [zTransform_apply, Function.comp_def, map_smul, smul_eq_mul] using
        hsum_ℓ.tsum_eq.symm
    have htail : ‖(∑' k : D, g k z) - ∑ k ∈ s, g k z‖ ≤ δ / 2 := by
      refine le_of_tendsto ((continuous_norm.continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).tendsto.comp hts_ℓ.hasSum)
        (Filter.eventually_atTop.2 ⟨s, fun t hst ↦ ?_⟩)
      change ‖(∑ k ∈ t, g k z) - ∑ k ∈ s, g k z‖ ≤ δ / 2
      rw [← Finset.sum_sdiff hst, add_sub_cancel_right]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hbd z hz k).trans
        ((Real.le_norm_self _).trans (hs₀ _ (Disjoint.mono_right hs Finset.sdiff_disjoint)).le))
    rw [dist_eq_norm, hheq]; exact htail.trans_lt (half_lt_self hδ)
  have hdiff := hunif.differentiableOn (Eventually.of_forall fun s ↦
    DifferentiableOn.fun_sum fun k _ ↦ hg_diff k) (isOpen_polydisc ζ ρ)
  exact (hdiff.differentiableAt ((isOpen_polydisc ζ ρ).mem_nhds
    (mem_polydisc.2 fun _ ↦ by simpa using hρ_pos))).differentiableWithinAt

private lemma eqOn_zero_of_pi_isOpen_isPreconnected {n : ℕ} {S : Fin n → Set ℂ}
    (hS_open : ∀ i, IsOpen (S i)) (hS_conn : ∀ i, IsPreconnected (S i))
    {g : (Fin n → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (Set.pi Set.univ S))
    {z₀ : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hz₀ : ∀ i, z₀ i ∈ S i)
    (hzero : ∀ z ∈ polydisc z₀ r, g z = 0) :
    Set.EqOn g 0 (Set.pi Set.univ S) := by
  induction n with
  | zero => intro z _; exact hzero z (mem_polydisc.2 fun i ↦ Fin.elim0 i)
  | succ n ih =>
    have htail_zero : ∀ u ∈ Metric.ball (z₀ 0) r ∩ S 0, ∀ ζ' ∈ Set.pi Set.univ (Fin.tail S),
        g (Fin.cons u ζ') = 0 := fun u hu ζ' hζ' ↦ by
      have hcons_diff : DifferentiableOn ℂ (fun y ↦ g (Fin.cons u y))
          (Set.pi Set.univ (Fin.tail S)) :=
        hg_diff.comp (differentiable_pi.2 fun i ↦ Fin.cases (differentiable_const u)
          (fun j ↦ differentiable_apply j) i).differentiableOn
          fun y hy i _ ↦ Fin.cases hu.2 (fun j ↦ hy j (Set.mem_univ j)) i
      exact ih (fun j ↦ hS_open j.succ) (fun j ↦ hS_conn j.succ) hcons_diff
        (fun j ↦ hz₀ j.succ) (fun y hy ↦ hzero (Fin.cons u y) (mem_polydisc.2 fun i ↦
          Fin.cases (by simpa [Metric.mem_ball, dist_eq_norm] using hu.1)
            (fun j ↦ (mem_polydisc.1 hy) j) i)) hζ'
    intro z hz
    let ζ' : Fin n → ℂ := Fin.tail z
    have hζ' : ζ' ∈ Set.pi Set.univ (Fin.tail S) := fun j _ ↦ hz j.succ (Set.mem_univ _)
    have hslice_diff : DifferentiableOn ℂ (fun u ↦ g (Fin.cons u ζ')) (S 0) :=
      hg_diff.comp (differentiable_pi.2 fun i ↦ Fin.cases differentiable_id
        (fun j ↦ differentiable_const (ζ' j)) i).differentiableOn
        fun u hu i _ ↦ Fin.cases hu (fun j ↦ hζ' j (Set.mem_univ j)) i
    have hslice_an : AnalyticOnNhd ℂ (fun u ↦ g (Fin.cons u ζ')) (S 0) :=
      (Complex.analyticOnNhd_iff_differentiableOn (hS_open 0)).2 hslice_diff
    have hev : (fun u ↦ g (Fin.cons u ζ')) =ᶠ[𝓝 (z₀ 0)] 0 :=
      Filter.eventuallyEq_of_mem ((Metric.isOpen_ball.inter (hS_open 0)).mem_nhds
        ⟨Metric.mem_ball_self hr, hz₀ 0⟩) fun u hu ↦ htail_zero u hu ζ' hζ'
    simpa only [Fin.cons_self_tail, ζ', Pi.zero_apply] using
      hslice_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hS_conn 0) (hz₀ 0) hev
        (hz 0 (Set.mem_univ 0))

end PrivateInversionHelpers

section InversionTheorems

/-- Multidimensional $Z$-transform inversion formula on a polydisc torus `torus r ⊆ Ω` in a
sequentially complete Hausdorff locally convex complex space. -/
theorem inversion_zTransform {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X} {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, 0 < r i) (hrΩ : torus r ⊆ Ω) (hf : HasZTransformOn D Ω f) :
    ∀ k ∈ D, f k = ((2 * (Real.pi : ℂ) * Complex.I) ^ n)⁻¹ •
      iteratedCircleIntegral r fun z ↦
        (∏ i : Fin n, z i ^ (k i - 1)) • zTransform D f z := by
  intro k hk
  let S : Set (Fin n → ℂ) := Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|
  have hS_eq : S = torus r := pi_sphere_zero_abs_eq_torus hr
  let r₀ : Fin n → ℂ := fun i ↦ (r i : ℂ)
  have hr₀_torus : r₀ ∈ torus r := mem_torus.2 fun i ↦ by simp [r₀, abs_of_pos (hr i)]
  have hS_ne : ∀ z ∈ S, ∀ i : Fin n, z i ≠ 0 := fun z hz i ↦
    norm_pos_iff.1 ((mem_torus.1 (hS_eq ▸ hz) i).symm ▸ hr i)
  let g : D → (Fin n → ℂ) → X := fun l z ↦ (∏ i : Fin n, z i ^ (k i - 1 - l.1 i)) • f l.1
  have hg_cont : ∀ l : D, ContinuousOn (g l) S := fun l ↦
    (continuousOn_finsetProd Finset.univ fun i _ ↦
      (continuous_apply i).continuousOn.zpow₀ (k i - 1 - l.1 i) fun z hz ↦
        Or.inl (hS_ne z hz i)).fun_smul continuousOn_const
  have hg_bound : ∀ p : Seminorm ℂ X, Continuous p → ∃ M : D → ℝ, Summable M ∧
      ∀ l : D, ∀ z ∈ S, p (g l z) ≤ M l := fun p hp ↦ by
    let C : ℝ := ∏ i : Fin n, r i ^ (k i - 1)
    refine ⟨fun l ↦ C * (p (f l.1) * mvNormZPow r₀ (-l.1)),
      (hasZTransformAt_seminorm (hasZTransformOn_at hf (hrΩ hr₀_torus)) p hp).mul_left C,
      fun l z hz ↦ ?_⟩
    have hzi_norm : ∀ i, ‖z i‖ = r i := fun i ↦ mem_torus.1 (hS_eq ▸ hz) i
    have hprod_eq : ‖∏ i : Fin n, z i ^ (k i - 1 - l.1 i)‖ = C * mvNormZPow r₀ (-l.1) := by
      rw [norm_prod, mvNormZPow_def]
      calc ∏ i : Fin n, ‖z i ^ (k i - 1 - l.1 i)‖
          = ∏ i : Fin n, r i ^ (k i - 1) * r i ^ (-l.1 i) := Finset.prod_congr rfl fun i _ ↦ by
            rw [norm_zpow, hzi_norm i, sub_eq_add_neg, zpow_add₀ (hr i).ne']
        _ = C * ∏ i : Fin n, ‖r₀ i‖ ^ (-l.1 i) := by
            rw [Finset.prod_mul_distrib]
            exact congrArg (C * ·) (Finset.prod_congr rfl fun i _ ↦ by
              simp [r₀, abs_of_pos (hr i)])
    rw [map_smul_eq_mul, hprod_eq]; exact le_of_eq (by ring)
  have hsum_eq : Set.EqOn
      (fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • zTransform D f z)
      (fun z ↦ ∑' l : D, g l z) S := fun z hz ↦ by
    have hhs := ((hasZTransformOn_at hf (hrΩ (hS_eq ▸ hz))).summable.hasSum.const_smul
      (∏ i : Fin n, z i ^ (k i - 1))).tsum_eq
    dsimp only; rw [zTransform_apply, ← hhs]
    refine tsum_congr fun l ↦ ?_
    rw [smul_smul, mvZPow_def, ← Finset.prod_mul_distrib]
    exact congrArg (· • f l.1) (Finset.prod_congr rfl fun i _ ↦ by
      rw [← zpow_add₀ (hS_ne z hz i), Pi.neg_apply]; simp_rw [sub_eq_add_neg])
  have hF_cont : ContinuousOn (fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • zTransform D f z) S :=
    (continuousOn_tsum_of_seminorm_bound hg_cont hg_bound).congr hsum_eq
  rw [iteratedCircleIntegral_def, iteratedCircleIntegralAt_congr 0 r hF_cont hsum_eq,
    iteratedCircleIntegralAt_tsum_of_norm_bound 0 r hg_cont hg_bound]
  have heval : ∀ l : D, iteratedCircleIntegralAt 0 r (g l) =
      if l = ⟨k, hk⟩ then (2 * (Real.pi : ℂ) * Complex.I) ^ n • f k else 0 := fun l ↦ by
    have hscal_cont : ContinuousOn (fun z ↦ ∏ i : Fin n, z i ^ (k i - 1 - l.1 i)) S :=
      continuousOn_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).continuousOn.zpow₀ (k i - 1 - l.1 i) fun z hz ↦
          Or.inl (hS_ne z hz i)
    rw [iteratedCircleIntegralAt_smul_const 0 r hscal_cont (f l.1),
      iteratedCircleIntegralAt_prod_scalar 0 r (f := fun i w ↦ w ^ (k i - 1 - l.1 i)) fun i ↦
        continuousOn_id.zpow₀ (k i - 1 - l.1 i) fun w hw ↦ by
          rw [Metric.mem_sphere, Pi.zero_apply, dist_zero_right, abs_of_pos (hr i)] at hw
          exact Or.inl (norm_pos_iff.1 (hw.symm ▸ hr i))]
    simp_rw [Pi.zero_apply, fun i ↦ circleIntegral_zero_zpow (hr i)]
    by_cases hlk : l = ⟨k, hk⟩
    · rw [hlk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hsub_neg1 : ∀ i : Fin n, k i - 1 - (⟨k, hk⟩ : D).1 i = -1 := fun _ ↦ by dsimp; ring
      simp only [hsub_neg1, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · have hne : l.1 ≠ k := fun h ↦ hlk (Subtype.ext h)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      have hsub : k i - 1 - l.1 i ≠ -1 := fun h ↦ hi (by omega)
      simp only [hlk, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hsub),
        zero_smul]
  rw [tsum_congr heval, tsum_ite_eq (⟨k, hk⟩ : D) (fun _ ↦
      (2 * (Real.pi : ℂ) * Complex.I) ^ n • f k),
    smul_smul, inv_mul_cancel₀ (two_pi_I_pow_ne_zero n), one_smul]

/-- One-dimensional specialization of `inversion_zTransform` for `zTransform1D`. -/
theorem inversion_zTransform1D {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {D : Set ℤ} {Ω : Set ℂ}
    {f : ℤ → X} {r : ℝ} (hr : 0 < r) (hrΩ : Metric.sphere (0 : ℂ) r ⊆ Ω)
    (hf : HasZTransform1DOn D Ω f) :
    ∀ k ∈ D, f k = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      LocallyConvex.lcsContourIntegral (fun z ↦ z ^ (k - 1) • zTransform1D D f z)
        (circleMap 0 r) 0 (2 * Real.pi) := by
  intro k hk
  let D₁ : Set (Fin 1 → ℤ) := (fun l : Fin 1 → ℤ ↦ l 0) ⁻¹' D
  let Ω₁ : Set (Fin 1 → ℂ) := (fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Ω
  let f₁ : (Fin 1 → ℤ) → X := fun l ↦ f (l 0)
  let r₁ : Fin 1 → ℝ := fun _ ↦ r
  have hr₁Ω : torus r₁ ⊆ Ω₁ := fun z hz ↦ hrΩ (by
    simpa [Metric.mem_sphere, dist_zero_right] using mem_torus.1 hz 0)
  have hinv := inversion_zTransform (fun _ ↦ hr) hr₁Ω ((hasZTransform1DOn_iff_mv D Ω f).1 hf)
    (fun _ ↦ k) hk
  rw [pow_one] at hinv
  have hcongr : iteratedCircleIntegral r₁
      (fun z ↦ (∏ i : Fin 1, z i ^ ((fun _ : Fin 1 ↦ k) i - 1)) • zTransform D₁ f₁ z) =
      LocallyConvex.lcsContourIntegral (fun z ↦ z ^ (k - 1) • zTransform1D D f z)
        (circleMap 0 r) 0 (2 * Real.pi) := by
    rw [iteratedCircleIntegral_succ]
    refine congrArg (fun g ↦ LocallyConvex.lcsContourIntegral g (circleMap 0 r) 0 (2 * Real.pi)) ?_
    ext ζ₀
    rw [iteratedCircleIntegral_zero, Fin.prod_univ_one, Fin.cons_zero,
      show (Fin.cons ζ₀ Fin.elim0 : Fin 1 → ℂ) = fun _ ↦ ζ₀ from
        funext fun i ↦ by fin_cases i; rfl,
      zTransform1D_eq_zTransform]
  exact hcongr ▸ hinv

end InversionTheorems

section UniquenessTheorems

/-- Uniqueness theorem for the multidimensional vector-valued $Z$-transform on nonempty open
regions: if `zTransform D f` vanishes identically on `Ω`, then `f` vanishes on `D`. -/
theorem zTransform_eq_zero_of_isOpen {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f : (Fin n → ℤ) → X}
    (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hf : HasZTransformOn D Ω f)
    (hzero : ∀ z ∈ Ω, zTransform D f z = 0) :
    ∀ k ∈ D, f k = 0 := by
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := exists_forall_ne_zero_of_isOpen hΩ hΩ_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  have hpolyε : polydisc z₀ ε ⊆ Ω := by rwa [polydisc_eq_ball_of_pos z₀ hε]
  obtain ⟨δ, hδ_pos, hδ_lt_ε, hδ_lt_norm⟩ := exists_pos_lt_norm_and_lt z₀ hz₀_ne hε
  let S : Fin n → Set ℂ := fun i ↦ {w : ℂ | ‖z₀ i‖ - δ / 2 < ‖w‖ ∧ ‖w‖ < ‖z₀ i‖ + δ / 2}
  let A : Set (Fin n → ℂ) := Set.pi Set.univ S
  have hS_open : ∀ i : Fin n, IsOpen (S i) := fun i ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hS_conn : ∀ i : Fin n, IsPreconnected (S i) := fun i ↦
    (isPathConnected_annulus (sub_nonneg.2 (by linarith [hδ_lt_norm i]))
      (by linarith [hδ_pos])).isConnected.isPreconnected
  have hA_open : IsOpen A := isOpen_set_pi Set.finite_univ fun i _ ↦ hS_open i
  have hz₀_S : ∀ i : Fin n, z₀ i ∈ S i := fun i ↦ ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
  have hA_ne : ∀ z ∈ A, ∀ i : Fin n, z i ≠ 0 := fun z hz i ↦ by
    have hzi : ‖z₀ i‖ - δ / 2 < ‖z i‖ := (hz i (Set.mem_univ i)).1
    exact norm_pos_iff.1 (by linarith [hδ_lt_norm i])
  have hA_conv : HasZTransformOn D A f := by
    rw [hasZTransformOn_def]
    refine ⟨((hasZTransformOn_def D Ω f).1 hf).1, ⟨z₀, fun i _ ↦ hz₀_S i⟩, fun z hz ↦ ?_⟩
    let w : Fin n → ℂ := fun i ↦ ((‖z i‖ / ‖z₀ i‖ : ℝ) : ℂ) * z₀ i
    have hw_mem : w ∈ polydisc z₀ δ := mem_polydisc.2 fun i ↦ by
      have hz₀i : 0 < ‖z₀ i‖ := norm_pos_iff.2 (hz₀_ne i)
      have hsub : w i - z₀ i = (((‖z i‖ - ‖z₀ i‖) / ‖z₀ i‖ : ℝ) : ℂ) * z₀ i := by
        dsimp [w]; push_cast; field_simp [hz₀i.ne']
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz₀i,
        div_mul_cancel₀ _ hz₀i.ne', abs_lt]
      exact (hz i (Set.mem_univ i)) |> fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩
    have hwΩ : w ∈ Ω := hpolyε (mem_polydisc.2 fun i ↦ ((mem_polydisc.1 hw_mem) i).trans hδ_lt_ε)
    have hwnorm : ∀ i : Fin n, ‖w i‖ = ‖z i‖ := fun i ↦ by
      have hz₀i : 0 < ‖z₀ i‖ := norm_pos_iff.2 (hz₀_ne i)
      have hzi : 0 < ‖z i‖ := norm_pos_iff.2 (hA_ne z hz i)
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hzi hz₀i), div_mul_cancel₀ _ hz₀i.ne']
    have hmv_eq : ∀ k : Fin n → ℤ, mvNormZPow z (-k) = mvNormZPow w (-k) := fun k ↦ by
      simp only [mvNormZPow_def, hwnorm]
    refine (hasZTransformAt_def D f z).2 ⟨fun k _ ↦ zPowDefined_of_ne_zero (hA_ne z hz) (-k),
      fun p hp ↦ ?_⟩
    simpa only [hmv_eq] using hasZTransformAt_seminorm (hasZTransformOn_at hf hwΩ) p hp
  have hwh := isWeaklyHolomorphicOnMV_zTransform_of_ne_zero hA_open hA_ne hA_conv
  have hpoly_sub : polydisc z₀ (δ / 2) ⊆ Ω := fun z hz ↦
    hpolyε (mem_polydisc.2 fun i ↦ ((mem_polydisc.1 hz) i).trans
      ((half_lt_self hδ_pos).trans hδ_lt_ε))
  have hA_zero : ∀ z ∈ A, zTransform D f z = 0 := fun z hz ↦ by
    rw [LocallyConvex.eq_iff_forall_strongDual]; intro ℓ; rw [map_zero]
    exact eqOn_zero_of_pi_isOpen_isPreconnected hS_open hS_conn
      (((isWeaklyHolomorphicOnMV_def _ _).1 hwh).2 ℓ) (half_pos hδ_pos) hz₀_S
      (fun y hy ↦ by rw [hzero y (hpoly_sub hy), map_zero]) hz
  let r : Fin n → ℝ := fun i ↦ ‖z₀ i‖
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i ↦ norm_pos_iff.2 (hz₀_ne i)
  have htorus_sub : torus r ⊆ A := fun z hz i _ ↦ by
    have hzi : ‖z i‖ = ‖z₀ i‖ := mem_torus.1 hz i
    exact ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
  intro k hk
  rw [inversion_zTransform hr_pos htorus_sub hA_conv k hk]
  have hcongr_zero : Set.EqOn
      (fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • zTransform D f z) (fun _ ↦ (0 : X))
      (Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|) := fun z hz ↦ by
    rw [pi_sphere_zero_abs_eq_torus hr_pos] at hz; dsimp only
    rw [hA_zero z (htorus_sub hz), smul_zero]
  have hcont_prod : ContinuousOn
      (fun z ↦ (∏ i : Fin n, z i ^ (k i - 1)) • zTransform D f z)
      (Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) |r i|) := by
    rw [pi_sphere_zero_abs_eq_torus hr_pos]
    refine (continuousOn_finsetProd Finset.univ fun i _ ↦
      (continuous_apply i).continuousOn.zpow₀ (k i - 1) fun z hz ↦
        Or.inl (hA_ne z (htorus_sub hz) i)).fun_smul
      ((continuousOn_of_isWeaklyHolomorphicOnMV hwh).mono htorus_sub)
  rw [iteratedCircleIntegral_def,
    iteratedCircleIntegralAt_congr 0 r hcont_prod hcongr_zero, ← iteratedCircleIntegral_def,
    iteratedCircleIntegral_zero_const, smul_zero]

/-- Injectivity of the multidimensional vector-valued $Z$-transform on a nonempty open region. -/
theorem zTransform_injOn_of_isOpen {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X] {n : ℕ}
    {D : Set (Fin n → ℤ)} {Ω : Set (Fin n → ℂ)} {f g : (Fin n → ℤ) → X}
    (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hf : HasZTransformOn D Ω f)
    (hg : HasZTransformOn D Ω g) (heq : ∀ z ∈ Ω, zTransform D f z = zTransform D g z) :
    Set.EqOn f g D := by
  have hsub : HasZTransformOn D Ω (fun k ↦ f k - g k) := by
    rw [hasZTransformOn_def]
    refine ⟨((hasZTransformOn_def D Ω f).1 hf).1, hΩ_ne, fun z hz ↦
      (hasZTransformAt_def D (fun k ↦ f k - g k) z).2
        ⟨((hasZTransformAt_def D f z).1 (hasZTransformOn_at hf hz)).1, fun p hp ↦ ?_⟩⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (apply_nonneg p _)
        (mvNormZPow_nonneg z _)) (fun k ↦ ?_)
      ((hasZTransformAt_seminorm (hasZTransformOn_at hf hz) p hp).add
        (hasZTransformAt_seminorm (hasZTransformOn_at hg hz) p hp))
    calc p (f k.1 - g k.1) * mvNormZPow z (-k.1)
        ≤ (p (f k.1) + p (g k.1)) * mvNormZPow z (-k.1) :=
          mul_le_mul_of_nonneg_right (map_sub_le_add p (f k.1) (g k.1)) (mvNormZPow_nonneg z _)
      _ = p (f k.1) * mvNormZPow z (-k.1) + p (g k.1) * mvNormZPow z (-k.1) := by ring
  have hzero : ∀ z ∈ Ω, zTransform D (fun k ↦ f k - g k) z = 0 := fun z hz ↦ by
    rw [zTransform_apply, show (fun k : D ↦ mvZPow z (-k.1) • (f k.1 - g k.1)) =
        fun k : D ↦ mvZPow z (-k.1) • f k.1 - mvZPow z (-k.1) • g k.1 from
        funext fun k ↦ smul_sub _ _ _,
      (hasZTransformOn_at hf hz).summable.tsum_sub (hasZTransformOn_at hg hz).summable,
      ← zTransform_apply, ← zTransform_apply, heq z hz, sub_self]
  intro k hk
  exact sub_eq_zero.1 (zTransform_eq_zero_of_isOpen hΩ hΩ_ne hsub hzero k hk)

/-- Uniqueness theorem for the one-dimensional vector-valued $Z$-transform on nonempty open
regions in `ℂ`. -/
theorem zTransform1D_eq_zero_of_isOpen {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {D : Set ℤ} {Ω : Set ℂ} {f : ℤ → X}
    (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hf : HasZTransform1DOn D Ω f)
    (hzero : ∀ z ∈ Ω, zTransform1D D f z = 0) :
    ∀ k ∈ D, f k = 0 := by
  let D₁ : Set (Fin 1 → ℤ) := (fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' D
  let Ω₁ : Set (Fin 1 → ℂ) := (fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Ω
  let f₁ : (Fin 1 → ℤ) → X := fun k ↦ f (k 0)
  have hΩ₁ : IsOpen Ω₁ := hΩ.preimage (continuous_apply 0)
  have hΩ₁_ne : Ω₁.Nonempty := let ⟨z₀, hz₀⟩ := hΩ_ne; ⟨fun _ ↦ z₀, hz₀⟩
  have hzero₁ : ∀ z ∈ Ω₁, zTransform D₁ f₁ z = 0 := fun z hz ↦ by
    have hz_eq : z = fun _ ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hz_eq, ← zTransform1D_eq_zTransform]; exact hzero (z 0) hz
  intro k hk
  exact zTransform_eq_zero_of_isOpen hΩ₁ hΩ₁_ne ((hasZTransform1DOn_iff_mv D Ω f).1 hf)
    hzero₁ (fun _ ↦ k) hk

/-- Injectivity of the one-dimensional vector-valued $Z$-transform on a nonempty open region. -/
theorem zTransform1D_injOn_of_isOpen {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [T2Space X] [SeqCompleteSpace X]
    {D : Set ℤ} {Ω : Set ℂ} {f g : ℤ → X}
    (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hf : HasZTransform1DOn D Ω f)
    (hg : HasZTransform1DOn D Ω g) (heq : ∀ z ∈ Ω, zTransform1D D f z = zTransform1D D g z) :
    Set.EqOn f g D := by
  let D₁ : Set (Fin 1 → ℤ) := (fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' D
  let Ω₁ : Set (Fin 1 → ℂ) := (fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Ω
  have hΩ₁ : IsOpen Ω₁ := hΩ.preimage (continuous_apply 0)
  have hΩ₁_ne : Ω₁.Nonempty := let ⟨z₀, hz₀⟩ := hΩ_ne; ⟨fun _ ↦ z₀, hz₀⟩
  have heq₁ : ∀ z ∈ Ω₁, zTransform D₁ (fun k ↦ f (k 0)) z =
      zTransform D₁ (fun k ↦ g (k 0)) z := fun z hz ↦ by
    have hz_eq : z = fun _ ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hz_eq, ← zTransform1D_eq_zTransform, ← zTransform1D_eq_zTransform]; exact heq (z 0) hz
  intro k hk
  have hk₁ : (fun _ : Fin 1 ↦ k) ∈ D₁ := hk
  exact zTransform_injOn_of_isOpen hΩ₁ hΩ₁_ne ((hasZTransform1DOn_iff_mv D Ω f).1 hf)
    ((hasZTransform1DOn_iff_mv D Ω g).1 hg) heq₁ hk₁

end UniquenessTheorems

section BinomialExample

/-- Literal sequence from the paper's 2D binomial example (`u(0) = 0`, `u(l) = 1` for `l ≥ 1`). -/
def binomialLitSeq (a b : ℂ) (k : Fin 2 → ℤ) : ℂ :=
  a ^ (k 0).toNat * b ^ (k 1).toNat *
    (((k 0).toNat + (k 1).toNat).choose (k 0).toNat : ℂ) *
    (if 0 < k 0 then 1 else 0) * (if 0 < k 1 then 1 else 0)

theorem binomialLitSeq_apply (a b : ℂ) (k : Fin 2 → ℤ) :
    binomialLitSeq a b k =
      a ^ (k 0).toNat * b ^ (k 1).toNat *
        (((k 0).toNat + (k 1).toNat).choose (k 0).toNat : ℂ) *
        (if 0 < k 0 then 1 else 0) * (if 0 < k 1 then 1 else 0) := by
  rfl

/-- Repaired sequence for the 2D binomial example (`u ≡ 1` on `ℕ₀`). -/
def binomialSeq (a b : ℂ) (k : Fin 2 → ℤ) : ℂ :=
  a ^ (k 0).toNat * b ^ (k 1).toNat *
    (((k 0).toNat + (k 1).toNat).choose (k 0).toNat : ℂ)

theorem binomialSeq_apply (a b : ℂ) (k : Fin 2 → ℤ) :
    binomialSeq a b k =
      a ^ (k 0).toNat * b ^ (k 1).toNat *
        (((k 0).toNat + (k 1).toNat).choose (k 0).toNat : ℂ) := by
  rfl

private def natOrthant2Equiv : natOrthant 2 ≃ ℕ × ℕ where
  toFun k := ((k.1 0).toNat, (k.1 1).toNat)
  invFun p := ⟨fun i ↦ if i = 0 then (p.1 : ℤ) else (p.2 : ℤ),
    mem_natOrthant.2 fun i ↦ by fin_cases i <;> simp⟩
  left_inv k := Subtype.ext (funext fun i ↦ by
    fin_cases i
    · exact Int.toNat_of_nonneg (mem_natOrthant.1 k.2 0)
    · exact Int.toNat_of_nonneg (mem_natOrthant.1 k.2 1))
  right_inv p := by simp

private def antidiagonalSigmaEquiv : (Σ N : ℕ, Fin (N + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv p := by
    rcases p with ⟨N, ⟨j, hj⟩⟩
    have hj_le : j ≤ N := Nat.lt_succ_iff.1 hj
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).2 rfl)
  right_inv q := by simp

private lemma binomial_prod_summable_and_tsum {u v : ℂ} (huv : ‖u‖ + ‖v‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦
        ‖((p.1 + p.2).choose p.1 : ℂ) * u ^ p.1 * v ^ p.2‖) ∧
      ∑' p : ℕ × ℕ, ((p.1 + p.2).choose p.1 : ℂ) * u ^ p.1 * v ^ p.2 =
        (1 - u - v)⁻¹ := by
  let g : ℕ × ℕ → ℂ := fun p ↦ ((p.1 + p.2).choose p.1 : ℂ) * u ^ p.1 * v ^ p.2
  have hdiag_norm : ∀ N : ℕ,
      ∑ j : Fin (N + 1), ‖g (antidiagonalSigmaEquiv ⟨N, j⟩)‖ = (‖u‖ + ‖v‖) ^ N := fun N ↦ by
    have hsum : ∑ j : Fin (N + 1), ‖g (antidiagonalSigmaEquiv ⟨N, j⟩)‖ =
        ∑ j ∈ Finset.range (N + 1), ‖u‖ ^ j * ‖v‖ ^ (N - j) * (N.choose j : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g, antidiagonalSigmaEquiv]
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), norm_mul, norm_mul,
        Complex.norm_natCast, norm_pow, norm_pow]; ring
    rw [hsum, ← add_pow]
  have hsumm_sigma : Summable fun s : Σ N : ℕ, Fin (N + 1) ↦ ‖g (antidiagonalSigmaEquiv s)‖ := by
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).2
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [tsum_fintype, hdiag_norm] using
      summable_geometric_of_lt_one (add_nonneg (norm_nonneg u) (norm_nonneg v)) huv
  have hnorm_summ : Summable fun p : ℕ × ℕ ↦ ‖g p‖ :=
    antidiagonalSigmaEquiv.summable_iff.1 hsumm_sigma
  refine ⟨hnorm_summ, ?_⟩
  have hsig := (antidiagonalSigmaEquiv.summable_iff.2 (Summable.of_norm hnorm_summ)).tsum_sigma'
    (fun _ ↦ Summable.of_finite)
  dsimp only [Function.comp_def] at hsig
  rw [← antidiagonalSigmaEquiv.tsum_eq g, hsig]
  have hdiag_sum : ∀ N : ℕ,
      ∑ j : Fin (N + 1), g (antidiagonalSigmaEquiv ⟨N, j⟩) = (u + v) ^ N := fun N ↦ by
    have hsum : ∑ j : Fin (N + 1), g (antidiagonalSigmaEquiv ⟨N, j⟩) =
        ∑ j ∈ Finset.range (N + 1), u ^ j * v ^ (N - j) * (N.choose j : ℂ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [g, antidiagonalSigmaEquiv]; rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2)]; ring
    rw [hsum, ← add_pow]
  simp_rw [tsum_fintype, hdiag_sum]
  simpa [sub_sub] using tsum_geometric_of_norm_lt_one ((norm_add_le u v).trans_lt huv)

private lemma binomial_denom_ne_zero {a b z0 z1 : ℂ} (hz0 : z0 ≠ 0) (hz1 : z1 ≠ 0)
    (hbd : ‖a / z0‖ + ‖b / z1‖ < 1) :
    1 - a / z0 - b / z1 ≠ 0 ∧ z0 * z1 - a * z1 - b * z0 ≠ 0 := by
  have h1 : 1 - a / z0 - b / z1 ≠ 0 := fun h ↦ by
    have hnorm_lt : ‖a / z0 + b / z1‖ < 1 := (norm_add_le _ _).trans_lt hbd
    have hsub1 : a / z0 + b / z1 = 1 := by linear_combination -h
    rw [hsub1, norm_one] at hnorm_lt; exact lt_irrefl 1 hnorm_lt
  have h2 : z0 * z1 - a * z1 - b * z0 ≠ 0 := by
    have heq_fac : z0 * z1 - a * z1 - b * z0 = z0 * z1 * (1 - a / z0 - b / z1) := by
      field_simp [hz0, hz1]
    rw [heq_fac]; exact mul_ne_zero (mul_ne_zero hz0 hz1) h1
  exact ⟨h1, h2⟩

/-- Repaired 2D binomial example (`u ≡ 1` on `ℕ₀`): `HasZTransformOn`, closed-form rational
$Z$-transform `(z 0 * z 1) / (z 0 * z 1 - a * z 1 - b * z 0)` on `{z | 1 - ε < ‖z 0‖ ∧
1 - ε < ‖z 1‖}`, and iterated circle inversion formula on the unit torus. -/
theorem binomial_example_repaired {a b : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hab : ‖a‖ + ‖b‖ < 1 - ε) :
    let Ω : Set (Fin 2 → ℂ) := {z | 1 - ε < ‖z 0‖ ∧ 1 - ε < ‖z 1‖}
    HasZTransformOn (natOrthant 2) Ω (binomialSeq a b) ∧
      (∀ z ∈ Ω, zTransform (natOrthant 2) (binomialSeq a b) z =
        (z 0 * z 1) / (z 0 * z 1 - a * z 1 - b * z 0)) ∧
      ∀ k ∈ natOrthant 2,
        ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ •
          iteratedCircleIntegral (fun _ : Fin 2 ↦ (1 : ℝ))
            (fun z ↦ (∏ i : Fin 2, z i ^ (k i - 1)) •
              ((z 0 * z 1) / (z 0 * z 1 - a * z 1 - b * z 0))) =
          binomialSeq a b k := by
  intro Ω
  have h1ε_pos : 0 < 1 - ε := lt_of_le_of_lt (add_nonneg (norm_nonneg a) (norm_nonneg b)) hab
  have hz_ne : ∀ z ∈ Ω, z 0 ≠ 0 ∧ z 1 ≠ 0 := fun z hz ↦
    ⟨norm_pos_iff.1 (h1ε_pos.trans hz.1), norm_pos_iff.1 (h1ε_pos.trans hz.2)⟩
  have hz_bound : ∀ z ∈ Ω, ‖a / z 0‖ + ‖b / z 1‖ < 1 := fun z hz ↦ by
    rw [norm_div, norm_div]
    have h1 : ‖a‖ / ‖z 0‖ ≤ ‖a‖ / (1 - ε) :=
      div_le_div_of_nonneg_left (norm_nonneg a) h1ε_pos hz.1.le
    have h2 : ‖b‖ / ‖z 1‖ ≤ ‖b‖ / (1 - ε) :=
      div_le_div_of_nonneg_left (norm_nonneg b) h1ε_pos hz.2.le
    calc ‖a‖ / ‖z 0‖ + ‖b‖ / ‖z 1‖ ≤ ‖a‖ / (1 - ε) + ‖b‖ / (1 - ε) := add_le_add h1 h2
      _ = (‖a‖ + ‖b‖) / (1 - ε) := by ring
      _ < 1 := (div_lt_one h1ε_pos).2 hab
  have hterm_eq : ∀ (z : Fin 2 → ℂ), z 0 ≠ 0 → z 1 ≠ 0 → ∀ k : natOrthant 2,
      mvZPow z (-k.1) * binomialSeq a b k.1 =
        (((natOrthant2Equiv k).1 + (natOrthant2Equiv k).2).choose
          (natOrthant2Equiv k).1 : ℂ) *
          (a / z 0) ^ (natOrthant2Equiv k).1 * (b / z 1) ^ (natOrthant2Equiv k).2 :=
    fun z hz0 hz1 k ↦ by
      have hzpow0 : z 0 ^ (-(k.1 0)) = (z 0 ^ (k.1 0).toNat)⁻¹ := by
        conv_lhs => rw [← Int.toNat_of_nonneg (mem_natOrthant.1 k.2 0)]
        rw [zpow_neg, zpow_natCast]
      have hzpow1 : z 1 ^ (-(k.1 1)) = (z 1 ^ (k.1 1).toNat)⁻¹ := by
        conv_lhs => rw [← Int.toNat_of_nonneg (mem_natOrthant.1 k.2 1)]
        rw [zpow_neg, zpow_natCast]
      rw [mvZPow_def, Fin.prod_univ_two, Pi.neg_apply, Pi.neg_apply, hzpow0, hzpow1,
        binomialSeq_apply]
      dsimp [natOrthant2Equiv]; rw [div_pow, div_pow]; ring
  have hhas : HasZTransformOn (natOrthant 2) Ω (binomialSeq a b) := by
    refine (hasZTransformOn_complex_iff _ _ _).2 ((hasScalarZTransformOn_def _ _ _).2
      ⟨⟨0, mem_natOrthant.2 fun _ ↦ le_rfl⟩, ⟨fun _ ↦ 1, by simp [Ω, hε]⟩, fun z hz k _ ↦
        zPowDefined_of_ne_zero (fun i ↦ by fin_cases i; exacts [(hz_ne z hz).1, (hz_ne z hz).2])
          (-k), fun z hz ↦ ?_⟩)
    have hs := (binomial_prod_summable_and_tsum (hz_bound z hz)).1
    rw [← natOrthant2Equiv.summable_iff] at hs
    refine hs.congr fun k ↦ ?_
    have hnorm := congrArg norm (hterm_eq z (hz_ne z hz).1 (hz_ne z hz).2 k)
    rw [norm_mul, norm_mvZPow, mul_comm] at hnorm; exact hnorm.symm
  have hval : ∀ z ∈ Ω, zTransform (natOrthant 2) (binomialSeq a b) z =
      (z 0 * z 1) / (z 0 * z 1 - a * z 1 - b * z 0) := fun z hz ↦ by
    have hz0 := (hz_ne z hz).1
    have hz1 := (hz_ne z hz).2
    have heq_sum : (fun k : natOrthant 2 ↦ mvZPow z (-k.1) • binomialSeq a b k.1) =
        fun k ↦ (((natOrthant2Equiv k).1 + (natOrthant2Equiv k).2).choose
          (natOrthant2Equiv k).1 : ℂ) *
          (a / z 0) ^ (natOrthant2Equiv k).1 * (b / z 1) ^ (natOrthant2Equiv k).2 :=
      funext fun k ↦ by simpa [smul_eq_mul] using hterm_eq z hz0 hz1 k
    rw [zTransform_apply, heq_sum, natOrthant2Equiv.tsum_eq (fun p : ℕ × ℕ ↦
        ((p.1 + p.2).choose p.1 : ℂ) * (a / z 0) ^ p.1 * (b / z 1) ^ p.2),
      (binomial_prod_summable_and_tsum (hz_bound z hz)).2]
    obtain ⟨h1, h2⟩ := binomial_denom_ne_zero hz0 hz1 (hz_bound z hz)
    field_simp [hz0, hz1, h1, h2]
  refine ⟨hhas, hval, fun k hk ↦ ?_⟩
  let r : Fin 2 → ℝ := fun _ ↦ 1
  have hr : ∀ i : Fin 2, 0 < r i := fun _ ↦ zero_lt_one
  have hrΩ : torus r ⊆ Ω := fun z hz ↦
    ⟨by simpa [r, mem_torus.1 hz 0] using hε, by simpa [r, mem_torus.1 hz 1] using hε⟩
  have hinv := inversion_zTransform hr hrΩ hhas k hk
  have hS_eq : (Set.pi Set.univ fun i : Fin 2 ↦ Metric.sphere (0 : ℂ) |r i|) = torus r :=
    pi_sphere_zero_abs_eq_torus hr
  have hF_cont : ContinuousOn (fun z ↦ (∏ i : Fin 2, z i ^ (k i - 1)) • zTransform (natOrthant 2)
      (binomialSeq a b) z) (Set.pi Set.univ fun i : Fin 2 ↦ Metric.sphere (0 : ℂ) |r i|) := by
    rw [hS_eq]
    refine (continuousOn_finsetProd Finset.univ fun i _ ↦
      (continuous_apply i).continuousOn.zpow₀ (k i - 1) fun z hz ↦
        Or.inl (norm_pos_iff.1 (by rw [mem_torus.1 hz i]; exact one_pos))).fun_smul ?_
    refine ContinuousOn.congr (f := fun z ↦ (z 0 * z 1) / (z 0 * z 1 - a * z 1 - b * z 0)) ?_
      fun z hz ↦ hval z (hrΩ hz)
    exact ((continuous_apply 0).continuousOn.mul (continuous_apply 1).continuousOn).div
      ((((continuous_apply 0).continuousOn.mul (continuous_apply 1).continuousOn).sub
        (continuousOn_const.mul (continuous_apply 1).continuousOn)).sub
        (continuousOn_const.mul (continuous_apply 0).continuousOn))
      fun z hz ↦ (binomial_denom_ne_zero (hz_ne z (hrΩ hz)).1 (hz_ne z (hrΩ hz)).2
        (hz_bound z (hrΩ hz))).2
  have heq_int : Set.EqOn
      (fun z ↦ (∏ i : Fin 2, z i ^ (k i - 1)) • zTransform (natOrthant 2) (binomialSeq a b) z)
      (fun z ↦ (∏ i : Fin 2, z i ^ (k i - 1)) • ((z 0 * z 1) / (z 0 * z 1 - a * z 1 - b * z 0)))
      (Set.pi Set.univ fun i : Fin 2 ↦ Metric.sphere (0 : ℂ) |r i|) := fun z hz ↦ by
    rw [hS_eq] at hz; dsimp only; rw [hval z (hrΩ hz)]
  rw [hinv]; simp_rw [iteratedCircleIntegral_def]
  exact congrArg (((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ • ·)
    (iteratedCircleIntegralAt_congr 0 r hF_cont heq_int).symm

/-- Counterexample refuting the paper's literal 2D binomial inversion claim (with `u(0) = 0`)
for all `a, b : ℂ` with `‖a‖ + ‖b‖ < 1`: `binomialLitSeq a b` converges at `z = (1, 1)` yet its
$Z$-transform does not match `1 / (1 - a - b)`, and the `(0, 0)` inversion integral equals `1`
rather than `binomialLitSeq a b 0 = 0`. -/
theorem binomial_example_counterexample {a b : ℂ} (hab : ‖a‖ + ‖b‖ < 1) :
    HasZTransformAt (natOrthant 2) (binomialLitSeq a b) (fun _ : Fin 2 ↦ (1 : ℂ)) ∧
      zTransform (natOrthant 2) (binomialLitSeq a b) (fun _ : Fin 2 ↦ (1 : ℂ)) ≠
        ((1 : ℂ) * 1) / (1 * 1 - a * 1 - b * 1) ∧
      ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ •
        iteratedCircleIntegral (fun _ : Fin 2 ↦ (1 : ℝ))
          (fun z ↦ (∏ i : Fin 2, z i ^ ((0 : Fin 2 → ℤ) i - 1)) •
            ((z 0 * z 1) / (z 0 * z 1 - a * z 1 - b * z 0))) = 1 ∧
      binomialLitSeq a b 0 = 0 := by
  let ε : ℝ := (1 - (‖a‖ + ‖b‖)) / 2
  have hε : 0 < ε := half_pos (sub_pos.2 hab)
  obtain ⟨hhas_rep, hval_rep, hinv_rep⟩ :=
    binomial_example_repaired hε (by dsimp [ε]; linarith : ‖a‖ + ‖b‖ < 1 - ε)
  let z₁ : Fin 2 → ℂ := fun _ ↦ 1
  have hz₁_mem : z₁ ∈ {z : Fin 2 → ℂ | 1 - ε < ‖z 0‖ ∧ 1 - ε < ‖z 1‖} := by simp [z₁, hε]
  have hhas_step_z₁ : HasZTransformAt (natOrthant 2) (binomialSeq a b) z₁ :=
    hasZTransformOn_at hhas_rep hz₁_mem
  have hmul_ite : ∀ (c : ℂ) (P : Prop) [Decidable P], ‖c * (if P then 1 else 0)‖ ≤ ‖c‖ := by
    intro c P _; split_ifs <;> simp
  have hlit_norm_le : ∀ k : Fin 2 → ℤ, ‖binomialLitSeq a b k‖ ≤ ‖binomialSeq a b k‖ := fun k ↦ by
    rw [binomialLitSeq_apply, binomialSeq_apply]
    exact (hmul_ite _ (0 < k 1)).trans (hmul_ite _ (0 < k 0))
  have hhas_lit_z₁ : HasZTransformAt (natOrthant 2) (binomialLitSeq a b) z₁ := by
    rw [hasZTransformAt_def]
    refine ⟨fun k _ ↦ zPowDefined_of_ne_zero (fun _ ↦ one_ne_zero) (-k), fun p hp ↦ ?_⟩
    have hp_eq : ∀ w : ℂ, p w = ‖w‖ * p 1 := fun w ↦ by
      conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul_eq_mul]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (apply_nonneg p _) (mvNormZPow_nonneg z₁ _))
      (fun k ↦ ?_) (hasZTransformAt_seminorm hhas_step_z₁ p hp)
    rw [hp_eq (binomialLitSeq a b k.1), hp_eq (binomialSeq a b k.1)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hlit_norm_le k.1) (apply_nonneg p 1)) (mvNormZPow_nonneg z₁ _)
  have ha_lt : ‖a‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg b)) hab
  have hb_lt : ‖b‖ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg a)) hab
  have hdiff_eq : zTransform (natOrthant 2) (binomialSeq a b) z₁ -
      zTransform (natOrthant 2) (binomialLitSeq a b) z₁ = (1 - b)⁻¹ + (1 - a)⁻¹ - 1 := by
    rw [zTransform_apply, zTransform_apply,
      ← hhas_step_z₁.summable.tsum_sub hhas_lit_z₁.summable]
    have hsummand : (fun k : natOrthant 2 ↦
        mvZPow z₁ (-k.1) • binomialSeq a b k.1 - mvZPow z₁ (-k.1) • binomialLitSeq a b k.1) =
        fun k ↦
          (if (natOrthant2Equiv k).1 = 0 then b ^ (natOrthant2Equiv k).2 else 0) +
          (if (natOrthant2Equiv k).2 = 0 then a ^ (natOrthant2Equiv k).1 else 0) -
          (if (natOrthant2Equiv k).1 = 0 ∧ (natOrthant2Equiv k).2 = 0 then (1 : ℂ) else 0) := by
      ext k
      have hz1_pow : mvZPow z₁ (-k.1) = 1 := by simp [z₁, mvZPow_def]
      rw [hz1_pow, one_smul, one_smul, binomialSeq_apply, binomialLitSeq_apply]
      dsimp [natOrthant2Equiv]
      rcases eq_or_lt_of_le (mem_natOrthant.1 k.2 0) with hk0_eq | hk0_pos <;>
        rcases eq_or_lt_of_le (mem_natOrthant.1 k.2 1) with hk1_eq | hk1_pos
      · simp [← hk0_eq, ← hk1_eq]
      · have h1' : (k.1 1).toNat ≠ 0 := by omega
        simp [← hk0_eq, hk1_pos, h1']
      · have h0' : (k.1 0).toNat ≠ 0 := by omega
        simp [hk0_pos, ← hk1_eq, h0']
      · simp [hk0_pos, hk1_pos, not_le.2 hk0_pos, not_le.2 hk1_pos]
    rw [hsummand, natOrthant2Equiv.tsum_eq (fun p : ℕ × ℕ ↦
      (if p.1 = 0 then b ^ p.2 else 0) + (if p.2 = 0 then a ^ p.1 else 0) -
        (if p.1 = 0 ∧ p.2 = 0 then (1 : ℂ) else 0))]
    have hs1 : HasSum (fun p : ℕ × ℕ ↦ if p.1 = 0 then b ^ p.2 else 0) (1 - b)⁻¹ := by
      have hcomp : HasSum ((fun p : ℕ × ℕ ↦ if p.1 = 0 then b ^ p.2 else 0) ∘
          fun n : ℕ ↦ ((0 : ℕ), n)) (1 - b)⁻¹ :=
        (hasSum_geometric_of_norm_lt_one hb_lt).congr_fun fun n ↦ by simp
      refine (Function.Injective.hasSum_iff (fun _ _ h ↦ (Prod.ext_iff.1 h).2) fun p hp ↦ ?_).1
        hcomp
      have hp1 : p.1 ≠ 0 := fun h0 ↦ hp ⟨p.2, Prod.ext h0.symm rfl⟩
      simp [hp1]
    have hs2 : HasSum (fun p : ℕ × ℕ ↦ if p.2 = 0 then a ^ p.1 else 0) (1 - a)⁻¹ := by
      have hcomp : HasSum ((fun p : ℕ × ℕ ↦ if p.2 = 0 then a ^ p.1 else 0) ∘
          fun m : ℕ ↦ (m, (0 : ℕ))) (1 - a)⁻¹ :=
        (hasSum_geometric_of_norm_lt_one ha_lt).congr_fun fun m ↦ by simp
      refine (Function.Injective.hasSum_iff (fun _ _ h ↦ (Prod.ext_iff.1 h).1) fun p hp ↦ ?_).1
        hcomp
      have hp2 : p.2 ≠ 0 := fun h0 ↦ hp ⟨p.1, Prod.ext rfl h0.symm⟩
      simp [hp2]
    have hs3 : HasSum (fun p : ℕ × ℕ ↦ if p.1 = 0 ∧ p.2 = 0 then (1 : ℂ) else 0) 1 :=
      hasSum_single ((0, 0) : ℕ × ℕ) fun p hp ↦
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Prod.ext h1 h2) hp
    exact ((hs1.add hs2).sub hs3).tsum_eq
  have h1a : 1 - a ≠ 0 := fun h ↦ ha_lt.ne (by rw [← sub_eq_zero.1 h, norm_one])
  have h1b : 1 - b ≠ 0 := fun h ↦ hb_lt.ne (by rw [← sub_eq_zero.1 h, norm_one])
  have h1ab : 1 - a * b ≠ 0 := fun h ↦ by
    have hnorm : ‖a‖ * ‖b‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
    have hmul : a * b = 1 := by linear_combination -h
    rw [← norm_mul, hmul, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have hdiff_ne : (1 - b)⁻¹ + (1 - a)⁻¹ - 1 ≠ 0 := by
    have heq : (1 - b)⁻¹ + (1 - a)⁻¹ - 1 = (1 - a * b) / ((1 - a) * (1 - b)) := by
      field_simp [h1a, h1b]; ring
    rw [heq]; exact div_ne_zero h1ab (mul_ne_zero h1a h1b)
  have hneq_zt : zTransform (natOrthant 2) (binomialLitSeq a b) z₁ ≠
      ((1 : ℂ) * 1) / (1 * 1 - a * 1 - b * 1) := by
    intro hcontra; apply hdiff_ne
    rw [← hdiff_eq, hval_rep z₁ hz₁_mem]; simp only [z₁] at hcontra ⊢; rw [hcontra, sub_self]
  refine ⟨hhas_lit_z₁, hneq_zt, ?_, by simp [binomialLitSeq_apply]⟩
  simpa [binomialSeq_apply] using hinv_rep 0 (mem_natOrthant.2 fun _ ↦ le_rfl)

end BinomialExample

end Papers.arxiv_2602_13381
