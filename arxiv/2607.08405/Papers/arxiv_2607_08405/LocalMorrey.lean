module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A capacitary
   approach to Lyapunov-type inequalities for elliptic problems on weighted graphs",
   arXiv:2607.08405, https://arxiv.org/abs/2607.08405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08405.Framework

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2607_08405.LocalPoincare

/-!
# Local Morrey-Type Oscillation Estimate on Weighted Graphs

Local Morrey-type pointwise and supremum oscillation estimates on closed graph balls under bounded
geometry `(G1)`, two-sided polynomial volume growth `(G2)`, and relative isoperimetry `(G3)` in the
supercritical regime $p > D$ (`arXiv:2607.08405`), proved under standard Lean axioms via dyadic ball
chaining and the local $\ell^p$-Poincaré inequality.

## Main declarations

- `local_morrey`: pairwise local Morrey-type oscillation bound on $B(x_0, R)$ ($R \ge 1$, $p > D$).
- `local_morrey_sSup`: supremum formulation of `local_morrey` over $x, y \in B(x_0, R)$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.08405`):
- Section 5.2: `local_morrey` and
  `local_morrey_sSup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_08405

/-! ### Dyadic Chaining and Local Morrey-Type Estimates -/

section LocalMorrey

private lemma ballEdgeEnergy_nonneg_of_boundedGeometry {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {ω : V → V → ℝ} {μ : V → ℝ} {C₀ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (B : Finset V) (u : V → ℝ) :
    0 ≤ ballEdgeEnergy G ω p B u :=
  ballEdgeEnergy_nonneg G
    (fun _ _ _ _ hadj ↦ (inv_pos.mpr hG1.pos).le.trans (hG1.inv_le_weight hadj)) p u

private lemma ballEdgeEnergy_mono {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} {μ : V → ℝ} {C₀ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) {A B : Finset V} (hAB : A ⊆ B) (u : V → ℝ) :
    ballEdgeEnergy G ω p A u ≤ ballEdgeEnergy G ω p B u := by
  classical
  rw [ballEdgeEnergy_eq_sum, ballEdgeEnergy_eq_sum]
  have hterm_nn : ∀ x y, G.Adj x y → 0 ≤ ω x y * |u y - u x| ^ p := fun x y hadj ↦
    mul_nonneg ((inv_pos.mpr hG1.pos).le.trans (hG1.inv_le_weight hadj))
      (Real.rpow_nonneg (abs_nonneg _) p)
  have h1 : ∀ x ∈ A, ∑ y ∈ A.filter (G.Adj x), ω x y * |u y - u x| ^ p ≤
        ∑ y ∈ B.filter (G.Adj x), ω x y * |u y - u x| ^ p := fun x _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hAB)
      fun y hy _ ↦ hterm_nn x y (Finset.mem_filter.mp hy).2
  exact (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦
    Finset.sum_nonneg fun y hy ↦ hterm_nn x y (Finset.mem_filter.mp hy).2)

private lemma abs_weightedAvg_sub_weightedAvg_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {ω : V → V → ℝ} {μ : V → ℝ} {C₀ D C₁ C_P p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hp : 1 < p) (hC_P : 0 < C_P) {x₀ z : V} {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hsub : graphBall G z r₁ ⊆ graphBall G x₀ r₂) (u : V → ℝ)
    (hpoinc : ∑ x ∈ graphBall G x₀ r₂, μ x * |u x - weightedAvg μ (graphBall G x₀ r₂) u| ^ p ≤
      C_P * r₂ ^ p * ballEdgeEnergy G ω p (graphBall G x₀ r₂) u) :
    |weightedAvg μ (graphBall G z r₁) u - weightedAvg μ (graphBall G x₀ r₂) u| ≤
      C₁ ^ (1 / p) * C_P ^ (1 / p) * r₁ ^ (-D / p) * r₂ *
        (ballEdgeEnergy G ω p (graphBall G x₀ r₂) u) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one hG2.one_le
  have hr₁0 : 0 < r₁ := by linarith
  have hr₂0 : 0 < r₂ := by linarith
  let A := graphBall G z r₁
  let B := graphBall G x₀ r₂
  have hμA_lb : C₁⁻¹ * r₁ ^ D ≤ measureSet μ A := hG2.inv_mul_le_measureSet z hr₁
  have hμA_pos : 0 < measureSet μ A := lt_of_lt_of_le (by positivity) hμA_lb
  have hμ_nn : ∀ x ∈ B, 0 ≤ μ x := fun x _ ↦ (hG1.measure_pos x).le
  have hjensen := measureSet_mul_abs_weightedAvg_sub_rpow_le
    (fun x hx ↦ hμ_nn x (hsub hx)) hμA_pos hp u (weightedAvg μ B u)
  have hsum_mono : ∑ x ∈ A, μ x * |u x - weightedAvg μ B u| ^ p ≤
      ∑ x ∈ B, μ x * |u x - weightedAvg μ B u| ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦
      mul_nonneg (hμ_nn x hx) (Real.rpow_nonneg (abs_nonneg _) p)
  let E_B := ballEdgeEnergy G ω p B u
  have hE_B_nn : 0 ≤ E_B := ballEdgeEnergy_nonneg_of_boundedGeometry hG1 B u
  have hle_lb : (C₁⁻¹ * r₁ ^ D) * |weightedAvg μ A u - weightedAvg μ B u| ^ p ≤
      C_P * r₂ ^ p * E_B :=
    (mul_le_mul_of_nonneg_right hμA_lb (Real.rpow_nonneg (abs_nonneg _) p)).trans
      (hjensen.trans (hsum_mono.trans hpoinc))
  have hmul_inv : |weightedAvg μ A u - weightedAvg μ B u| ^ p ≤
      C₁ * C_P * r₁ ^ (-D) * r₂ ^ p * E_B := by
    have hcoeff_pos : 0 < C₁⁻¹ * r₁ ^ D := by positivity
    have hdiv := div_le_div_of_nonneg_right hle_lb hcoeff_pos.le
    rw [mul_div_cancel_left₀ _ hcoeff_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    rw [Real.rpow_neg hr₁0.le]
    field_simp [hC₁.ne', (Real.rpow_pos_of_pos hr₁0 D).ne']
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hmul_inv
    (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (by positivity) hE_B_nn,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hr₂0.le p),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hr₁0.le (-D)),
    Real.mul_rpow hC₁.le hC_P.le, ← Real.rpow_mul hr₁0.le, ← Real.rpow_mul hr₂0.le,
    mul_one_div_cancel hp0.ne', Real.rpow_one, show (-D) * (1 / p) = -D / p by ring]

private lemma one_le_div_two_pow_of_le_logb {R : ℝ} (hR : 0 < R) {k : ℕ}
    (hk : (k : ℝ) ≤ Real.logb 2 R) : 1 ≤ R / (2 : ℝ) ^ k := by
  have hpow_le : (2 : ℝ) ^ k ≤ R := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_logb two_pos (by norm_num) hR]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  exact (one_le_div (by positivity)).mpr hpow_le

private lemma morrey_dyadic_sum {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} {μ : V → ℝ} {C₀ D C₁ C_P p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hpD : D < p) (hC_P : 0 < C_P)
    (hpoinc : ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ u : V → ℝ,
      ∑ x ∈ graphBall G x₀ R, μ x * |u x - weightedAvg μ (graphBall G x₀ R) u| ^ p ≤
        C_P * R ^ p * ballEdgeEnergy G ω p (graphBall G x₀ R) u)
    {x₀ z : V} {R : ℝ} (hR : 1 ≤ R) (hz : z ∈ graphBall G x₀ R) (u : V → ℝ)
    {N : ℕ} (hN_le : (N : ℝ) ≤ Real.logb 2 R) :
    ∑ k ∈ Finset.range N,
        |weightedAvg μ (graphBall G z (R / 2 ^ (k + 1))) u -
          weightedAvg μ (graphBall G z (R / 2 ^ k)) u| ≤
      C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p) *
        (1 - (2 : ℝ) ^ (-(1 - D / p)))⁻¹ * R ^ (1 - D / p) *
        (ballEdgeEnergy G ω p (graphBall G x₀ (2 * R)) u) ^ (1 / p) := by
  have hp : 1 < p := hG2.one_lt_dim.trans hpD
  have hp0 : 0 < p := by linarith
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one hG2.one_le
  have hR0 : 0 < R := by linarith
  let α : ℝ := 1 - D / p
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hp0).mpr hpD)
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos)
  let E_R : ℝ := ballEdgeEnergy G ω p (graphBall G x₀ (2 * R)) u
  let ρ : ℕ → ℝ := fun k ↦ R / (2 : ℝ) ^ k
  have hρ_ge_one : ∀ k ≤ N, 1 ≤ ρ k := fun k hk ↦
    one_le_div_two_pow_of_le_logb hR0 ((Nat.cast_le.mpr hk).trans hN_le)
  have hdyadic : ∀ k < N,
      |weightedAvg μ (graphBall G z (ρ (k + 1))) u -
        weightedAvg μ (graphBall G z (ρ k)) u| ≤
        (C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p)) * R ^ α * E_R ^ (1 / p) * q ^ k := by
    intro k hk
    have hρk1 : 1 ≤ ρ (k + 1) := hρ_ge_one (k + 1) hk
    have hρk : 1 ≤ ρ k := hρ_ge_one k hk.le
    have hρk_pos : 0 < ρ k := zero_lt_one.trans_le hρk
    have hρ_eq : ρ (k + 1) = ρ k / 2 := by dsimp only [ρ]; rw [pow_succ]; ring
    have hsub_k := graphBall_mono G z (show ρ (k + 1) ≤ ρ k by rw [hρ_eq]; linarith)
    have havg := abs_weightedAvg_sub_weightedAvg_le hG1 hG2 hp hC_P hρk1 hρk hsub_k u
      (hpoinc z (ρ k) hρk u)
    have hBk_sub := graphBall_subset_two_mul hG hρk_pos.le
      (div_le_self hR0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hz
    have hE_rpow : (ballEdgeEnergy G ω p (graphBall G z (ρ k)) u) ^ (1 / p) ≤ E_R ^ (1 / p) :=
      Real.rpow_le_rpow (ballEdgeEnergy_nonneg_of_boundedGeometry hG1 _ u)
        (ballEdgeEnergy_mono hG1 hBk_sub u) (one_div_nonneg.mpr hp0.le)
    refine (havg.trans (mul_le_mul_of_nonneg_left hE_rpow (by positivity))).trans_eq ?_
    have hpow_half : (ρ (k + 1)) ^ (-D / p) = 2 ^ (D / p) * (ρ k) ^ (-D / p) := by
      rw [hρ_eq, div_eq_mul_inv, Real.mul_rpow hρk_pos.le (by norm_num), ← Real.rpow_neg_one 2,
        ← Real.rpow_mul (by norm_num), show (-1 : ℝ) * (-D / p) = D / p by ring]; ring
    have hpow_ρk : (ρ k) ^ (-D / p) * ρ k = (ρ k) ^ α := by
      conv_lhs => rhs; rw [← Real.rpow_one (ρ k)]
      rw [← Real.rpow_add hρk_pos, show -D / p + 1 = α by dsimp only [α]; ring]
    have hpow_q : (ρ k) ^ α = R ^ α * q ^ k := by
      have hρk_mul : ρ k = R * (2 : ℝ) ^ (-(k : ℝ)) := by
        dsimp only [ρ]
        rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num)]
      rw [hρk_mul, Real.mul_rpow hR0.le (by positivity), ← Real.rpow_mul (by norm_num),
        show (-(k : ℝ)) * α = (-α) * (k : ℝ) by ring, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    calc C₁ ^ (1 / p) * C_P ^ (1 / p) * (ρ (k + 1)) ^ (-D / p) * ρ k * E_R ^ (1 / p)
        = C₁ ^ (1 / p) * C_P ^ (1 / p) * 2 ^ (D / p) * ((ρ k) ^ (-D / p) * ρ k) *
            E_R ^ (1 / p) := by rw [hpow_half]; ring
      _ = (C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p)) * R ^ α * E_R ^ (1 / p) * q ^ k := by
          rw [hpow_ρk, hpow_q]; ring
  have hE_nn : 0 ≤ E_R := ballEdgeEnergy_nonneg_of_boundedGeometry hG1 _ u
  have hgeom : ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
    rw [show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub], div_eq_mul_inv]
    conv_rhs => rw [← one_mul (1 - q)⁻¹]
    exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hq_pos.le N]) (inv_pos.mpr h1q).le
  calc ∑ k ∈ Finset.range N, |weightedAvg μ (graphBall G z (ρ (k + 1))) u -
          weightedAvg μ (graphBall G z (ρ k)) u|
      ≤ ∑ k ∈ Finset.range N, (C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p)) * R ^ α *
          E_R ^ (1 / p) * q ^ k := Finset.sum_le_sum fun k hk ↦ hdyadic k (Finset.mem_range.mp hk)
    _ = (C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p)) * R ^ α * E_R ^ (1 / p) *
          ∑ k ∈ Finset.range N, q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p)) * R ^ α * E_R ^ (1 / p) * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by positivity) (Real.rpow_nonneg hE_nn _))
    _ = C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p) * (1 - q)⁻¹ * R ^ α * E_R ^ (1 / p) := by ring

private lemma morrey_point_estimate {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} {μ : V → ℝ} {C₀ D C₁ C_P p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hpD : D < p) (hC_P : 0 < C_P)
    (hpoinc : ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ u : V → ℝ,
      ∑ x ∈ graphBall G x₀ R, μ x * |u x - weightedAvg μ (graphBall G x₀ R) u| ^ p ≤
        C_P * R ^ p * ballEdgeEnergy G ω p (graphBall G x₀ R) u)
    {x₀ z : V} {R : ℝ} (hR : 1 ≤ R) (hz : z ∈ graphBall G x₀ R) (u : V → ℝ) :
    |u z - weightedAvg μ (graphBall G z R) u| ≤
      (2 * (C₀ * C_P) ^ (1 / p) +
        C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p) * (1 - (2 : ℝ) ^ (-(1 - D / p)))⁻¹) *
        R ^ (1 - D / p) *
        (ballEdgeEnergy G ω p (graphBall G x₀ (2 * R)) u) ^ (1 / p) := by
  have hp : 1 < p := hG2.one_lt_dim.trans hpD
  have hp0 : 0 < p := by linarith
  have hC₀ : 0 < C₀ := hG1.pos
  have hR0 : 0 < R := by linarith
  let α : ℝ := 1 - D / p
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hp0).mpr hpD)
  let E_R : ℝ := ballEdgeEnergy G ω p (graphBall G x₀ (2 * R)) u
  have hE_nn : 0 ≤ E_R := ballEdgeEnergy_nonneg_of_boundedGeometry hG1 _ u
  let N : ℕ := Nat.floor (Real.logb 2 R)
  have hN_le : (N : ℝ) ≤ Real.logb 2 R := Nat.floor_le (Real.logb_nonneg one_lt_two hR)
  have hlt_N : Real.logb 2 R < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  let ρ : ℕ → ℝ := fun k ↦ R / (2 : ℝ) ^ k
  let B : ℕ → Finset V := fun k ↦ graphBall G z (ρ k)
  have hρN : 1 ≤ ρ N := one_le_div_two_pow_of_le_logb hR0 hN_le
  have hρN_nn : 0 ≤ ρ N := zero_le_one.trans hρN
  have hρN_lt : ρ N < 2 := by
    have hpow_lt : R < 2 * (2 : ℝ) ^ N := by
      calc R = (2 : ℝ) ^ Real.logb 2 R := (Real.rpow_logb two_pos (by norm_num) hR0).symm
        _ < (2 : ℝ) ^ ((N : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_N
        _ = (2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add two_pos _ _
        _ = 2 * (2 : ℝ) ^ N := by rw [Real.rpow_natCast, Real.rpow_one, mul_comm]
    exact (div_lt_iff₀ (by positivity)).mpr hpow_lt
  have hBN_est :
      |u z - weightedAvg μ (B N) u| ≤ 2 * (C₀ * C_P) ^ (1 / p) * R ^ α * E_R ^ (1 / p) := by
    have hzN : z ∈ B N := self_mem_graphBall G z hρN_nn
    have hterm_le : C₀⁻¹ * |u z - weightedAvg μ (B N) u| ^ p ≤
        ∑ x ∈ B N, μ x * |u x - weightedAvg μ (B N) u| ^ p :=
      (mul_le_mul_of_nonneg_right (hG1.inv_le_measure z) (Real.rpow_nonneg (abs_nonneg _) p)).trans
        (Finset.single_le_sum (f := fun x ↦ μ x * |u x - weightedAvg μ (B N) u| ^ p)
          (fun x _ ↦ mul_nonneg (hG1.measure_pos x).le (Real.rpow_nonneg (abs_nonneg _) p)) hzN)
    have hBk_sub := graphBall_subset_two_mul hG hρN_nn
      (div_le_self hR0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hz
    have hpoinc_N := (hpoinc z (ρ N) hρN u).trans (mul_le_mul_of_nonneg_left
      (ballEdgeEnergy_mono hG1 hBk_sub u) (mul_nonneg hC_P.le (Real.rpow_nonneg hρN_nn p)))
    have hpow_le : |u z - weightedAvg μ (B N) u| ^ p ≤ (C₀ * C_P) * (ρ N) ^ p * E_R := by
      have hmul := mul_le_mul_of_nonneg_left (hterm_le.trans hpoinc_N) hC₀.le
      rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at hmul; exact hmul.trans_eq (by ring)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hpow_le
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hE_nn,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hρN_nn p),
      ← Real.rpow_mul hρN_nn, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
    have hρN_le : ρ N ≤ 2 * R ^ α := hρN_lt.le.trans (by
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hR hα_pos.le)
        (by norm_num : (0 : ℝ) ≤ 2))
    calc |u z - weightedAvg μ (B N) u|
        ≤ (C₀ * C_P) ^ (1 / p) * ρ N * E_R ^ (1 / p) := hrpow
      _ ≤ (C₀ * C_P) ^ (1 / p) * (2 * R ^ α) * E_R ^ (1 / p) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρN_le (by positivity)) (Real.rpow_nonneg hE_nn _)
      _ = 2 * (C₀ * C_P) ^ (1 / p) * R ^ α * E_R ^ (1 / p) := by ring
  have hsum_dyadic := morrey_dyadic_sum hG hG1 hG2 hpD hC_P hpoinc hR hz u hN_le
  have hB0 : B 0 = graphBall G z R := by dsimp only [B, ρ]; simp
  have htele : u z - weightedAvg μ (B 0) u = (u z - weightedAvg μ (B N) u) +
      ∑ k ∈ Finset.range N, (weightedAvg μ (B (k + 1)) u - weightedAvg μ (B k) u) := by
    rw [Finset.sum_range_sub (fun k ↦ weightedAvg μ (B k) u) N]; ring
  rw [← hB0, htele]
  calc |(u z - weightedAvg μ (B N) u) +
          ∑ k ∈ Finset.range N, (weightedAvg μ (B (k + 1)) u - weightedAvg μ (B k) u)|
      ≤ |u z - weightedAvg μ (B N) u| +
          |∑ k ∈ Finset.range N, (weightedAvg μ (B (k + 1)) u - weightedAvg μ (B k) u)| :=
        abs_add_le _ _
    _ ≤ |u z - weightedAvg μ (B N) u| +
          ∑ k ∈ Finset.range N, |weightedAvg μ (B (k + 1)) u - weightedAvg μ (B k) u| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ 2 * (C₀ * C_P) ^ (1 / p) * R ^ α * E_R ^ (1 / p) + C₁ ^ (1 / p) * 2 ^ (D / p) *
          C_P ^ (1 / p) * (1 - (2 : ℝ) ^ (-α))⁻¹ * R ^ α * E_R ^ (1 / p) :=
        add_le_add hBN_est hsum_dyadic
    _ = (2 * (C₀ * C_P) ^ (1 / p) + C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p) *
          (1 - (2 : ℝ) ^ (-α))⁻¹) * R ^ α * E_R ^ (1 / p) := by ring

/-- Local Morrey-type oscillation estimate under `(G1)`–`(G3)` in the supercritical regime
$p > D$: there exists a constant $C_M > 0$ depending only on $p, D, C_0, C_1, C_2$ such that, for
every $x_0 \in V$, $R \ge 1$, $u : V \to \mathbb{R}$, and $x, y \in B(x_0, R)$,
$|u(x) - u(y)| \le C_M R^{1 - D/p}
\left(\sum_{z \in B(x_0, 2R)} \sum_{z' \in B(x_0, 2R),\, z' \sim z}
\omega_{zz'} |u(z') - u(z)|^p\right)^{1/p}$. -/
theorem local_morrey {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} {μ : V → ℝ} {C₀ D C₁ C₂ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hG3 : HasRelIsoperimetry G ω μ C₂) (hpD : D < p) :
    ∃ C_M > 0, ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ u : V → ℝ,
      ∀ x ∈ graphBall G x₀ R, ∀ y ∈ graphBall G x₀ R,
        |u x - u y| ≤ C_M * R ^ (1 - D / p) *
          (ballEdgeEnergy G ω p (graphBall G x₀ (2 * R)) u) ^ (1 / p) := by
  have hp : 1 < p := hG2.one_lt_dim.trans hpD
  have hp0 : 0 < p := by linarith
  have hC₀ : 0 < C₀ := hG1.pos
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one hG2.one_le
  obtain ⟨C_P, hC_P, hpoinc⟩ := local_poincare hG1 hG3 hp
  let α : ℝ := 1 - D / p
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hp0).mpr hpD)
  have h1q : 0 < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos))
  let A₁ : ℝ := 2 * (C₀ * C_P) ^ (1 / p) +
    C₁ ^ (1 / p) * 2 ^ (D / p) * C_P ^ (1 / p) * (1 - (2 : ℝ) ^ (-α))⁻¹
  let A₂ : ℝ := 2 * C₁ ^ (1 / p) * C_P ^ (1 / p)
  let C_M : ℝ := 2 * (A₁ + A₂)
  refine ⟨C_M, by positivity, fun x₀ R hR u x hx y hy ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have h2R : 1 ≤ 2 * R := by linarith
  let B_star := graphBall G x₀ (2 * R)
  let E_R : ℝ := ballEdgeEnergy G ω p B_star u
  have hpt : ∀ z ∈ graphBall G x₀ R,
      |u z - weightedAvg μ B_star u| ≤ (A₁ + A₂) * R ^ α * E_R ^ (1 / p) := fun z hz ↦ by
    have hz1 := morrey_point_estimate hG hG1 hG2 hpD hC_P hpoinc hR hz u
    have hz2 := abs_weightedAvg_sub_weightedAvg_le hG1 hG2 hp hC_P hR h2R
      (graphBall_subset_two_mul hG (by linarith) le_rfl hz) u (hpoinc x₀ (2 * R) h2R u)
    have hR_pow : R ^ (-D / p) * R = R ^ α := by
      conv_lhs => rhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR0, show -D / p + 1 = α by dsimp only [α]; ring]
    have hz2' : |weightedAvg μ (graphBall G z R) u - weightedAvg μ B_star u| ≤
        A₂ * R ^ α * E_R ^ (1 / p) := hz2.trans_eq (by
      calc C₁ ^ (1 / p) * C_P ^ (1 / p) * R ^ (-D / p) * (2 * R) * E_R ^ (1 / p)
          = 2 * C₁ ^ (1 / p) * C_P ^ (1 / p) * (R ^ (-D / p) * R) * E_R ^ (1 / p) := by ring
        _ = A₂ * R ^ α * E_R ^ (1 / p) := by rw [hR_pow])
    calc |u z - weightedAvg μ B_star u|
        = |(u z - weightedAvg μ (graphBall G z R) u) +
            (weightedAvg μ (graphBall G z R) u - weightedAvg μ B_star u)| := by ring_nf
      _ ≤ |u z - weightedAvg μ (graphBall G z R) u| +
            |weightedAvg μ (graphBall G z R) u - weightedAvg μ B_star u| := abs_add_le _ _
      _ ≤ A₁ * R ^ α * E_R ^ (1 / p) + A₂ * R ^ α * E_R ^ (1 / p) := add_le_add hz1 hz2'
      _ = (A₁ + A₂) * R ^ α * E_R ^ (1 / p) := by ring
  calc |u x - u y|
      = |(u x - weightedAvg μ B_star u) - (u y - weightedAvg μ B_star u)| := by ring_nf
    _ ≤ |u x - weightedAvg μ B_star u| + |u y - weightedAvg μ B_star u| := abs_sub _ _
    _ ≤ (A₁ + A₂) * R ^ α * E_R ^ (1 / p) + (A₁ + A₂) * R ^ α * E_R ^ (1 / p) :=
        add_le_add (hpt x hx) (hpt y hy)
    _ = C_M * R ^ (1 - D / p) * E_R ^ (1 / p) := by dsimp only [C_M, α]; ring

/-- Supremum formulation of `local_morrey` over $x, y \in B(x_0, R)$. -/
theorem local_morrey_sSup {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {ω : V → V → ℝ} {μ : V → ℝ} {C₀ D C₁ C₂ p : ℝ}
    (hG1 : HasBoundedGeometry G ω μ C₀) (hG2 : HasPolyVolumeGrowth G μ D C₁)
    (hG3 : HasRelIsoperimetry G ω μ C₂) (hpD : D < p) :
    ∃ C_M > 0, ∀ (x₀ : V) (R : ℝ), 1 ≤ R → ∀ u : V → ℝ,
      sSup {d : ℝ | ∃ x ∈ graphBall G x₀ R, ∃ y ∈ graphBall G x₀ R, d = |u x - u y|} ≤
        C_M * R ^ (1 - D / p) *
          (ballEdgeEnergy G ω p (graphBall G x₀ (2 * R)) u) ^ (1 / p) := by
  obtain ⟨C_M, hC_M, hmor⟩ := local_morrey hG hG1 hG2 hG3 hpD
  refine ⟨C_M, hC_M, fun x₀ R hR u ↦ csSup_le ⟨0, x₀, self_mem_graphBall G x₀ (by linarith),
    x₀, self_mem_graphBall G x₀ (by linarith), by simp⟩ ?_⟩
  rintro d ⟨x, hx, y, hy, rfl⟩
  exact hmor x₀ R hR u x hx y hy

end LocalMorrey

end Papers.arxiv_2607_08405
