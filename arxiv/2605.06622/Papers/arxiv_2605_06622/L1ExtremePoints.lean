module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Extreme Points and Sphere Characterization on $S_{\ell_1}$

This module formalizes the first part of Section 3 of Maksym Levchenko and Olesia Zavarzina,
*On the plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces*
(`arXiv:2605.06622`), characterizing the extreme points $\mathrm{ext}(B_{\ell_1}) = \{\pm e_k\}$
and proving Lemmas 3.1–3.2 on antipodal metric characterization and inverse invariance under
non-expansive bijections of $S_{\ell_1}$.

## Main declarations

- `Papers.arxiv_2605_06622.l1BasisSphere`: the $k$-th standard coordinate vector $e_k$ in the
  unit sphere $S_{\ell_1}$ of `lp (fun _ : ℕ ↦ ℝ) 1`.
- `Papers.arxiv_2605_06622.norm_sub_single_self_l1`,
  `Papers.arxiv_2605_06622.norm_sub_single_l1`: single-coordinate norm-splitting identities in
  $\ell_1$.
- `Papers.arxiv_2605_06622.extremePoints_closedBall_l1`: characterization of the extreme points
  of $B_{\ell_1}$ as $\{\pm e_k : k \in \mathbb{N}\}$.
- `Papers.arxiv_2605_06622.eq_pm_single_and_neg_of_forall_norm_sub_eq_two_l1`: metric
  characterization of antipodal coordinate pairs $\pm e_k$ in $S_{\ell_1}$ via distance $2$.
- `Papers.arxiv_2605_06622.symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere`:
  invariance of $\mathrm{ext}(B_{\ell_1})$ and antipodal equivariance on $\mathrm{ext}(B_{\ell_1})$
  under the inverse of any non-expansive bijection of $S_{\ell_1}$.

## Source correspondence

- `SpheresPlasticity.tex`:
  - `\label{l1}`: standard coordinate vectors (`l1BasisSphere`) and extreme points of
    $B_{\ell_1}$ (`extremePoints_closedBall_l1`).
  - `\label{l1lem1}`: `eq_pm_single_and_neg_of_forall_norm_sub_eq_two_l1`.
  - `\label{l1lem2}`: `symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Standard Coordinate Vectors on $S_{\ell_1}$ and Extreme Points of $B_{\ell_1}$ -/

/-- The $k$-th standard unit coordinate vector $e_k$ as an element of the unit sphere of
$\ell_1$. -/
noncomputable def l1BasisSphere (k : ℕ) : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
  ⟨lp.single 1 k (1 : ℝ), by simp⟩

lemma l1BasisSphere_def (k : ℕ) :
    l1BasisSphere k = ⟨lp.single 1 k (1 : ℝ), by simp⟩ := (rfl)

@[simp, grind =]
lemma coe_l1BasisSphere (k : ℕ) :
    ((l1BasisSphere k : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) : lp (fun _ : ℕ ↦ ℝ) 1) =
      lp.single 1 k (1 : ℝ) := (rfl)

lemma l1BasisSphere_apply (k j : ℕ) :
    (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) j = Pi.single (M := fun _ : ℕ ↦ ℝ) k 1 j := (rfl)

lemma l1BasisSphere_apply_self (k : ℕ) :
    (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) k = 1 :=
  Pi.single_eq_same (M := fun _ : ℕ ↦ ℝ) k 1

lemma l1BasisSphere_apply_ne {k j : ℕ} (hjk : j ≠ k) :
    (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) j = 0 :=
  Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk 1

/-- Removing the $k$-th coordinate from $x \in \ell_1$ reduces its $\ell_1$-norm by $|x^k|$. -/
lemma norm_sub_single_self_l1 (x : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) :
    ‖x - lp.single 1 k (x k)‖ = ‖x‖ - |x k| := by
  have h := lp.norm_compl_sum_single (p := 1) (by simp) x {k}
  simpa only [ENNReal.toReal_one, Real.rpow_one, Finset.sum_singleton, Real.norm_eq_abs] using h

/-- Modifying a single coordinate of $y \in \ell_1$ at index $k$ changes the $\ell_1$-norm by
$|y^k - c| - |y^k|$. -/
lemma norm_sub_single_l1 (y : lp (fun _ : ℕ ↦ ℝ) 1) (k : ℕ) (c : ℝ) :
    ‖y - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k c‖ = ‖y‖ - |y k| + |y k - c| := by
  let u : lp (fun _ : ℕ ↦ ℝ) 1 := y - lp.single (E := fun _ : ℕ ↦ ℝ) 1 k c
  have huk : u k = y k - c := by simp [u]
  have husub : u - lp.single 1 k (u k) = y - lp.single 1 k (y k) := by
    rw [huk, lp.single_sub]
    dsimp only [u]
    abel
  have h1 := norm_sub_single_self_l1 u k
  have h2 := norm_sub_single_self_l1 y k
  rw [husub, h2, huk] at h1
  linarith

private lemma eq_single_of_norm_le_abs_apply_l1 {x : lp (fun _ : ℕ ↦ ℝ) 1} {k : ℕ}
    (h : ‖x‖ ≤ |x k|) : x = lp.single 1 k (x k) := by
  have h0 : ‖x - lp.single 1 k (x k)‖ = 0 := by
    linarith [norm_nonneg (x - lp.single 1 k (x k)), norm_sub_single_self_l1 x k]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma mem_extremePoints_closedBall_single_of_abs_eq_one {k : ℕ} {c : ℝ} (hc : |c| = 1) :
    lp.single 1 k c ∈ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).extremePoints ℝ := by
  have hc_sq : c * c = 1 := by
    have hsq : |c| ^ 2 = 1 := by rw [hc]; norm_num
    nlinarith [sq_abs c]
  have he_mem : lp.single 1 k c ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
    rw [mem_closedBall_zero_iff, lp.norm_single zero_lt_one, Real.norm_eq_abs, hc]
  refine mem_extremePoints_iff_left.mpr ⟨he_mem, fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hy₁ hy₂
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hcoord : a * y₁ k + b * y₂ k = c := by
    have hk := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 1 ↦ v k) heq
    simpa only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.single_apply_self] using hk
  have hy₁k : |y₁ k| ≤ 1 := by
    have h1 := lp.norm_apply_le_norm one_ne_zero y₁ k
    rw [Real.norm_eq_abs] at h1
    linarith
  have hy₂k : |y₂ k| ≤ 1 := by
    have h2 := lp.norm_apply_le_norm one_ne_zero y₂ k
    rw [Real.norm_eq_abs] at h2
    linarith
  have hcy₁ : c * y₁ k ≤ 1 := by
    calc c * y₁ k ≤ |c * y₁ k| := le_abs_self _
      _ = |c| * |y₁ k| := abs_mul c (y₁ k)
      _ ≤ 1 := by rw [hc, one_mul]; exact hy₁k
  have hcy₂ : c * y₂ k ≤ 1 := by
    calc c * y₂ k ≤ |c * y₂ k| := le_abs_self _
      _ = |c| * |y₂ k| := abs_mul c (y₂ k)
      _ ≤ 1 := by rw [hc, one_mul]; exact hy₂k
  have hmul : a * (c * y₁ k) + b * (c * y₂ k) = 1 := by
    calc a * (c * y₁ k) + b * (c * y₂ k) = c * (a * y₁ k + b * y₂ k) := by ring
      _ = c * c := by rw [hcoord]
      _ = 1 := hc_sq
  have hcy₁_eq : c * y₁ k = 1 := by nlinarith
  have hy₁k_eq : y₁ k = c := by
    calc y₁ k = (c * c) * y₁ k := by rw [hc_sq, one_mul]
      _ = c * (c * y₁ k) := by ring
      _ = c := by rw [hcy₁_eq, mul_one]
  have hy₁_eq : y₁ = lp.single 1 k (y₁ k) :=
    eq_single_of_norm_le_abs_apply_l1 (by rw [hy₁k_eq, hc]; exact hy₁)
  rwa [hy₁k_eq] at hy₁_eq

/-- The extreme points of the closed unit ball $B_{\ell_1}$ are precisely the signed standard
coordinate vectors $\pm e_k$ for $k \in \mathbb{N}$. -/
theorem extremePoints_closedBall_l1 :
    (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).extremePoints ℝ =
      {x | ∃ k : ℕ, x = lp.single 1 k (1 : ℝ) ∨ x = -lp.single 1 k (1 : ℝ)} := by
  ext x
  constructor
  · intro hx
    rw [mem_extremePoints_iff_left] at hx
    rcases hx with ⟨hx_ball, hx_ext⟩
    rw [mem_closedBall_zero_iff] at hx_ball
    have hx_ne : x ≠ 0 := by
      rintro rfl
      let e₀ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 0 1
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have he₀_mem : e₀ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
        rw [mem_closedBall_zero_iff, he₀_norm]
      have hne₀_mem : -e₀ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
        rw [mem_closedBall_zero_iff, norm_neg, he₀_norm]
      have hseg : (0 : lp (fun _ : ℕ ↦ ℝ) 1) ∈ openSegment ℝ e₀ (-e₀) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have he₀_zero : e₀ = 0 := hx_ext e₀ he₀_mem (-e₀) hne₀_mem hseg
      rw [he₀_zero, norm_zero] at he₀_norm
      norm_num at he₀_norm
    have hx_norm : ‖x‖ = 1 := by
      refine le_antisymm hx_ball ?_
      by_contra! hlt
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      let u : lp (fun _ : ℕ ↦ ℝ) 1 := ‖x‖⁻¹ • x
      have hu_mem : u ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
        rw [mem_closedBall_zero_iff]
        simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
      have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 1) ∈ Metric.closedBall 0 1 := by simp
      have hseg : x ∈ openSegment ℝ 0 u := by
        refine ⟨1 - ‖x‖, ‖x‖, sub_pos.mpr hlt, hpos, sub_add_cancel 1 ‖x‖, ?_⟩
        simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
      exact hx_ne (hx_ext 0 h0_mem u hu_mem hseg).symm
    have hex_k : ∃ k : ℕ, x k ≠ 0 := by
      by_contra! hall
      exact hx_ne (lp.ext (funext hall))
    obtain ⟨k, hxk_ne⟩ := hex_k
    have hxk_le : |x k| ≤ 1 := by
      have hk := lp.norm_apply_le_norm one_ne_zero x k
      rwa [Real.norm_eq_abs, hx_norm] at hk
    have hxk_abs : |x k| = 1 := by
      refine le_antisymm hxk_le ?_
      by_contra! hlt
      set t : ℝ := |x k|
      have ht_pos : 0 < t := abs_pos.mpr hxk_ne
      have h1t_pos : 0 < 1 - t := sub_pos.mpr hlt
      let s : ℝ := if 0 ≤ x k then 1 else -1
      have hs_abs : |s| = 1 := by
        dsimp only [s]; split_ifs <;> norm_num
      have hts : t * s = x k := by
        dsimp only [t, s]
        split_ifs with hnonneg
        · rw [abs_of_nonneg hnonneg, mul_one]
        · rw [abs_of_neg (not_le.mp hnonneg), mul_neg, mul_one, neg_neg]
      let y₁ : lp (fun _ : ℕ ↦ ℝ) 1 := lp.single 1 k s
      let y₂ : lp (fun _ : ℕ ↦ ℝ) 1 := (1 - t)⁻¹ • (x - lp.single 1 k (x k))
      have hy₁_mem : y₁ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
        rw [mem_closedBall_zero_iff]
        simp [y₁, Real.norm_eq_abs, hs_abs]
      have hy₂_mem : y₂ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
        rw [mem_closedBall_zero_iff]
        have hrem : ‖x - lp.single 1 k (x k)‖ = 1 - t := by
          rw [norm_sub_single_self_l1, hx_norm]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1t_pos), hrem,
          inv_mul_cancel₀ h1t_pos.ne']
      have hty₁ : t • y₁ = lp.single 1 k (x k) := by
        rw [← lp.single_smul, smul_eq_mul, hts]
      have h1ty₂ : (1 - t) • y₂ = x - lp.single 1 k (x k) := by
        simp [y₂, smul_smul, mul_inv_cancel₀ h1t_pos.ne']
      have hseg : x ∈ openSegment ℝ y₁ y₂ := by
        refine ⟨t, 1 - t, ht_pos, h1t_pos, add_sub_cancel t 1, ?_⟩
        rw [hty₁, h1ty₂, add_sub_cancel]
      have hy₁x : y₁ = x := hx_ext y₁ hy₁_mem y₂ hy₂_mem hseg
      have hk_eq : |y₁ k| = t := by rw [hy₁x]
      have hy₁k_abs : |y₁ k| = 1 := by simp [y₁, hs_abs]
      linarith
    have hx_eq : x = lp.single 1 k (x k) :=
      eq_single_of_norm_le_abs_apply_l1 (by rw [hx_norm, hxk_abs])
    refine ⟨k, ?_⟩
    rcases eq_or_eq_neg_of_abs_eq hxk_abs with h1 | hneg1
    · left; rwa [h1] at hx_eq
    · right; rw [hneg1, lp.single_neg] at hx_eq; exact hx_eq
  · rintro ⟨k, rfl | rfl⟩
    · exact mem_extremePoints_closedBall_single_of_abs_eq_one (by norm_num)
    · rw [← lp.single_neg]
      exact mem_extremePoints_closedBall_single_of_abs_eq_one (by norm_num)

/-- Every standard unit coordinate vector $e_k$ belongs to $\mathrm{ext}(B_{\ell_1})$. -/
lemma l1BasisSphere_mem_extremePoints (k : ℕ) :
    (l1BasisSphere k : lp (fun _ : ℕ ↦ ℝ) 1) ∈
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).extremePoints ℝ := by
  rw [extremePoints_closedBall_l1, coe_l1BasisSphere]
  exact ⟨k, Or.inl rfl⟩

/-! ### Metric Characterization of Coordinate Vectors on $S_{\ell_1}$ -/

private lemma norm_sub_lt_two_of_mul_pos_l1 {x p : lp (fun _ : ℕ ↦ ℝ) 1}
    (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) {k : ℕ} (hpos : 0 < x k * p k) :
    ‖x - p‖ < 2 := by
  have hdecomp :
      x - p = (x - lp.single 1 k (x k)) - (p - lp.single 1 k (p k)) +
        lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (x k - p k) := by
    rw [lp.single_sub]
    abel
  have htri :
      ‖x - p‖ ≤ ‖x - lp.single 1 k (x k)‖ + ‖p - lp.single 1 k (p k)‖ +
        ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (x k - p k)‖ := by
    rw [hdecomp]
    linarith [norm_add_le (x - lp.single 1 k (x k) - (p - lp.single 1 k (p k)))
      (lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (x k - p k)),
      norm_sub_le (x - lp.single 1 k (x k)) (p - lp.single 1 k (p k))]
  rw [norm_sub_single_self_l1, norm_sub_single_self_l1, hx, hp,
    lp.norm_single zero_lt_one, Real.norm_eq_abs] at htri
  have habs : |x k - p k| < |x k| + |p k| := by
    rcases mul_pos_iff.mp hpos with ⟨hx0, hp0⟩ | ⟨hx0, hp0⟩
    · rw [abs_of_pos hx0, abs_of_pos hp0, abs_lt]
      constructor <;> linarith
    · rw [abs_of_neg hx0, abs_of_neg hp0, abs_lt]
      constructor <;> linarith
  linarith

private lemma apply_ne_zero_of_forall_norm_sub_eq_two_l1
    {p q : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (h : ∀ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1,
      ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - p‖ = 2 ∨ ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - q‖ = 2)
    {k : ℕ} (hpk : (p : lp (fun _ : ℕ ↦ ℝ) 1) k ≠ 0) :
    (q : lp (fun _ : ℕ ↦ ℝ) 1) k ≠ 0 := by
  intro hqk
  have hp_norm : ‖(p : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hq_norm : ‖(q : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  let s : ℝ := if 0 < (p : lp (fun _ : ℕ ↦ ℝ) 1) k then 1 else -1
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsp_pos : 0 < s * (p : lp (fun _ : ℕ ↦ ℝ) 1) k := by
    dsimp only [s]
    split_ifs with hp0
    · linarith
    · have hp_neg : (p : lp (fun _ : ℕ ↦ ℝ) 1) k < 0 :=
        lt_of_le_of_ne (not_lt.mp hp0) hpk
      linarith
  let v : lp (fun _ : ℕ ↦ ℝ) 1 :=
    (q : lp (fun _ : ℕ ↦ ℝ) 1) + lp.single (E := fun _ : ℕ ↦ ℝ) 1 k s
  have hv_k : v k = s := by simp [v, hqk]
  have hv_sub : v - lp.single 1 k (v k) = (q : lp (fun _ : ℕ ↦ ℝ) 1) := by
    rw [hv_k]
    exact add_sub_cancel_right _ _
  have hv_norm : ‖v‖ = 2 := by
    have hrem := norm_sub_single_self_l1 v k
    rw [hv_sub, hq_norm, hv_k, hs_abs] at hrem
    linarith
  let x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
    ⟨(1 / 2 : ℝ) • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, hv_norm]
      norm_num⟩
  have hxp : ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - p‖ < 2 := by
    refine norm_sub_lt_two_of_mul_pos_l1 (mem_sphere_zero_iff_norm.mp x.2) hp_norm (k := k) ?_
    have hxk : (x : lp (fun _ : ℕ ↦ ℝ) 1) k = (1 / 2 : ℝ) * s := by
      simp [x, hv_k]
    rw [hxk]
    linarith
  have hxq : ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - q‖ < 2 := by
    have hdiff :
        (x : lp (fun _ : ℕ ↦ ℝ) 1) - (q : lp (fun _ : ℕ ↦ ℝ) 1) =
          (1 / 2 : ℝ) • (lp.single (E := fun _ : ℕ ↦ ℝ) 1 k s - (q : lp (fun _ : ℕ ↦ ℝ) 1)) := by
      change (1 / 2 : ℝ) • ((q : lp (fun _ : ℕ ↦ ℝ) 1) + lp.single (E := fun _ : ℕ ↦ ℝ) 1 k s) -
        (q : lp (fun _ : ℕ ↦ ℝ) 1) = _
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hle : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 k s - (q : lp (fun _ : ℕ ↦ ℝ) 1)‖ ≤ 2 := by
      calc ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 k s - (q : lp (fun _ : ℕ ↦ ℝ) 1)‖
          ≤ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 k s‖ + ‖(q : lp (fun _ : ℕ ↦ ℝ) 1)‖ :=
            norm_sub_le _ _
        _ = 2 := by rw [lp.norm_single zero_lt_one, Real.norm_eq_abs, hs_abs, hq_norm]; norm_num
    linarith
  rcases h x with hp2 | hq2 <;> linarith

/-- If $p, q \in S_{\ell_1}$ satisfy $\|x - p\| = 2$ or $\|x - q\| = 2$ for every
$x \in S_{\ell_1}$, then $p = \pm e_k$ for some $k \in \mathbb{N}$ and $q = -p$. -/
theorem eq_pm_single_and_neg_of_forall_norm_sub_eq_two_l1
    {p q : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (h : ∀ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1,
      ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - p‖ = 2 ∨ ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - q‖ = 2) :
    (∃ k : ℕ, p = l1BasisSphere k ∨ p = -l1BasisSphere k) ∧ q = -p := by
  have hp_norm : ‖(p : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hq_norm : ‖(q : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hp_ne : (p : lp (fun _ : ℕ ↦ ℝ) 1) ≠ 0 := by
    intro hp0; rw [hp0, norm_zero] at hp_norm; norm_num at hp_norm
  have hex_k : ∃ k : ℕ, (p : lp (fun _ : ℕ ↦ ℝ) 1) k ≠ 0 := by
    by_contra! hall
    exact hp_ne (lp.ext (funext hall))
  obtain ⟨k, hpk⟩ := hex_k
  have hp_other : ∀ j : ℕ, j ≠ k → (p : lp (fun _ : ℕ ↦ ℝ) 1) j = 0 := by
    intro j hjk
    by_contra hpj
    have hqj : (q : lp (fun _ : ℕ ↦ ℝ) 1) j ≠ 0 :=
      apply_ne_zero_of_forall_norm_sub_eq_two_l1 h hpj
    let sp : ℝ := if 0 < (p : lp (fun _ : ℕ ↦ ℝ) 1) k then 1 else -1
    let sq : ℝ := if 0 < (q : lp (fun _ : ℕ ↦ ℝ) 1) j then 1 else -1
    have hsp_abs : |sp| = 1 := by dsimp only [sp]; split_ifs <;> norm_num
    have hsq_abs : |sq| = 1 := by dsimp only [sq]; split_ifs <;> norm_num
    have hsp_pos : 0 < sp * (p : lp (fun _ : ℕ ↦ ℝ) 1) k := by
      dsimp only [sp]
      split_ifs with h0
      · linarith
      · have hneg : (p : lp (fun _ : ℕ ↦ ℝ) 1) k < 0 := lt_of_le_of_ne (not_lt.mp h0) hpk
        linarith
    have hsq_pos : 0 < sq * (q : lp (fun _ : ℕ ↦ ℝ) 1) j := by
      dsimp only [sq]
      split_ifs with h0
      · linarith
      · have hneg : (q : lp (fun _ : ℕ ↦ ℝ) 1) j < 0 := lt_of_le_of_ne (not_lt.mp h0) hqj
        linarith
    let w : lp (fun _ : ℕ ↦ ℝ) 1 :=
      lp.single (E := fun _ : ℕ ↦ ℝ) 1 k sp + lp.single (E := fun _ : ℕ ↦ ℝ) 1 j sq
    have hw_k : w k = sp := by
      simp [w, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk.symm sq]
    have hw_j : w j = sq := by
      simp [w, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk sp]
    have hw_norm : ‖w‖ = 2 := by
      have hrem := norm_sub_single_self_l1 w k
      have hw_sub : w - lp.single 1 k (w k) = lp.single (E := fun _ : ℕ ↦ ℝ) 1 j sq := by
        rw [hw_k]
        exact add_sub_cancel_left _ _
      rw [hw_sub, lp.norm_single zero_lt_one, Real.norm_eq_abs, hsq_abs, hw_k, hsp_abs] at hrem
      linarith
    let x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 :=
      ⟨(1 / 2 : ℝ) • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, hw_norm]
        norm_num⟩
    have hxp : ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - p‖ < 2 := by
      refine norm_sub_lt_two_of_mul_pos_l1 (mem_sphere_zero_iff_norm.mp x.2) hp_norm (k := k) ?_
      have hxk : (x : lp (fun _ : ℕ ↦ ℝ) 1) k = (1 / 2 : ℝ) * sp := by simp [x, hw_k]
      rw [hxk]; linarith
    have hxq : ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - q‖ < 2 := by
      refine norm_sub_lt_two_of_mul_pos_l1 (mem_sphere_zero_iff_norm.mp x.2) hq_norm (k := j) ?_
      have hxj : (x : lp (fun _ : ℕ ↦ ℝ) 1) j = (1 / 2 : ℝ) * sq := by simp [x, hw_j]
      rw [hxj]; linarith
    rcases h x with hp2 | hq2 <;> linarith
  have hsym : ∀ x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1,
      ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - q‖ = 2 ∨ ‖(x : lp (fun _ : ℕ ↦ ℝ) 1) - p‖ = 2 :=
    fun x ↦ (h x).symm
  have hq_other : ∀ j : ℕ, j ≠ k → (q : lp (fun _ : ℕ ↦ ℝ) 1) j = 0 := by
    intro j hjk
    by_contra hqj
    exact apply_ne_zero_of_forall_norm_sub_eq_two_l1 hsym hqj (hp_other j hjk)
  have hp_single : (p : lp (fun _ : ℕ ↦ ℝ) 1) = lp.single 1 k ((p : lp (fun _ : ℕ ↦ ℝ) 1) k) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hp_other j hjk, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
  have hq_single : (q : lp (fun _ : ℕ ↦ ℝ) 1) = lp.single 1 k ((q : lp (fun _ : ℕ ↦ ℝ) 1) k) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hq_other j hjk, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
  have hpk_abs : |(p : lp (fun _ : ℕ ↦ ℝ) 1) k| = 1 := by
    have hn := (congrArg norm hp_single).symm
    rwa [hp_norm, lp.norm_single zero_lt_one, Real.norm_eq_abs] at hn
  have hqk_abs : |(q : lp (fun _ : ℕ ↦ ℝ) 1) k| = 1 := by
    have hn := (congrArg norm hq_single).symm
    rwa [hq_norm, lp.norm_single zero_lt_one, Real.norm_eq_abs] at hn
  have hp_pm : p = l1BasisSphere k ∨ p = -l1BasisSphere k := by
    rcases eq_or_eq_neg_of_abs_eq hpk_abs with h1 | hneg1
    · left; apply Subtype.ext; rw [hp_single, h1, coe_l1BasisSphere]
    · right; apply Subtype.ext; rw [hp_single, hneg1, lp.single_neg, coe_neg_sphere,
        coe_l1BasisSphere]
  have hq_pm : q = l1BasisSphere k ∨ q = -l1BasisSphere k := by
    rcases eq_or_eq_neg_of_abs_eq hqk_abs with h1 | hneg1
    · left; apply Subtype.ext; rw [hq_single, h1, coe_l1BasisSphere]
    · right; apply Subtype.ext; rw [hq_single, hneg1, lp.single_neg, coe_neg_sphere,
        coe_l1BasisSphere]
  have hqp_ne : q ≠ p := by
    intro hqp
    rw [hqp] at h
    rcases h p with hp2 | hp2 <;> simp at hp2
  refine ⟨⟨k, hp_pm⟩, ?_⟩
  rcases hp_pm with rfl | rfl <;> rcases hq_pm with rfl | rfl
  · exact (hqp_ne rfl).elim
  · rfl
  · exact (neg_neg (l1BasisSphere k)).symm
  · exact (hqp_ne rfl).elim

/-- If $F : S_{\ell_1} \to S_{\ell_1}$ is a non-expansive bijection, then for every
$x \in S_{\ell_1}$ lying in $\mathrm{ext}(B_{\ell_1})$ we have
$F^{-1}(x) \in \mathrm{ext}(B_{\ell_1})$ and $F^{-1}(-x) = -F^{-1}(x)$. -/
theorem symm_mem_extremePoints_and_neg_of_bijective_nonexpansive_l1Sphere
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1}
    (hx : (x : lp (fun _ : ℕ ↦ ℝ) 1) ∈
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).extremePoints ℝ) :
    (((Equiv.ofBijective F hbij).symm x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1) :
        lp (fun _ : ℕ ↦ ℝ) 1) ∈
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1).extremePoints ℝ ∧
      (Equiv.ofBijective F hbij).symm (-x) = -(Equiv.ofBijective F hbij).symm x := by
  let e := Equiv.ofBijective F hbij
  have hex_antipodal : ∀ y : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1,
      ‖(y : lp (fun _ : ℕ ↦ ℝ) 1) - x‖ = 2 ∨
        ‖(y : lp (fun _ : ℕ ↦ ℝ) 1) - (-x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1)‖ = 2 := by
    intro y
    have hy_norm : ‖(y : lp (fun _ : ℕ ↦ ℝ) 1)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    rw [extremePoints_closedBall_l1] at hx
    rcases hx with ⟨k, hxk | hxk⟩
    · rcases le_total ((y : lp (fun _ : ℕ ↦ ℝ) 1) k) 0 with hyk | hyk
      · left
        rw [hxk, norm_sub_single_l1, hy_norm, abs_of_nonpos hyk, abs_of_nonpos (by linarith)]
        linarith
      · right
        rw [coe_neg_sphere, hxk, ← lp.single_neg, norm_sub_single_l1, hy_norm,
          abs_of_nonneg hyk, abs_of_nonneg (by linarith)]
        linarith
    · rcases le_total 0 ((y : lp (fun _ : ℕ ↦ ℝ) 1) k) with hyk | hyk
      · left
        rw [hxk, ← lp.single_neg, norm_sub_single_l1, hy_norm,
          abs_of_nonneg hyk, abs_of_nonneg (by linarith)]
        linarith
      · right
        rw [coe_neg_sphere, hxk, neg_neg, norm_sub_single_l1, hy_norm,
          abs_of_nonpos hyk, abs_of_nonpos (by linarith)]
        linarith
  have hmax : ∀ z : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1,
      ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm x‖ = 2 ∨
        ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm (-x)‖ = 2 := by
    intro z
    have htri_pos : ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm x‖ ≤ 2 := by
      calc ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm x‖
          ≤ ‖(z : lp (fun _ : ℕ ↦ ℝ) 1)‖ + ‖(e.symm x : lp (fun _ : ℕ ↦ ℝ) 1)‖ := norm_sub_le _ _
        _ = 2 := by
            rw [mem_sphere_zero_iff_norm.mp z.2, mem_sphere_zero_iff_norm.mp (e.symm x).2]
            norm_num
    have htri_neg : ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm (-x)‖ ≤ 2 := by
      calc ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm (-x)‖
          ≤ ‖(z : lp (fun _ : ℕ ↦ ℝ) 1)‖ + ‖(e.symm (-x) : lp (fun _ : ℕ ↦ ℝ) 1)‖ :=
            norm_sub_le _ _
        _ = 2 := by
            rw [mem_sphere_zero_iff_norm.mp z.2, mem_sphere_zero_iff_norm.mp (e.symm (-x)).2]
            norm_num
    rcases hex_antipodal (F z) with hFz | hFz
    · left
      have hge : 2 ≤ ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm x‖ := by
        have h1 := hne z (e.symm x)
        have hFe : F (e.symm x) = x := e.apply_symm_apply x
        rw [hFe, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hFz] at h1
        exact h1
      linarith
    · right
      have hge : 2 ≤ ‖(z : lp (fun _ : ℕ ↦ ℝ) 1) - e.symm (-x)‖ := by
        have h1 := hne z (e.symm (-x))
        have hFe : F (e.symm (-x)) = -x := e.apply_symm_apply (-x)
        rw [hFe, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hFz] at h1
        exact h1
      linarith
  obtain ⟨⟨k, hpm⟩, hneg_eq⟩ := eq_pm_single_and_neg_of_forall_norm_sub_eq_two_l1 hmax
  refine ⟨?_, hneg_eq⟩
  rw [extremePoints_closedBall_l1]
  rcases hpm with h1 | h1
  · exact ⟨k, Or.inl (by rw [h1, coe_l1BasisSphere])⟩
  · exact ⟨k, Or.inr (by rw [h1, coe_neg_sphere, coe_l1BasisSphere])⟩

end Papers.arxiv_2605_06622
