module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.StrongStableChart
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField

/-!
# 1D Strong-Stable Manifold of `p_{VI₀}` in the Supercritical Regime

Existence, `C²` regularity, `Σ₋`-parameterization, second-order asymptotic expansions, forward
flow invariance, exponential convergence, and local uniqueness characterization of the
one-dimensional strong-stable manifold `W^{ss}(p_{VI₀})` for the supercritical 5D Misner Bianchi
system with `v ∈ (1 / 2, 1)` (`main.tex`), proved under standard
Lean axioms. The constraint chart, linearization, and hyperbolic dichotomy reside in
`Papers.arxiv_2603_13104.StrongStableChart`.

## Main declarations

* **Local strong-stable manifold theorem**: `exists_strongStableManifold_pVI05`,
  `strongStableManifold_pVI05_expansions`.

## Source correspondence

* `main.tex`: `\label{lem:strong-stable-pVI}`,
  `\label{Wsspviv3}`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped NNReal Polynomial

namespace Papers.arxiv_2603_13104

/-! ### 4. Local 1D Strong-Stable Manifold `W^{ss}(p_{VI₀})` and Coordinate Expansions -/

section StrongStableManifold

private theorem norm_sub_affine_le_mul_sq_of_contDiffAt_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {w : E}
    (hcd : ContDiffAt ℝ 2 f 0) (hd : HasDerivAt f w 0) :
    ∃ δ > 0, ∃ C > 0, ∀ σ ∈ Ioo (-δ) δ, ‖f σ - (f 0 + σ • w)‖ ≤ C * σ ^ 2 := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'_cd⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hcd
  obtain ⟨f'', u', hu', hf''_cont, hf''⟩ := contDiffAt_one_iff.mp hf'_cd
  have hf'0 : f' 0 = ContinuousLinearMap.toSpanSingleton ℝ w :=
    (hf' 0 (mem_of_mem_nhds hu)).unique (hasDerivAt_iff_hasFDerivAt.mp hd)
  have hbd : ∀ᶠ x in 𝓝 (0 : ℝ), ‖f'' x‖ < ‖f'' 0‖ + 1 :=
    (hf''_cont.continuousAt hu').norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hu hu') hbd)
  let C : ℝ := ‖f'' 0‖ + 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (by simp [C])
  refine ⟨δ, hδ, C, hC, fun σ hσ ↦ ?_⟩
  have hball : ∀ x ∈ ball (0 : ℝ) δ, ‖f' x - f' 0‖ ≤ C * |x| := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using
      (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy ↦ (hf'' y (hsub hy).1.2).hasFDerivWithinAt)
      (fun y hy ↦ (hsub hy).2.le) (mem_ball_self hδ) hx
  let g : ℝ → E := fun x ↦ f x - (f 0 + x • w)
  let g' : ℝ → E := fun x ↦ (f' x - f' 0) 1
  have hg_deriv : ∀ x ∈ ball (0 : ℝ) δ, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hfx : HasDerivAt f (f' x 1) x := (hf' x (hsub hx).1.1).hasDerivAt
    have hax : HasDerivAt (fun t : ℝ ↦ f 0 + t • w) w x :=
      ((hasDerivAt_const x (f 0)).add ((hasDerivAt_id x).smul_const w)).congr_deriv (by simp)
    refine (hfx.sub hax).congr_deriv ?_
    simp [g', hf'0]
  have hg_bound : ∀ x ∈ ball (0 : ℝ) δ, ‖g' x‖ ≤ C * |x| := fun x hx ↦ by
    calc ‖g' x‖ ≤ ‖f' x - f' 0‖ * ‖(1 : ℝ)‖ := (f' x - f' 0).le_opNorm 1
      _ = ‖f' x - f' 0‖ := by simp
      _ ≤ C * |x| := hball x hx
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_or_gt 0 σ with hnn | hneg
  · have hsub_Icc : Icc 0 σ ⊆ ball (0 : ℝ) δ := fun x hx ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hx.1]; linarith [hx.2, hσ.2]
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g')
      (fun x hx ↦ (hg_deriv x (hsub_Icc hx)).hasDerivWithinAt)
      (fun x hx ↦ (hg_bound x (hsub_Icc (Ico_subset_Icc_self hx))).trans
        (mul_le_mul_of_nonneg_left (show |x| ≤ σ by rw [abs_of_nonneg hx.1]; exact hx.2.le) hC.le))
      σ ⟨hnn, le_rfl⟩
    rw [hg0, sub_zero, sub_zero] at hm
    simpa [g, mul_assoc, sq] using hm
  · have hsub_Icc : Icc σ 0 ⊆ ball (0 : ℝ) δ := fun x hx ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonpos hx.2]; linarith [hx.1, hσ.1]
    have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g')
      (fun x hx ↦ (hg_deriv x (hsub_Icc hx)).hasDerivWithinAt)
      (fun x hx ↦ (hg_bound x (hsub_Icc (Ico_subset_Icc_self hx))).trans
        (mul_le_mul_of_nonneg_left (show |x| ≤ -σ by rw [abs_of_nonpos hx.2.le]; linarith [hx.1])
          hC.le))
      0 ⟨hneg.le, le_rfl⟩
    rw [hg0, zero_sub, norm_neg, zero_sub] at hm
    calc ‖f σ - (f 0 + σ • w)‖ = ‖g σ‖ := rfl
      _ ≤ C * (-σ) * (-σ) := hm
      _ = C * σ ^ 2 := by ring

private theorem sq_le_of_hasDerivWithinAt_close {u u' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (hbd : ∀ t ∈ Ici (0 : ℝ), |u' t - (-3 * c) * u t| ≤ c * |u t|)
    {t : ℝ} (ht : 0 ≤ t) : u t ^ 2 ≤ u 0 ^ 2 := by
  let F : ℝ → ℝ := fun τ ↦ Real.exp ((4 * c) * τ) * u τ ^ 2
  let F' : ℝ → ℝ := fun τ ↦ Real.exp ((4 * c) * τ) * (2 * u τ * u' τ + (4 * c) * u τ ^ 2)
  have hF : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt F (F' τ) (Ici 0) τ := fun τ hτ ↦ by
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp ((4 * c) * s))
        ((4 * c) * Real.exp ((4 * c) * τ)) (Ici 0) τ :=
      (((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul (4 * c))).congr_deriv
        (by simp; ring)).hasDerivWithinAt
    refine (hexp.mul ((hu τ hτ).pow 2)).congr_deriv ?_
    dsimp only [F']; simp only [Nat.cast_ofNat, Pi.pow_apply]; ring
  have hF'_np : ∀ τ ∈ Ici (0 : ℝ), F' τ ≤ 0 := fun τ hτ ↦ by
    have hdiff : |2 * u τ * (u' τ + 3 * c * u τ)| ≤ 2 * c * u τ ^ 2 := by
      have h1 : |2 * u τ * (u' τ + 3 * c * u τ)| = 2 * |u τ| * |u' τ - (-3 * c) * u τ| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, ← abs_mul]; congr 1; ring
      rw [h1]
      calc (2 * |u τ|) * |u' τ - (-3 * c) * u τ|
          ≤ (2 * |u τ|) * (c * |u τ|) := mul_le_mul_of_nonneg_left (hbd τ hτ) (by positivity)
        _ = 2 * c * u τ ^ 2 := by rw [mul_assoc, mul_left_comm |u τ|, ← sq, sq_abs]; ring
    have hlin : 2 * u τ * u' τ + 4 * c * u τ ^ 2 ≤ 0 := by
      have habs := le_abs_self (2 * u τ * (u' τ + 3 * c * u τ))
      linarith [habs.trans hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hlin
  have hle := image_le_of_deriv_right_le_deriv_boundary (f := F) (f' := F') (a := 0) (b := t)
    (fun τ hτ ↦ (hF τ hτ.1).continuousWithinAt.mono (Icc_subset_Ici_self))
    (fun τ hτ ↦ (hF τ hτ.1).mono (Ici_subset_Ici.mpr hτ.1))
    (B := fun _ ↦ F 0) (B' := fun _ ↦ 0) le_rfl continuousOn_const
    (fun τ _ ↦ hasDerivWithinAt_const τ (Ici τ) (F 0))
    (fun τ hτ ↦ hF'_np τ hτ.1) ⟨ht, le_rfl⟩
  have hFt : F t ≤ u 0 ^ 2 := by simpa [F] using hle
  have hexp1 : 1 ≤ Real.exp ((4 * c) * t) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hc.le) ht)
  nlinarith [sq_nonneg (u t)]

private theorem coord4_lt_of_mem_closedBall_pVI05 {v : ℝ} (hv : 1 / 2 < v)
    {y : EuclideanSpace ℝ (Fin 5)} (hy : ‖y - pVI05 v‖ ≤ rVI0 v / (12 * v)) :
    y 4 < y 2 + y 3 := by
  have h2 : |y 2 - 0| ≤ rVI0 v / (12 * v) := by
    simpa [pVI05_apply] using (PiLp.norm_apply_le (y - pVI05 v) 2).trans hy
  have h3 : |y 3 - rVI0 v / (4 * v)| ≤ rVI0 v / (12 * v) := by
    simpa [pVI05_apply, rVI0_def] using (PiLp.norm_apply_le (y - pVI05 v) 3).trans hy
  have h4 : |y 4 - -rVI0 v / (4 * v)| ≤ rVI0 v / (12 * v) := by
    simpa [pVI05_apply, rVI0_def] using (PiLp.norm_apply_le (y - pVI05 v) 4).trans hy
  have hrp := rVI0_pos hv
  have hvpos : 0 < v := by linarith
  rw [neg_div] at h4
  have hq : rVI0 v / (4 * v) = 3 * (rVI0 v / (12 * v)) := by
    field_simp [hvpos.ne']; ring
  linarith [(abs_le.mp h2).1, (abs_le.mp h3).1, (abs_le.mp h4).2,
    div_pos hrp (by positivity : 0 < 12 * v)]

private theorem strongStable_coord1_diff_le {v s : ℝ}
    {A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {e4 z gse : EuclideanSpace ℝ (Fin 4)}
    (hvpos : 0 < v) (he4_1 : e4 1 = 1) (hAs1 : (A (s • e4)) 1 = (-3 / v) * s)
    (hzt_eq : z = s • e4 + gse)
    (hV_lin : ‖bianchi4VF v z - A z‖ ≤ 1 / (16 * v * (‖e4‖ + 1)) * ‖z‖)
    (hg_bd1 : ‖gse‖ ≤ 1 / (8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1)) * ‖s • e4‖) :
    |bianchi4VF v z 1 - (-3 * (1 / v)) * z 1| ≤ (1 / v) * |z 1| := by
  have he4_p1 : 0 < ‖e4‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg e4) zero_lt_one
  have h3v_pos : 0 < 3 / v := div_pos (by norm_num) hvpos
  have hA_p1 : 0 < ‖A‖ + 3 / v + 1 :=
    add_pos (add_pos_of_nonneg_of_pos (norm_nonneg A) h3v_pos) zero_lt_one
  have hden_pos : 0 < 8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hvpos) hA_p1) he4_p1
  have hg_bd2 : ‖gse‖ ≤ (1 / (4 * (‖e4‖ + 1))) * ‖s • e4‖ := by
    refine hg_bd1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hdenom : 4 * (‖e4‖ + 1) ≤ 8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1) := by
      have h8vA : 0 ≤ 8 * v * ‖A‖ := mul_nonneg (mul_nonneg (by norm_num) hvpos.le) (norm_nonneg A)
      have h8v : 0 ≤ 8 * v := mul_nonneg (by norm_num) hvpos.le
      have h24 : 8 * v * (3 / v) = 24 := by field_simp [hvpos.ne']; norm_num
      have hexp : 8 * v * (‖A‖ + 3 / v + 1) = 8 * v * ‖A‖ + 8 * v * (3 / v) + 8 * v := by ring
      have h1 : 4 ≤ 8 * v * (‖A‖ + 3 / v + 1) := by linarith [hexp, h8vA, h8v, h24]
      exact mul_le_mul_of_nonneg_right h1 he4_p1.le
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) he4_p1) hdenom
  have hbd' : ‖gse‖ ≤ (1 / (4 * (‖e4‖ + 1))) * (|s| * ‖e4‖) := by
    rw [norm_smul, Real.norm_eq_abs] at hg_bd2; exact hg_bd2
  have hg1_le : |gse 1| ≤ |s| / 4 := by
    have hpt := PiLp.norm_apply_le gse 1
    rw [Real.norm_eq_abs] at hpt
    calc |gse 1| ≤ ‖gse‖ := hpt
      _ ≤ (1 / (4 * (‖e4‖ + 1))) * (|s| * ‖e4‖) := hbd'
      _ = (‖e4‖ / (‖e4‖ + 1)) * (|s| / 4) := by field_simp [he4_p1.ne']
      _ ≤ 1 * (|s| / 4) := mul_le_mul_of_nonneg_right
            (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) he4_p1.le)
            (div_nonneg (abs_nonneg s) (by norm_num))
      _ = |s| / 4 := one_mul _
  have hz1 : z 1 = s + gse 1 := by
    rw [hzt_eq]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he4_1]
  have hs_le_z : |s| ≤ (4 / 3) * |z 1| := by
    have htri : |s| - |gse 1| ≤ |z 1| := by
      rw [hz1]; simpa using abs_sub_abs_le_abs_sub s (-gse 1)
    linarith only [htri, hg1_le]
  have hz_norm : ‖z‖ ≤ (8 / 3) * (‖e4‖ + 1) * |z 1| := by
    have hgn : ‖gse‖ ≤ |s| * ‖e4‖ :=
      hbd'.trans (mul_le_of_le_one_left (mul_nonneg (abs_nonneg s) (norm_nonneg e4))
        (div_le_one_of_le₀ (by linarith only [norm_nonneg e4]) (mul_pos (by norm_num) he4_p1).le))
    calc ‖z‖ = ‖s • e4 + gse‖ := by rw [hzt_eq]
      _ ≤ ‖s • e4‖ + ‖gse‖ := norm_add_le _ _
      _ ≤ 2 * (|s| * ‖e4‖) := by rw [norm_smul, Real.norm_eq_abs]; linarith only [hgn]
      _ ≤ 2 * (((4 / 3) * |z 1|) * (‖e4‖ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hs_le_z (le_add_of_nonneg_right zero_le_one)
            (norm_nonneg e4) (mul_nonneg (by norm_num) (abs_nonneg _))) (by norm_num)
      _ = (8 / 3) * (‖e4‖ + 1) * |z 1| := by ring
  have hdiff_eq : bianchi4VF v z 1 - (-3 * (1 / v)) * z 1 =
      (bianchi4VF v z 1 - A z 1) + (A gse 1 + (3 / v) * gse 1) := by
    have hAz1 : A z 1 = (-3 / v) * s + A gse 1 := by
      rw [hzt_eq, map_add, PiLp.add_apply, hAs1]
    rw [hz1, show (-3 * (1 / v)) * (s + gse 1) = (-3 / v) * s - (3 / v) * gse 1 by ring]
    linarith only [hAz1]
  rw [hdiff_eq]
  have hdiv : (1 : ℝ) / (6 * v) ≤ 1 / (3 * v) :=
    one_div_le_one_div_of_le (mul_pos (by norm_num) hvpos) (by linarith only [hvpos])
  have ht1 : |bianchi4VF v z 1 - A z 1| ≤ (1 / (3 * v)) * |z 1| := by
    have hpt := PiLp.norm_apply_le (bianchi4VF v z - A z) 1
    rw [Real.norm_eq_abs] at hpt
    have hc_nn : 0 ≤ 1 / (16 * v * (‖e4‖ + 1)) :=
      div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hvpos.le) he4_p1.le)
    calc |bianchi4VF v z 1 - A z 1|
        ≤ ‖bianchi4VF v z - A z‖ := hpt
      _ ≤ 1 / (16 * v * (‖e4‖ + 1)) * ((8 / 3) * (‖e4‖ + 1) * |z 1|) :=
          hV_lin.trans (mul_le_mul_of_nonneg_left hz_norm hc_nn)
      _ = (1 / (6 * v)) * |z 1| := by field_simp [hvpos.ne', he4_p1.ne']; ring
      _ ≤ (1 / (3 * v)) * |z 1| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  have ht2 : |A gse 1 + (3 / v) * gse 1| ≤ (1 / (3 * v)) * |z 1| := by
    have hpt_A := PiLp.norm_apply_le (A gse) 1
    rw [Real.norm_eq_abs] at hpt_A
    have hA_g : |A gse 1| ≤ ‖A‖ * ‖gse‖ := hpt_A.trans (A.le_opNorm _)
    have hpt_g := PiLp.norm_apply_le gse 1
    rw [Real.norm_eq_abs] at hpt_g
    have h3_g : |(3 / v) * gse 1| ≤ (3 / v) * ‖gse‖ := by
      rw [abs_mul, abs_of_pos h3v_pos]
      exact mul_le_mul_of_nonneg_left hpt_g h3v_pos.le
    have hse_le : ‖s • e4‖ ≤ (4 / 3) * (‖e4‖ + 1) * |z 1| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖e4‖ ≤ ((4 / 3) * |z 1|) * (‖e4‖ + 1) :=
            mul_le_mul hs_le_z (le_add_of_nonneg_right zero_le_one)
              (norm_nonneg e4) (mul_nonneg (by norm_num) (abs_nonneg _))
        _ = (4 / 3) * (‖e4‖ + 1) * |z 1| := by ring
    have hsum_g : |A gse 1| + |(3 / v) * gse 1| ≤ (‖A‖ + 3 / v + 1) * ‖gse‖ := by
      calc |A gse 1| + |(3 / v) * gse 1|
          ≤ ‖A‖ * ‖gse‖ + (3 / v) * ‖gse‖ := add_le_add hA_g h3_g
        _ = (‖A‖ + 3 / v) * ‖gse‖ := by ring
        _ ≤ (‖A‖ + 3 / v + 1) * ‖gse‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    have hfac_nn : 0 ≤ 1 / (8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1)) :=
      div_nonneg zero_le_one hden_pos.le
    calc |A gse 1 + (3 / v) * gse 1|
        ≤ |A gse 1| + |(3 / v) * gse 1| := abs_add_le _ _
      _ ≤ (‖A‖ + 3 / v + 1) * ‖gse‖ := hsum_g
      _ ≤ (‖A‖ + 3 / v + 1) * (1 / (8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1)) * ‖s • e4‖) :=
          mul_le_mul_of_nonneg_left hg_bd1 hA_p1.le
      _ ≤ (‖A‖ + 3 / v + 1) * (1 / (8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1)) *
            ((4 / 3) * (‖e4‖ + 1) * |z 1|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hse_le hfac_nn) hA_p1.le
      _ = (1 / (6 * v)) * |z 1| := by field_simp [hvpos.ne', hA_p1.ne', he4_p1.ne']; ring
      _ ≤ (1 / (3 * v)) * |z 1| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  calc |bianchi4VF v z 1 - A z 1 + (A gse 1 + (3 / v) * gse 1)|
      ≤ |bianchi4VF v z 1 - A z 1| + |A gse 1 + (3 / v) * gse 1| := abs_add_le _ _
    _ ≤ (1 / (3 * v)) * |z 1| + (1 / (3 * v)) * |z 1| := add_le_add ht1 ht2
    _ = (1 / (3 * v) + 1 / (3 * v)) * |z 1| := by ring
    _ ≤ (1 / v) * |z 1| := by
        have h23 : 1 / (3 * v) + 1 / (3 * v) ≤ 1 / v := by
          rw [show (1 / (3 * v) + 1 / (3 * v) : ℝ) = 2 / (3 * v) by ring,
            div_le_div_iff₀ (mul_pos (by norm_num) hvpos) hvpos]
          linarith only [hvpos]
        exact mul_le_mul_of_nonneg_right h23 (abs_nonneg _)

private theorem exists_local_bianchi4_data {v : ℝ} (hv : 1 / 2 < v) :
    ∃ (K α ε : ℝ≥0) (r ρ : ℝ),
      (∀ t : ℝ, 0 ≤ t → ∀ z : EuclideanSpace ℝ (Fin 4),
        ‖NormedSpace.exp (t • bianchi4DF v) (strongStableProj4 v z)‖ ≤
          K * Real.exp (-α * t) * ‖z‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ z : EuclideanSpace ℝ (Fin 4),
        ‖NormedSpace.exp (t • bianchi4DF v) (z - strongStableProj4 v z)‖ ≤
          K * Real.exp (α * t) * ‖z‖) ∧
      0 < r ∧ 0 < ρ ∧
      LipschitzOnWith ε (fun z ↦ bianchi4VF v z - bianchi4DF v z) (closedBall 0 r) ∧
      2 * K * (ε * 2) < α ∧
      TauCeti.UniformContDiffOn ℝ 2 (fun z ↦ bianchi4VF v z - bianchi4DF v z) (ball 0 r) ∧
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r, 0 < rad4 v z) ∧
      (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r,
        ‖bianchi4VF v z - bianchi4DF v z‖ ≤
          1 / (16 * v * (‖strongStableEigenvector4 v‖ + 1)) * ‖z‖) ∧
      (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) * ρ < r := by
  have hvpos : 0 < v := by linarith
  obtain ⟨K, α, hK, hα, hs, hu⟩ := exists_dichotomy_bianchi4DF hv
  obtain ⟨δ_rad, hδ_rad, hrad⟩ := exists_closedBall_rad4_pos hv
  let A := bianchi4DF v
  let N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z ↦ bianchi4VF v z - A z
  have hN_cd : ContDiffAt ℝ 2 N 0 :=
    ((contDiffAt_bianchi4VF_zero hv).of_le le_top).sub A.contDiff.contDiffAt
  have hN' : HasFDerivAt N
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) 0 :=
    sub_self A ▸ (hasFDerivAt_bianchi4VF_zero hv).sub A.hasFDerivAt
  let ε : ℝ≥0 := α / (8 * (K + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : 2 * K * (ε * 2) < α := by
    apply NNReal.coe_lt_coe.1
    dsimp [ε]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < α from hα, K.coe_nonneg]
  have hN1 : ContDiffAt ℝ 1 N 0 := hN_cd.of_le (by norm_num)
  obtain ⟨s₁, hs₁, hNs⟩ :=
    (hN1.hasStrictFDerivAt hN' one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt
      ε (by simpa using hε)
  obtain ⟨r₁, hr₁, hr₁s⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨r₂, hr₂, hNn⟩ := hN_cd.exists_uniformContDiffOn_closedBall
  let cV : ℝ := 1 / (16 * v * (‖strongStableEigenvector4 v‖ + 1))
  have hcV : 0 < cV := by positivity
  obtain ⟨r₃, hr₃, hV_lin⟩ := Metric.mem_nhds_iff.mp
    (((hN'.isLittleO.def hcV).mono fun z hz ↦ by simpa [N, bianchi4VF_zero hv] using hz))
  let r : ℝ := min (r₁ / 2) (min r₂ (min δ_rad (r₃ / 2)))
  have hr : 0 < r := lt_min (half_pos hr₁) (lt_min hr₂ (lt_min hδ_rad (half_pos hr₃)))
  have hr_r₁ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r ⊆ s₁ :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))).trans hr₁s
  have hr_r₂ : ball (0 : EuclideanSpace ℝ (Fin 4)) r ⊆ closedBall 0 r₂ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_rad : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r ⊆ closedBall 0 δ_rad :=
    closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_r₃ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r ⊆ ball 0 r₃ :=
    (closedBall_subset_ball (lt_of_le_of_lt ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hr₃)))
  have hsmallR : 2 * (K : ℝ) * ((ε : ℝ) * 2) < α := by exact_mod_cast hsmall
  obtain ⟨ρ, hρ, hρr⟩ := exists_pos_mul_lt hr
    ((K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α))
  exact ⟨K, α, ε, r, ρ, hs, hu, hr, hρ, hNs.mono hr_r₁, hsmall, hNn.mono hr_r₂,
    fun z hz ↦ hrad z (hr_rad hz), fun z hz ↦ hV_lin (hr_r₃ hz), hρr⟩

/-- **Local 1D Strong-Stable Manifold of `p_{VI₀}`.** For `v ∈ (1 / 2, 1)`, there exist
confinement and
initial neighborhoods `r₅, ρ₅ > 0`, a `Σ₋`-interval `(-ε, ε)`, exponential decay rate `β > 0`,
and a `C²` curve `γ_ss : ℝ → EuclideanSpace ℝ (Fin 5)` passing through `p_{VI₀}` tangent to
`e_{ss}` such that `γ_ss` is parameterized by `Σ₋`, satisfies `constraint5 = 0` and the `O(Σ₋²)`
asymptotic expansion `(2.20a–d)`, is forward flow-invariant with exponential convergence to
`p_{VI₀}`, and uniquely characterizes every forward solution remaining in
`closedBall (p_{VI₀}) r₅`. -/
theorem exists_strongStableManifold_pVI05 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) :
    ∃ r₅ > 0, ∃ ρ₅ > 0, ∃ ε > 0, ∃ C > 0, ∃ β > 0, ∃ C_exp > 0,
      ∃ γ_ss : ℝ → EuclideanSpace ℝ (Fin 5),
        γ_ss 0 = pVI05 v ∧
        HasDerivAt γ_ss (strongStableEigenvector5 v) 0 ∧
        ContDiffOn ℝ 2 γ_ss (Ioo (-ε) ε) ∧
        (∀ σ ∈ Ioo (-ε) ε, γ_ss σ 1 = σ ∧ constraint5 (γ_ss σ) = 0 ∧
          ‖γ_ss σ - (pVI05 v + σ • strongStableEigenvector5 v)‖ ≤ C * σ ^ 2) ∧
        (∀ σ ∈ Ioo (-ε) ε, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
          IsSolution5On v γ (Ici 0) ∧ γ 0 = γ_ss σ ∧
          MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅) ∧
          (∀ t ≥ 0, γ t ∈ γ_ss '' Ioo (-ε) ε) ∧
          Tendsto γ atTop (𝓝 (pVI05 v)) ∧
          ∀ t ≥ 0, ‖γ t - pVI05 v‖ ≤ C_exp * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖) ∧
        (∀ y ∈ closedBall (pVI05 v) ρ₅, constraint5 y = 0 →
          (∃ γ : ℝ → EuclideanSpace ℝ (Fin 5), IsSolution5On v γ (Ici 0) ∧ γ 0 = y ∧
            MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅)) →
          y 1 ∈ Ioo (-ε) ε ∧ y = γ_ss (y 1)) ∧
        {y ∈ closedBall (pVI05 v) ρ₅ | constraint5 y = 0 ∧
          ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5), IsSolution5On v γ (Ici 0) ∧ γ 0 = y ∧
            MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅)} =
          (γ_ss '' Ioo (-ε) ε) ∩ closedBall (pVI05 v) ρ₅ ∧
        (∀ γ : ℝ → EuclideanSpace ℝ (Fin 5), IsSolution5On v γ (Ici 0) →
          MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅) →
          Tendsto γ atTop (𝓝 (pVI05 v)) ∧
          ∀ t ≥ 0, ‖γ t - pVI05 v‖ ≤ C_exp * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖) := by
  have hv12 : 1 / 2 < v := hv.1
  have hvpos : 0 < v := by linarith
  obtain ⟨K, α, ε_N, r₄, ρ_LP, hs, hu, hr₄, hρ_LP, hN, hsmall, hNn, hrad_r₄, hV_lin, hρr⟩ :=
    exists_local_bianchi4_data hv12
  let A := bianchi4DF v
  let P := strongStableProj4 v
  let N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z ↦ bianchi4VF v z - A z
  have hP : IsIdempotentElem P := isIdempotentElem_strongStableProj4 hv12
  have hAP : Commute A P := commute_bianchi4DF_strongStableProj4 hv12
  have hN0 : N 0 = 0 := by simp [N, bianchi4VF_zero hv12]
  have hN' : HasFDerivAt N
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) 0 :=
    sub_self A ▸ (hasFDerivAt_bianchi4VF_zero hv12).sub A.hasFDerivAt
  let g := ContinuousLinearMap.localStableGraphMap A P N r₄ hs hu hr₄.le hN hsmall
  have hg0 : g 0 = 0 := ContinuousLinearMap.localStableGraphMap_zero hs hu hr₄.le hN hsmall hN0
  have hg' : HasFDerivAt g 0 0 :=
    ContinuousLinearMap.hasFDerivAt_localStableGraphMap_zero hs hu hr₄.le hN hsmall hN0 hN'
  have hg_cd : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) ρ_LP, ContDiffAt ℝ 2 g z :=
    fun z hz ↦ ContinuousLinearMap.contDiffAt_localStableGraphMap_of_uniformContDiffOn hs hu
      hr₄.le hN hsmall hN0 hNn
      ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by
        have hsmallR : 2 * (K : ℝ) * ((ε_N : ℝ) * 2) < α := by exact_mod_cast hsmall
        exact div_nonneg K.coe_nonneg (sub_nonneg.mpr ((div_le_one
          (by exact_mod_cast lt_of_le_of_lt zero_le hsmall)).mpr hsmallR.le)))).trans_lt hρr)
  have hPg : ∀ z, P (g z) = 0 :=
    ContinuousLinearMap.apply_localStableGraphMap hs hu hr₄.le hN hsmall hP hAP
  let e4 := strongStableEigenvector4 v
  have he4_pos : 0 < ‖e4‖ := norm_pos_iff.mpr (strongStableEigenvector4_ne_zero v)
  let φ : ℝ → ℝ := fun s ↦ (s • e4 + g (s • e4)) 1
  have hφ0 : φ 0 = 0 := by simp [φ, hg0]
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := by
    have hline : ContDiffAt ℝ 2 (fun s : ℝ ↦ s • e4) 0 :=
      (contDiff_id.smul contDiff_const).contDiffAt
    have hg0_cd : ContDiffAt ℝ 2 g ((0 : ℝ) • e4) := by
      rw [zero_smul]; exact hg_cd 0 (mem_closedBall_self hρ_LP.le)
    have hsum_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ s • e4 + g (s • e4)) 0 :=
      hline.add (hg0_cd.comp 0 hline)
    exact (contDiffAt_piLp_apply (𝕜 := ℝ) (E := fun _ : Fin 4 ↦ ℝ) 2).comp 0 hsum_cd
  have hφ_fderiv : HasFDerivAt φ (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 := by
    have hline : HasFDerivAt (fun s : ℝ ↦ s • e4) (ContinuousLinearMap.toSpanSingleton ℝ e4) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e4).hasFDerivAt
    have hgc : HasFDerivAt (fun s : ℝ ↦ g (s • e4))
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) 0 := by
      have hg'0 : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
          ((0 : ℝ) • e4) := by
        rw [zero_smul]; exact hg'
      exact (hg'0.comp (0 : ℝ) hline).congr_fderiv (ContinuousLinearMap.zero_comp _)
    have hp0 : (0 : ℝ) • e4 + g ((0 : ℝ) • e4) = 0 := by simp [hg0]
    have hpi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) 1) ((0 : ℝ) • e4 + g ((0 : ℝ) • e4)) := by
      rw [hp0]; exact PiLp.hasFDerivAt_apply 2 (0 : EuclideanSpace ℝ (Fin 4)) 1
    have hsum := hpi.comp (0 : ℝ) (hline.add hgc)
    refine hsum.congr_fderiv ?_
    ext; simp [e4, strongStableEigenvector4_apply]
  let sFun : ℝ → ℝ := hφ_cd.localInverse hφ_fderiv (by norm_num)
  have hsFun0 : sFun 0 = 0 := by
    simpa [sFun, hφ0] using hφ_cd.localInverse_apply_image hφ_fderiv (by norm_num)
  have hsFun_cd : ContDiffAt ℝ 2 sFun 0 := by
    rw [← hφ0]; exact hφ_cd.to_localInverse hφ_fderiv (by norm_num)
  have hsFun_deriv : HasDerivAt sFun 1 0 := by
    have hs := (hφ_cd.hasStrictFDerivAt hφ_fderiv (by norm_num)).to_localInverse.hasFDerivAt
    rw [hφ0] at hs
    refine hasDerivAt_iff_hasFDerivAt.mpr (hs.congr_fderiv ?_)
    ext; simp
  let z_ss : ℝ → EuclideanSpace ℝ (Fin 4) := fun σ ↦ sFun σ • e4 + g (sFun σ • e4)
  let γ_ss : ℝ → EuclideanSpace ℝ (Fin 5) := fun σ ↦ chartTo5 v (z_ss σ)
  have hz_ss0 : z_ss 0 = 0 := by simp [z_ss, hsFun0, hg0]
  have hγ_ss0 : γ_ss 0 = pVI05 v := by simp [γ_ss, hz_ss0, chartTo5_zero hv12]
  have hz_ss_cd : ContDiffAt ℝ 2 z_ss 0 := by
    have hs1 : ContDiffAt ℝ 2 (fun σ : ℝ ↦ sFun σ • e4) 0 := hsFun_cd.smul contDiffAt_const
    have hg0_cd : ContDiffAt ℝ 2 g (sFun 0 • e4) := by
      rw [hsFun0, zero_smul]; exact hg_cd 0 (mem_closedBall_self hρ_LP.le)
    exact hs1.add (hg0_cd.comp 0 hs1)
  have hγ_ss_cd : ContDiffAt ℝ 2 γ_ss 0 := by
    have hch : ContDiffAt ℝ 2 (chartTo5 v) (z_ss 0) := by
      rw [hz_ss0]; exact (contDiffAt_chartTo5_zero hv12).of_le le_top
    exact hch.comp 0 hz_ss_cd
  have hγ_ss_deriv : HasDerivAt γ_ss (strongStableEigenvector5 v) 0 := by
    have hline : HasFDerivAt (fun σ : ℝ ↦ sFun σ • e4)
        (ContinuousLinearMap.toSpanSingleton ℝ e4) 0 := by
      simpa using (hsFun_deriv.smul_const e4).hasFDerivAt
    have hg0' : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (sFun 0 • e4) := by
      rw [hsFun0, zero_smul]; exact hg'
    have hgc : HasFDerivAt (fun σ : ℝ ↦ g (sFun σ • e4))
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) 0 :=
      (hg0'.comp (0 : ℝ) hline).congr_fderiv (ContinuousLinearMap.zero_comp _)
    have hz_d := (hline.add hgc).congr_fderiv (add_zero _)
    have hch' : HasFDerivAt (chartTo5 v) (chartTo5DF v) (z_ss 0) := by
      rw [hz_ss0]; exact hasFDerivAt_chartTo5_zero hv12
    have hchart_d := hch'.comp (0 : ℝ) hz_d
    refine hasDerivAt_iff_hasFDerivAt.mpr (hchart_d.congr_fderiv ?_)
    ext1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact chartTo5DF_strongStableEigenvector4 v
  obtain ⟨δ_tay, hδ_tay, C_tay, hC_tay, h_tay⟩ :=
    norm_sub_affine_le_mul_sq_of_contDiffAt_two hγ_ss_cd hγ_ss_deriv
  obtain ⟨u_cd, hu_cd, hγ_cdOn⟩ := hγ_ss_cd.contDiffOn (m := 2) le_rfl (by norm_num)
  have hright_ev : ∀ᶠ σ in 𝓝 (0 : ℝ), φ (sFun σ) = σ := by
    have h := (hφ_cd.hasStrictFDerivAt hφ_fderiv (by norm_num)).eventually_right_inverse
    rw [hφ0] at h
    exact h
  have hleft_ev : ∀ᶠ s in 𝓝 (0 : ℝ), sFun (φ s) = s :=
    (hφ_cd.hasStrictFDerivAt hφ_fderiv (by norm_num)).eventually_left_inverse
  obtain ⟨η_s, hη_s, hη_s_sub⟩ := Metric.mem_nhds_iff.mp hleft_ev
  have hg_bd_ev : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
      ‖g w‖ ≤ 1 / (8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1)) * ‖w‖ :=
    (hg'.isLittleO.def (by positivity : 0 < 1 / (8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1)))).mono
      fun w hw ↦ by simpa [hg0] using hw
  obtain ⟨δ_g, hδ_g, hδ_g_sub⟩ := Metric.mem_nhds_iff.mp hg_bd_ev
  let r₅ : ℝ := min r₄ (rVI0 v / (12 * v))
  have hr₅_pos : 0 < r₅ := lt_min hr₄ (div_pos (rVI0_pos hv12) (by linarith))
  have hchart_lip : ∃ L_ch > 0, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r₄,
      ‖chartTo5 v z - pVI05 v‖ ≤ L_ch * ‖z‖ := by
    have hc1 : ContinuousOn (fderiv ℝ (chartTo5 v)) (closedBall 0 r₄) :=
      (((contDiffOn_chartTo5 v (s := {z | 0 < rad4 v z}) fun _ hz ↦
          ne_of_gt hz).of_le le_top).continuousOn_fderiv_of_isOpen
        (isOpen_lt continuous_const (continuous_rad4 v)) le_rfl).mono fun z hz ↦ hrad_r₄ z hz
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) r₄).exists_bound_of_continuousOn hc1
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz ↦ ?_⟩
    have hdiff : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r₄,
        DifferentiableAt ℝ (chartTo5 v) w := fun w hw ↦
      ((contDiffOn_chartTo5 v (s := {z | 0 < rad4 v z}) fun _ hz ↦ ne_of_gt hz).contDiffAt
        ((isOpen_lt continuous_const (continuous_rad4 v)).mem_nhds (hrad_r₄ w hw))).differentiableAt
          (by simp)
    simpa [chartTo5_zero hv12] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) r₄).norm_image_sub_le_of_norm_fderiv_le
        hdiff (fun w hw ↦ (hM w hw).trans (le_max_left _ _)) (mem_closedBall_self hr₄.le) hz
  obtain ⟨L_ch, hL_ch, hchart_bd⟩ := hchart_lip
  let ρ_dom : ℝ := min ρ_LP (min (η_s * ‖e4‖ / 2) (δ_g / 2))
  have hρ_dom : 0 < ρ_dom := lt_min hρ_LP (lt_min (by positivity) (half_pos hδ_g))
  let C_LP : ℝ := (K : ℝ) / (1 - 2 * K * ((ε_N : ℝ) * 2) / α)
  have hC_LP : 0 ≤ C_LP := by
    have hsmallR : 2 * (K : ℝ) * ((ε_N : ℝ) * 2) < α := by exact_mod_cast hsmall
    exact div_nonneg K.coe_nonneg (sub_nonneg.mpr ((div_le_one
      (by exact_mod_cast lt_of_le_of_lt zero_le hsmall)).mpr hsmallR.le))
  let δ_z0 : ℝ := min r₄ (min (r₅ / ((L_ch + 1) * (C_LP + 1)))
    (ρ_dom / ((‖P‖ + 1) * (C_LP + 1))))
  have hδ_z0 : 0 < δ_z0 := lt_min hr₄ (lt_min (div_pos hr₅_pos (by positivity))
    (div_pos hρ_dom (by positivity)))
  have hz_ss_nhds : ∀ᶠ σ in 𝓝 (0 : ℝ), ‖z_ss σ‖ < δ_z0 := by
    have hlim : Tendsto (fun σ ↦ ‖z_ss σ‖) (𝓝 0) (𝓝 0) := by
      simpa [hz_ss0] using hz_ss_cd.continuousAt.norm.tendsto
    exact hlim.eventually (gt_mem_nhds hδ_z0)
  have hs_nhds : ∀ᶠ σ in 𝓝 (0 : ℝ), ‖sFun σ • e4‖ ≤ ρ_dom := by
    have hlim : Tendsto (fun σ ↦ ‖sFun σ • e4‖) (𝓝 0) (𝓝 0) := by
      simpa [hsFun0] using
        (hsFun_deriv.continuousAt.smul (continuousAt_const (y := e4))).norm.tendsto
    exact hlim.eventually (Iic_mem_nhds hρ_dom)
  have hu_ev : ∀ᶠ σ in 𝓝 (0 : ℝ), σ ∈ u_cd := hu_cd
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
    ((hu_ev.and hright_ev).and (hz_ss_nhds.and hs_nhds))
  let ε₁ : ℝ := min ε δ_tay
  have hε₁ : 0 < ε₁ := lt_min hε hδ_tay
  have hIoo_ball : ∀ {σ : ℝ}, σ ∈ Ioo (-ε₁) ε₁ → σ ∈ ball (0 : ℝ) ε := fun hσ ↦
    mem_ball_zero_iff.mpr (abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hσ.1,
      lt_of_lt_of_le hσ.2 (min_le_left _ _)⟩)
  let ρ₅ : ℝ := min r₅ (min (ε₁ / 2) (ρ_dom / (‖P‖ + 1)))
  have hρ₅ : 0 < ρ₅ := lt_min hr₅_pos (lt_min (half_pos hε₁) (div_pos hρ_dom (by positivity)))
  let β : ℝ := ((α : ℝ) - 2 * K * ((ε_N : ℝ) * 2)) / 2
  have hsmallR : 2 * (K : ℝ) * ((ε_N : ℝ) * 2) < α := by exact_mod_cast hsmall
  have hβ : 0 < β := by simp only [β]; linarith
  have hβα : 2 * (K : ℝ) * ((ε_N : ℝ) * 2) < (α : ℝ) - β := by simp only [β]; linarith
  let C_exp_4 : ℝ := (K : ℝ) / (1 - 2 * K * ((ε_N : ℝ) * 2) / ((α : ℝ) - β))
  have hαβ_pos : 0 < (α : ℝ) - β := by
    have hnn : 0 ≤ 2 * (K : ℝ) * ((ε_N : ℝ) * 2) := by positivity
    linarith [hβα]
  have hC_exp_4_nn : 0 ≤ C_exp_4 :=
    div_nonneg K.coe_nonneg (sub_nonneg.mpr ((div_le_one hαβ_pos).mpr hβα.le))
  let C_exp : ℝ := max (L_ch * C_exp_4) 1
  have hC_exp : 0 < C_exp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_decay : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 5), IsSolution5On v γ (Ici 0) →
      MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅) →
      Tendsto γ atTop (𝓝 (pVI05 v)) ∧
      ∀ t ≥ 0, ‖γ t - pVI05 v‖ ≤ C_exp * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖ := by
    intro γ hγ hmaps
    have hlt_all : ∀ t ∈ Ici (0 : ℝ), γ t 4 < γ t 2 + γ t 3 := fun t ht ↦
      coord4_lt_of_mem_closedBall_pVI05 hv12 ((mem_closedBall_iff_norm.mp (hmaps ht)).trans
        (min_le_right _ _))
    let z : ℝ → EuclideanSpace ℝ (Fin 4) := proj5To4 v ∘ γ
    have hz_ode : IsIntegralCurveOn z (fun _ w ↦ bianchi4VF v w) (Ici 0) :=
      isIntegralCurveOn_proj5To4_of_isSolution5On hγ hlt_all
    have hz_maps : MapsTo z (Ici 0) (closedBall 0 r₄) := fun t ht ↦ mem_closedBall_zero_iff.mpr
      ((norm_proj5To4_le v (γ t)).trans ((mem_closedBall_iff_norm.mp (hmaps ht)).trans
        (min_le_left _ _)))
    have hz_retract : IsIntegralCurveOn z (fun _ w ↦ A w + (N ∘ TauCeti.radialRetraction r₄) w)
        (Ici 0) := by
      have heq : (fun (_ : ℝ) w ↦ A w + N w) = fun _ w ↦ bianchi4VF v w := by
        ext _ w i; simp [N]
      exact (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hz_maps).mp
        (heq ▸ hz_ode)
    have hdecay_z : ∀ t ≥ 0, ‖z t‖ ≤ C_exp_4 * Real.exp (-β * t) * ‖z 0‖ := fun t ht ↦
      ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded hs hu
        (hN.comp_radialRetraction hr₄.le) (by simp [bianchi4VF_zero hv12]) hP hAP hβ.le
        (by simpa using hβα) hz_retract
        (fun s hs' ↦ mem_closedBall_zero_iff.mp (hz_maps hs')) ht
    have hdecay_γ : ∀ t ≥ 0, ‖γ t - pVI05 v‖ ≤ C_exp * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖ := by
      intro t ht
      rw [← chartTo5_proj5To4 (hγ t ht).2 (hlt_all t ht)]
      calc ‖chartTo5 v (z t) - pVI05 v‖
          ≤ L_ch * ‖z t‖ := hchart_bd (z t) (hz_maps ht)
        _ ≤ L_ch * (C_exp_4 * Real.exp (-β * t) * ‖z 0‖) :=
            mul_le_mul_of_nonneg_left (hdecay_z t ht) hL_ch.le
        _ = (L_ch * C_exp_4) * Real.exp (-β * t) * ‖z 0‖ := by ring
        _ ≤ (L_ch * C_exp_4) * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖ := by
            gcongr; exact norm_proj5To4_le v (γ 0)
        _ ≤ C_exp * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖ := by gcongr; exact le_max_left _ _
    refine ⟨?_, hdecay_γ⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ ↦ C_exp * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hβ)).const_mul C_exp).mul_const ‖γ 0 - pVI05 v‖
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hdecay_γ t ht) hlim
  have hchar : ∀ y ∈ closedBall (pVI05 v) ρ₅, constraint5 y = 0 →
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin 5), IsSolution5On v γ (Ici 0) ∧ γ 0 = y ∧
        MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅)) →
      y 1 ∈ Ioo (-ε₁) ε₁ ∧ y = γ_ss (y 1) := by
    intro y hy hcon ⟨γ, hγ, hy0, hmaps⟩
    have hy1_mem : y 1 ∈ Ioo (-ε₁) ε₁ := by
      have h1 : |y 1| ≤ ρ₅ := by
        have hp1 : pVI05 v 1 = 0 := by simp [pVI05_apply]
        simpa [hp1] using (PiLp.norm_apply_le (y - pVI05 v) 1).trans (mem_closedBall_iff_norm.mp hy)
      have hlt : ρ₅ < ε₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self hε₁)
      exact abs_lt.mp (lt_of_le_of_lt h1 hlt)
    have hlt_all : ∀ t ∈ Ici (0 : ℝ), γ t 4 < γ t 2 + γ t 3 := fun t ht ↦
      coord4_lt_of_mem_closedBall_pVI05 hv12 ((mem_closedBall_iff_norm.mp (hmaps ht)).trans
        (min_le_right _ _))
    let z : ℝ → EuclideanSpace ℝ (Fin 4) := proj5To4 v ∘ γ
    have hz_ode : IsIntegralCurveOn z (fun _ w ↦ bianchi4VF v w) (Ici 0) :=
      isIntegralCurveOn_proj5To4_of_isSolution5On hγ hlt_all
    have hz_maps : MapsTo z (Ici 0) (closedBall 0 r₄) := fun t ht ↦ mem_closedBall_zero_iff.mpr
      ((norm_proj5To4_le v (γ t)).trans ((mem_closedBall_iff_norm.mp (hmaps ht)).trans
        (min_le_left _ _)))
    have hPz0 : ‖P (z 0)‖ ≤ ρ_LP := by
      have hz0_bd : ‖z 0‖ ≤ ρ₅ := by
        simpa [z, hy0] using (norm_proj5To4_le v y).trans (mem_closedBall_iff_norm.mp hy)
      calc ‖P (z 0)‖ ≤ ‖P‖ * ‖z 0‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (ρ_dom / (‖P‖ + 1)) := mul_le_mul_of_nonneg_left
            (hz0_bd.trans ((min_le_right _ _).trans (min_le_right _ _))) (norm_nonneg P)
        _ ≤ ρ_dom := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hρ_dom.le]
        _ ≤ ρ_LP := min_le_left _ _
    have hset := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
      hs hu hr₄.le hN hsmall hN0 hP hAP hρr.le
    have heq_vf : (fun (_ : ℝ) w ↦ A w + N w) = fun _ w ↦ bianchi4VF v w := by
      ext _ w i; simp [N]
    rw [heq_vf] at hset
    have hz0_in : z 0 ∈ (fun w ↦ w + g w) '' (Set.range P ∩ closedBall 0 ρ_LP) := by
      rw [← hset]; exact ⟨⟨z, hz_ode, rfl, hz_maps⟩, hPz0⟩
    obtain ⟨w, ⟨hw_rng, _⟩, hw_eq⟩ := hz0_in
    obtain ⟨s, rfl⟩ := (mem_range_strongStableProj4_iff hv12 w).mp hw_rng
    have hse4_bd : ‖s • e4‖ ≤ ρ_dom := by
      have hPz_eq : P (z 0) = s • e4 := by
        rw [← hw_eq, map_add, hPg, add_zero, strongStableProj4_smul_eigenvector4 hv12]
      rw [← hPz_eq]
      have hz0_bd : ‖z 0‖ ≤ ρ₅ := by
        simpa [z, hy0] using (norm_proj5To4_le v y).trans (mem_closedBall_iff_norm.mp hy)
      calc ‖P (z 0)‖ ≤ ‖P‖ * ‖z 0‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (ρ_dom / (‖P‖ + 1)) := mul_le_mul_of_nonneg_left
            (hz0_bd.trans ((min_le_right _ _).trans (min_le_right _ _))) (norm_nonneg P)
        _ ≤ ρ_dom := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hρ_dom.le]
    have hs_ball : s ∈ ball (0 : ℝ) η_s := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      have hnorm : |s| * ‖e4‖ = ‖s • e4‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hle : |s| * ‖e4‖ ≤ η_s * ‖e4‖ / 2 :=
        hnorm ▸ hse4_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hlt : |s| * ‖e4‖ < η_s * ‖e4‖ := by linarith [mul_pos hη_s he4_pos]
      exact lt_of_mul_lt_mul_right hlt he4_pos.le
    have hy1_eq : y 1 = φ s := by
      have hz01 : (z 0) 1 = y 1 := by simp [z, hy0, proj5To4_apply]
      rw [← hz01, ← hw_eq]
    have hsFun_eq : sFun (y 1) = s := by rw [hy1_eq]; exact hη_s_sub hs_ball
    refine ⟨hy1_mem, ?_⟩
    have hy_ch : chartTo5 v (z 0) = y := by
      simpa [z, hy0] using chartTo5_proj5To4 (v := v) hcon (hy0 ▸ hlt_all 0 le_rfl)
    have hz0_eq : z 0 = z_ss (y 1) := by
      dsimp only [z_ss, e4]; rw [hsFun_eq, ← hw_eq]
    conv_lhs => rw [← hy_ch, hz0_eq]
  have hex_sol : ∀ σ ∈ Ioo (-ε₁) ε₁, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      IsSolution5On v γ (Ici 0) ∧ γ 0 = γ_ss σ ∧
      MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅) ∧
      (∀ t ≥ 0, γ t ∈ γ_ss '' Ioo (-ε₁) ε₁) ∧
      Tendsto γ atTop (𝓝 (pVI05 v)) ∧
      ∀ t ≥ 0, ‖γ t - pVI05 v‖ ≤ C_exp * Real.exp (-β * t) * ‖γ 0 - pVI05 v‖ := by
    intro σ hσ
    have hσ_mem := hIoo_ball hσ
    have hφs : φ (sFun σ) = σ := (hε_sub hσ_mem).1.2
    have hz_lt : ‖z_ss σ‖ < δ_z0 := (hε_sub hσ_mem).2.1
    have hse4_le : ‖sFun σ • e4‖ ≤ ρ_dom := (hε_sub hσ_mem).2.2
    have hset := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
      hs hu hr₄.le hN hsmall hN0 hP hAP hρr.le
    have heq_vf : (fun (_ : ℝ) w ↦ A w + N w) = fun _ w ↦ bianchi4VF v w := by
      ext _ w i; simp [N]
    rw [heq_vf] at hset
    have hz_in : z_ss σ ∈ (fun w ↦ w + g w) '' (Set.range P ∩ closedBall 0 ρ_LP) :=
      ⟨sFun σ • e4, ⟨⟨sFun σ • e4, strongStableProj4_smul_eigenvector4 hv12 _⟩,
        mem_closedBall_zero_iff.mpr (hse4_le.trans (min_le_left _ _))⟩, rfl⟩
    obtain ⟨⟨z, hz_ode, hz0, hz_maps⟩, _⟩ := hset.symm.subset hz_in
    have hz_retract : IsIntegralCurveOn z (fun _ w ↦ A w + (N ∘ TauCeti.radialRetraction r₄) w)
        (Ici 0) :=
      (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hz_maps).mp
        (heq_vf ▸ hz_ode)
    have hz_bd : ∀ t ≥ 0, ‖z t‖ ≤ C_LP * ‖z 0‖ := fun t ht ↦ by
      have h := ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded hs hu
        (hN.comp_radialRetraction hr₄.le) (by simp [bianchi4VF_zero hv12]) hP hAP
        (le_rfl : (0 : ℝ) ≤ 0)
        (by simpa [sub_zero] using (show 2 * (K : ℝ) * (((ε_N * 2 : ℝ≥0) : ℝ)) < α by
          exact_mod_cast hsmall))
        hz_retract (fun s hs' ↦ mem_closedBall_zero_iff.mp (hz_maps hs')) ht
      simpa [C_LP] using h
    have hz_Pz_bd : ∀ t ≥ 0, ‖P (z t)‖ ≤ ρ_dom := fun t ht ↦ by
      calc ‖P (z t)‖ ≤ ‖P‖ * ‖z t‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (C_LP * ‖z 0‖) := mul_le_mul_of_nonneg_left (hz_bd t ht) (norm_nonneg P)
        _ ≤ ‖P‖ * (C_LP * δ_z0) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hz0 ▸ hz_lt.le) hC_LP) (norm_nonneg P)
        _ ≤ (‖P‖ + 1) * ((C_LP + 1) * (ρ_dom / ((‖P‖ + 1) * (C_LP + 1)))) :=
            mul_le_mul (by linarith) (mul_le_mul (by linarith)
              ((min_le_right _ _).trans (min_le_right _ _)) hδ_z0.le (by positivity))
              (mul_nonneg hC_LP hδ_z0.le) (by positivity)
        _ = ρ_dom := by field_simp
    have hz_graph : ∀ t ≥ 0, ∃ s : ℝ, ‖s • e4‖ ≤ ρ_dom ∧ z t = s • e4 + g (s • e4) := by
      intro t ht
      let z_sh : ℝ → EuclideanSpace ℝ (Fin 4) := fun τ ↦ z (τ + t)
      have hz_sh_ode : IsIntegralCurveOn z_sh (fun _ w ↦ bianchi4VF v w) (Ici 0) :=
        (hz_ode.comp_add t).mono fun τ hτ ↦ by
          rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, mem_Ici]
          linarith [mem_Ici.mp hτ]
      have hz_sh_maps : MapsTo z_sh (Ici 0) (closedBall 0 r₄) := fun τ hτ ↦
        hz_maps (mem_Ici.mpr (by linarith [mem_Ici.mp hτ]))
      have hzt_in : z t ∈ (fun w ↦ w + g w) '' (Set.range P ∩ closedBall 0 ρ_LP) := by
        rw [← hset]
        exact ⟨⟨z_sh, hz_sh_ode, by simp [z_sh], hz_sh_maps⟩,
          (hz_Pz_bd t ht).trans (min_le_left _ _)⟩
      obtain ⟨w, ⟨hw_rng, _⟩, hw_eq⟩ := hzt_in
      obtain ⟨s, rfl⟩ := (mem_range_strongStableProj4_iff hv12 w).mp hw_rng
      have hPs : P (z t) = s • e4 := by
        rw [← hw_eq, map_add, hPg, add_zero, strongStableProj4_smul_eigenvector4 hv12]
      exact ⟨s, hPs ▸ hz_Pz_bd t ht, hw_eq.symm⟩
    have hu_sq : ∀ t ≥ 0, z t 1 ^ 2 ≤ z 0 1 ^ 2 := fun t ht ↦ by
      refine sq_le_of_hasDerivWithinAt_close (u' := fun τ ↦ bianchi4VF v (z τ) 1) (c := 1 / v)
        (div_pos zero_lt_one hvpos)
        (fun τ hτ ↦ (hasDerivWithinAt_euclidean_iff.mp (hz_ode τ hτ)) 1) (fun τ hτ ↦ ?_) ht
      obtain ⟨s, hs_bd, hzt_eq⟩ := hz_graph τ hτ
      have hg_bd1 : ‖g (s • e4)‖ ≤
          1 / (8 * v * (‖A‖ + 3 / v + 1) * (‖e4‖ + 1)) * ‖s • e4‖ :=
        hδ_g_sub (mem_ball_zero_iff.mpr (hs_bd.trans_lt (lt_of_le_of_lt
          ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ_g))))
      have he4_1 : e4 1 = 1 := by simp [e4, strongStableEigenvector4_apply]
      have hAs1 : (A (s • e4)) 1 = (-3 / v) * s := by
        rw [map_smul, bianchi4DF_strongStableEigenvector4 hv12]
        simp [strongStableEigenvector4_apply]; ring
      exact strongStable_coord1_diff_le hvpos he4_1 hAs1 hzt_eq (hV_lin (z τ) (hz_maps hτ)) hg_bd1
    let γ : ℝ → EuclideanSpace ℝ (Fin 5) := chartTo5 v ∘ z
    have hγ_sol : IsSolution5On v γ (Ici 0) :=
      isSolution5On_comp_chartTo5 hz_ode fun t ht ↦ hrad_r₄ (z t) (hz_maps ht)
    have hγ0 : γ 0 = γ_ss σ := by simp [γ, γ_ss, hz0]
    have hγ_in_curve : ∀ t ≥ 0, γ t ∈ γ_ss '' Ioo (-ε₁) ε₁ := fun t ht ↦ by
      obtain ⟨s, hs_bd, hzt_eq⟩ := hz_graph t ht
      have hs_ball : s ∈ ball (0 : ℝ) η_s := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        have hnorm : |s| * ‖e4‖ = ‖s • e4‖ := by rw [norm_smul, Real.norm_eq_abs]
        have hle : |s| * ‖e4‖ ≤ η_s * ‖e4‖ / 2 :=
          hnorm ▸ hs_bd.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hlt : |s| * ‖e4‖ < η_s * ‖e4‖ := by linarith only [hle, mul_pos hη_s he4_pos]
        exact lt_of_mul_lt_mul_right hlt he4_pos.le
      have hzt1 : z t 1 = φ s := by rw [hzt_eq]
      have hsFun_eq : sFun (z t 1) = s := by rw [hzt1]; exact hη_s_sub hs_ball
      have hzt1_mem : z t 1 ∈ Ioo (-ε₁) ε₁ := by
        have hsq : z t 1 ^ 2 ≤ σ ^ 2 := by
          have hz01 : z 0 1 = σ := by rw [hz0]; exact hφs
          simpa [hz01] using hu_sq t ht
        exact abs_lt.mp ((sq_le_sq.mp hsq).trans_lt (abs_lt.mpr hσ))
      refine ⟨z t 1, hzt1_mem, ?_⟩
      dsimp only [γ, Function.comp_apply, γ_ss, z_ss]
      rw [hsFun_eq, hzt_eq]
    have hγ_maps : MapsTo γ (Ici 0) (closedBall (pVI05 v) r₅) := fun t ht ↦ by
      rw [mem_closedBall_iff_norm]
      have hL1 : 0 ≤ L_ch + 1 := add_nonneg hL_ch.le zero_le_one
      have hC1 : 0 ≤ C_LP + 1 := add_nonneg hC_LP zero_le_one
      calc ‖γ t - pVI05 v‖ = ‖chartTo5 v (z t) - pVI05 v‖ := rfl
        _ ≤ L_ch * ‖z t‖ := hchart_bd (z t) (hz_maps ht)
        _ ≤ L_ch * (C_LP * ‖z 0‖) := mul_le_mul_of_nonneg_left (hz_bd t ht) hL_ch.le
        _ ≤ L_ch * (C_LP * δ_z0) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hz0 ▸ hz_lt.le) hC_LP) hL_ch.le
        _ ≤ (L_ch + 1) * ((C_LP + 1) * (r₅ / ((L_ch + 1) * (C_LP + 1)))) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one)
              (mul_le_mul (le_add_of_nonneg_right zero_le_one)
                ((min_le_right _ _).trans (min_le_left _ _)) hδ_z0.le hC1)
              (mul_nonneg hC_LP hδ_z0.le) hL1
        _ = r₅ := by
            have hneL : L_ch + 1 ≠ 0 := (add_pos hL_ch zero_lt_one).ne'
            have hneC : C_LP + 1 ≠ 0 := (add_pos_of_nonneg_of_pos hC_LP zero_lt_one).ne'
            field_simp [hneL, hneC]
    obtain ⟨hlim, hdec⟩ := hC_decay γ hγ_sol hγ_maps
    exact ⟨γ, hγ_sol, hγ0, hγ_maps, hγ_in_curve, hlim, hdec⟩
  refine ⟨r₅, hr₅_pos, ρ₅, hρ₅, ε₁, hε₁, C_tay, hC_tay, β, hβ, C_exp, hC_exp, γ_ss, hγ_ss0,
    hγ_ss_deriv, hγ_cdOn.mono (fun σ hσ ↦ (hε_sub (hIoo_ball hσ)).1.1), ?_, hex_sol, hchar, ?_,
    hC_decay⟩
  · intro σ hσ
    have hσ_mem := hIoo_ball hσ
    have hσ_tay : σ ∈ Ioo (-δ_tay) δ_tay :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hσ.1,
        lt_of_lt_of_le hσ.2 (min_le_right _ _)⟩
    have h1 : γ_ss σ 1 = σ := by
      simp only [γ_ss, chartTo5_apply, Matrix.cons_val]; exact (hε_sub hσ_mem).1.2
    have hrad_pos : 0 < rad4 v (z_ss σ) :=
      hrad_r₄ (z_ss σ) (mem_closedBall_zero_iff.mpr
        ((hε_sub hσ_mem).2.1.le.trans (min_le_left _ _)))
    refine ⟨h1, constraint5_chartTo5 hrad_pos.le, ?_⟩
    simpa [hγ_ss0] using h_tay σ hσ_tay
  · ext y
    refine ⟨fun ⟨hy_ball, hcon, hγ⟩ ↦ ⟨?_, hy_ball⟩, fun ⟨⟨σ, hσ, hy_eq⟩, hy_ball⟩ ↦ ?_⟩
    · obtain ⟨hy1, hy_eq⟩ := hchar y hy_ball hcon hγ
      exact ⟨y 1, hy1, hy_eq.symm⟩
    · refine ⟨hy_ball, ?_, ?_⟩
      · rw [← hy_eq]
        exact constraint5_chartTo5 (hrad_r₄ (z_ss σ) (mem_closedBall_zero_iff.mpr
          ((hε_sub (hIoo_ball hσ)).2.1.le.trans (min_le_left _ _)))).le
      · obtain ⟨γ, hγ, hy0, hmaps, _⟩ := hex_sol σ hσ
        exact ⟨γ, hγ, hy0.trans hy_eq, hmaps⟩

/-- Coordinate-wise `O(Σ₋²)` expansions `(2.20a–d)` on the 1D strong-stable manifold
`W^{ss}(p_{VI₀})`. -/
theorem strongStableManifold_pVI05_expansions {v : ℝ}
    {ε C : ℝ} {γ_ss : ℝ → EuclideanSpace ℝ (Fin 5)}
    (h_exp : ∀ σ ∈ Ioo (-ε) ε,
      γ_ss σ 1 = σ ∧
      ‖γ_ss σ - (pVI05 v + σ • strongStableEigenvector5 v)‖ ≤ C * σ ^ 2) :
    ∀ σ ∈ Ioo (-ε) ε,
      |γ_ss σ 0 - (-1 / (2 * v))| ≤ C * σ ^ 2 ∧
      γ_ss σ 1 = σ ∧
      |γ_ss σ 2 - (8 * v ^ 2 + 1) / Real.sqrt (3 * (4 * v ^ 2 - 1)) * σ| ≤ C * σ ^ 2 ∧
      |γ_ss σ 3 - (Real.sqrt (4 * v ^ 2 - 1) / (4 * v) +
        Real.sqrt (3 * (4 * v ^ 2 - 1)) / 6 * σ)| ≤ C * σ ^ 2 ∧
      |γ_ss σ 4 - (-Real.sqrt (4 * v ^ 2 - 1) / (4 * v) +
        Real.sqrt (3 * (4 * v ^ 2 - 1)) / 6 * σ)| ≤ C * σ ^ 2 := by
  intro σ hσ
  obtain ⟨h1, hbd⟩ := h_exp σ hσ
  have hsq : Real.sqrt (3 * (4 * v ^ 2 - 1)) = Real.sqrt 3 * rVI0 v := by
    rw [Real.sqrt_mul (by norm_num), rVI0_def]
  have hc : ∀ i : Fin 5,
      |γ_ss σ i - (pVI05 v i + σ * strongStableEigenvector5 v i)| ≤ C * σ ^ 2 := fun i ↦ by
    simpa [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (PiLp.norm_apply_le (γ_ss σ - (pVI05 v + σ • strongStableEigenvector5 v)) i).trans hbd
  refine ⟨?_, h1, ?_, ?_, ?_⟩
  · simpa [pVI05_apply, strongStableEigenvector5_apply, Matrix.cons_val] using hc 0
  · simpa [pVI05_apply, strongStableEigenvector5_apply, Matrix.cons_val, hsq, mul_comm σ] using
      hc 2
  · simpa [pVI05_apply, strongStableEigenvector5_apply, Matrix.cons_val, hsq, rVI0_def,
      mul_comm σ] using hc 3
  · simpa [pVI05_apply, strongStableEigenvector5_apply, Matrix.cons_val, hsq, rVI0_def,
      mul_comm σ] using hc 4

end StrongStableManifold

end Papers.arxiv_2603_13104
