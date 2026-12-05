module

/- Source paper provenance (adapted work):
Krzysztof Piejko, Janusz Sokół, and Katarzyna Trąbka-Więcław,
"Hadamard product of convex functions and Jackson operator", arXiv:2605.18412 (2026-05-18),
https://arxiv.org/abs/2605.18412. Dedicated to the public domain under Creative Commons CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/; legalcode:
https://creativecommons.org/publicdomain/zero/1.0/legalcode), provided without warranties
(CC0 1.0 Section 4(b)). Modifications: AI-generated Lean 4 formalization adapted from the source
preprint; no endorsement by the original authors is implied. See Papers/arxiv-2605.18412/README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Möbius Subordination, Sakaguchi–Libera Ratio Lemma, and Logarithmic Hadamard Derivatives

Analytic ingredients on `Metric.ball (0 : ℂ) 1` used in Theorems 3.6 (`\label{t25}`) and 3.7
(`\label{t26}`) of Piejko, Sokół, and Trąbka-Więcław (`arXiv:2605.18412`):

1. **Möbius subordination and disc distortion for `z ↦ (1 - q z) / (1 - z)`**:
   Lindelöf subordination of analytic `g` (`g 0 = 1`, `β < (g z).re`) to
   `z ↦ (1 + (1 - 2 * β) * z) / (1 - z)` and `z ↦ (1 - q * z) / (1 - z)` (`β = (1 + q) / 2`),
   with sharp real-part and modulus bounds on `‖w‖ ≤ r < 1` for `q ∈ [0, 1)`.
2. **Sakaguchi–Libera derivative-ratio lemma and logarithmic Hadamard derivative**:
   Jack's-lemma proof that `α < (deriv N z / deriv D z).re` (`N 0 = 0`,
   `D ∈ Complex.IsStarlikeOfOrder 0`) implies `α < (dslope N 0 z / dslope D 0 z).re` and
   `α < (N z / D z).re` (`z ≠ 0`), convexity of `z ↦ Complex.log ((1 - z)⁻¹)`, and
   `deriv (Complex.hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹)) g) z = dslope g 0 z`.

## Main declarations

- Möbius subordination & distortion: `isSubordinate_one_add_mul_div_one_sub`,
  `isSubordinate_one_sub_mul_div_one_sub`, `re_one_sub_mul_div_one_sub_bounds`,
  `norm_one_sub_mul_div_one_sub_bounds`.
- Sakaguchi–Libera & logarithmic Hadamard derivative: `re_dslope_div_gt_of_re_deriv_div_gt`,
  `re_div_gt_of_re_deriv_div_gt`, `log_inv_one_sub_eq_neg_log`,
  `isConvexAnalytic_log_inv_one_sub`, `deriv_hadamardProd_log_inv_one_sub`,
  `deriv_hadamardProd_log_inv_one_sub_right`.

## Source correspondence

In `KTW1325.tex`:
- `\label{2t25}`, `\label{1t25}`, `\label{3t25}` (in Theorem 3.6, `\label{t25}`, lines 572–593):
  `isSubordinate_one_add_mul_div_one_sub`, `isSubordinate_one_sub_mul_div_one_sub`,
  `re_one_sub_mul_div_one_sub_bounds`, `norm_one_sub_mul_div_one_sub_bounds`.
- `\label{2t26}` and logarithmic convolution in Theorem 3.7 (`\label{t26}`, lines 611–636):
  `re_dslope_div_gt_of_re_deriv_div_gt`, `re_div_gt_of_re_deriv_div_gt`,
  `log_inv_one_sub_eq_neg_log`, `isConvexAnalytic_log_inv_one_sub`,
  `deriv_hadamardProd_log_inv_one_sub`, `deriv_hadamardProd_log_inv_one_sub_right`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2605_18412

/-! ### 1. Möbius subordination and distortion for `z ↦ (1 - q z) / (1 - z)` -/

section MoebiusSubordination

/-- If `g` is holomorphic on `Metric.ball (0 : ℂ) 1` with `g 0 = 1` and `β < (g z).re` (`β < 1`)
throughout `Metric.ball (0 : ℂ) 1`, then `g` is Lindelöf subordinate to
`z ↦ (1 + (1 - 2 * β) * z) / (1 - z)`. -/
theorem isSubordinate_one_add_mul_div_one_sub {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1) {β : ℝ} (hβ : β < 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, β < (g z).re) :
    IsSubordinate g (fun z ↦ (1 + ((1 - 2 * β : ℝ) : ℂ) * z) / (1 - z)) := by
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ
  have h1β_c : ((1 - β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1β_pos.ne'
  let p : ℂ → ℂ := fun z ↦ (g z - (β : ℂ)) / ((1 - β : ℝ) : ℂ)
  have hp : IsNormalizedCaratheodory p := by
    rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
    refine ⟨⟨(hg.sub (differentiableOn_const _)).div_const _, fun z hz ↦ ?_⟩, ?_⟩
    · dsimp only [p]; rw [div_ofReal_re, sub_re, ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hre z hz).le) h1β_pos.le
    · dsimp only [p]
      rw [hg0, show (1 : ℂ) - (β : ℂ) = ((1 - β : ℝ) : ℂ) by push_cast; ring, div_self h1β_c]
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  let ω : ℂ → ℂ := cayleySchwarzMap p
  have hω_maps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
    mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))
  rw [isSubordinate_iff]
  refine ⟨ω, isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩, fun z hz ↦ ?_⟩
  have h1ω := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω_maps hz))).ne_zero
  have hpeq := hp_eq z hz
  dsimp only [p, Function.comp_apply] at hpeq ⊢
  have hgz : g z = (β : ℂ) + ((1 - β : ℝ) : ℂ) * ((1 + ω z) / (1 - ω z)) := by
    linear_combination (div_eq_iff h1β_c).mp hpeq
  rw [hgz]; field_simp [h1ω]; push_cast; ring

/-- Specialization of `isSubordinate_one_add_mul_div_one_sub` to `β = (1 + q) / 2` (`q < 1`): if `g`
is holomorphic on `Metric.ball (0 : ℂ) 1` with `g 0 = 1` and `(1 + q) / 2 < (g z).re`, then `g` is
subordinate to `z ↦ (1 - q * z) / (1 - z)`. -/
theorem isSubordinate_one_sub_mul_div_one_sub {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1) {q : ℝ} (hq : q < 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + q) / 2 < (g z).re) :
    IsSubordinate g (fun z ↦ (1 - (q : ℂ) * z) / (1 - z)) :=
  (isSubordinate_one_add_mul_div_one_sub hg hg0 (β := (1 + q) / 2) (by linarith)
    hre).congr_right fun _ _ ↦ by dsimp only; push_cast; ring

private lemma one_sub_mul_div_one_sub_eq {q : ℝ} {w : ℂ} (hw1 : 1 - w ≠ 0) :
    (1 - (q : ℂ) * w) / (1 - w) = (q : ℂ) + ((1 - q : ℝ) : ℂ) * (1 - w)⁻¹ := by
  field_simp [hw1]; push_cast; ring

private lemma norm_one_sub_mul_div_one_sub_le {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {r : ℝ}
    (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖(1 - (q : ℂ) * w) / (1 - w)‖ ≤ (1 - q * r) / (1 - r) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1w_ge : 1 - r ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at h; linarith
  have hw1 : 1 - w ≠ 0 := norm_pos_iff.mp (h1r_pos.trans_le h1w_ge)
  rw [one_sub_mul_div_one_sub_eq hw1]
  have htri := norm_add_le (q : ℂ) (((1 - q : ℝ) : ℂ) * (1 - w)⁻¹)
  rw [norm_real, Real.norm_of_nonneg hq.1, norm_mul, norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hq.2.le), norm_inv, ← div_eq_mul_inv] at htri
  refine htri.trans ((add_le_add_right
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hq.2.le) h1r_pos h1w_ge) q).trans_eq ?_)
  field_simp [h1r_pos.ne']; ring

/-- Sharp real-part distortion bounds for `w ↦ (1 - q * w) / (1 - w)` on `‖w‖ ≤ r` for
`q ∈ Set.Ico 0 1` and `0 ≤ r < 1`. -/
theorem re_one_sub_mul_div_one_sub_bounds {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    (1 + q * r) / (1 + r) ≤ ((1 - (q : ℂ) * w) / (1 - w)).re ∧
      ((1 - (q : ℂ) * w) / (1 - w)).re ≤ (1 - q * r) / (1 - r) := by
  have h1r_add : 0 < 1 + r := by linarith [hr0]
  have hw_lt1 : ‖w‖ < 1 := hw.trans_lt hr1
  have hw1 := (isUnit_one_sub_of_norm_lt_one hw_lt1).ne_zero
  refine ⟨?_, (Complex.re_le_norm _).trans (norm_one_sub_mul_div_one_sub_le hq hr1 hw)⟩
  rw [one_sub_mul_div_one_sub_eq hw1, add_re, ofReal_re, re_ofReal_mul]
  have hinv_ge : (1 + r)⁻¹ ≤ ((1 - w)⁻¹).re :=
    (inv_anti₀ (by linarith [norm_nonneg w]) (by linarith)).trans
      (re_inv_one_sub_ge_inv_one_add_norm (mem_closedBall_zero_iff.mpr hw_lt1.le)
        fun h ↦ by simp [h] at hw_lt1)
  refine (le_of_eq ?_).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hinv_ge (sub_nonneg.mpr hq.2.le)) q)
  field_simp [h1r_add.ne']; ring

/-- Sharp modulus distortion bounds for `w ↦ (1 - q * w) / (1 - w)` on `‖w‖ ≤ r` for
`q ∈ Set.Ico 0 1` and `0 ≤ r < 1`. -/
theorem norm_one_sub_mul_div_one_sub_bounds {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    (1 + q * r) / (1 + r) ≤ ‖(1 - (q : ℂ) * w) / (1 - w)‖ ∧
      ‖(1 - (q : ℂ) * w) / (1 - w)‖ ≤ (1 - q * r) / (1 - r) :=
  ⟨(re_one_sub_mul_div_one_sub_bounds hq hr0 hr1 hw).1.trans (Complex.re_le_norm _),
    norm_one_sub_mul_div_one_sub_le hq hr1 hw⟩

end MoebiusSubordination

/-! ### 2. Sakaguchi–Libera lemma and logarithmic Hadamard derivative -/

section SakaguchiLiberaAndLogHadamard

private lemma exists_boundary_re_eq_and_ball_ne {p : ℂ → ℂ} {α : ℝ}
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : α < (p 0).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hle : (p z).re ≤ α) :
    ∃ (z₀ : ℂ) (r R : ℝ), 0 < r ∧ r < R ∧ R < 1 ∧ ‖z₀‖ = r ∧ (p z₀).re = α ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) r, α ≤ (p w).re) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) R, p u ≠ 2 * (α : ℂ) - starRingEnd ℂ (p 0) := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let S : Set ℂ := {w ∈ Metric.closedBall (0 : ℂ) ‖z‖ | (p w).re ≤ α}
  have hp_cont_z := Complex.continuous_re.comp_continuousOn
    (hp_diff.mono (Metric.closedBall_subset_ball hz_norm)).continuousOn
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : ℂ) ‖z‖).of_isClosed_subset
    (hp_cont_z.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) fun _ hw ↦ hw.1
  obtain ⟨z₀, hz₀_S, hz₀_min⟩ := hS_compact.exists_isMinOn
    ⟨z, mem_closedBall_zero_iff.mpr le_rfl, hle⟩ continuous_norm.continuousOn
  let r : ℝ := ‖z₀‖
  have hr_pos : 0 < r := by
    by_contra h0
    have hz₀0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg z₀))
    have h1 := hz₀_S.2; rw [hz₀0] at h1; linarith [hp0]
  have hr_lt : r < 1 := (mem_closedBall_zero_iff.mp hz₀_S.1).trans_lt hz_norm
  have hball_gt : ∀ w ∈ Metric.ball (0 : ℂ) r, α < (p w).re := fun w hw ↦ by
    have hw_lt := mem_ball_zero_iff.mp hw
    by_contra hle'; push Not at hle'
    have hmin : r ≤ ‖w‖ := hz₀_min
      ⟨mem_closedBall_zero_iff.mpr (hw_lt.le.trans (mem_closedBall_zero_iff.mp hz₀_S.1)), hle'⟩
    linarith
  have hclosed_ge : ∀ w ∈ Metric.closedBall (0 : ℂ) r, α ≤ (p w).re := fun w hw ↦ by
    have hcont := Complex.continuous_re.comp_continuousOn
      (hp_diff.mono (Metric.closedBall_subset_ball hr_lt)).continuousOn
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      ((closure_ball (0 : ℂ) hr_pos.ne').symm ▸ hw)
    exact ge_of_tendsto
      ((hcont w hw).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_mem n))))
      (Eventually.of_forall fun n ↦ (hball_gt (u n) (hu_mem n)).le)
  have hpz₀_re : (p z₀).re = α :=
    le_antisymm hz₀_S.2 (hclosed_ge z₀ (mem_closedBall_zero_iff.mpr le_rfl))
  let q : ℂ := 2 * (α : ℂ) - starRingEnd ℂ (p 0)
  have hex_R : ∃ R, r < R ∧ R < 1 ∧ ∀ u ∈ Metric.ball (0 : ℂ) R, p u ≠ q := by
    by_contra hno; push Not at hno
    let Rn : ℕ → ℝ := fun n ↦ r + (1 - r) / ((n : ℝ) + 2)
    have hRn : ∀ n, r < Rn n ∧ Rn n ≤ (1 + r) / 2 := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 < (1 - r) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
      have hle_div := div_le_div_of_nonneg_left (by linarith : 0 ≤ 1 - r) two_pos hn
      exact ⟨by dsimp [Rn]; linarith, by dsimp [Rn]; linarith⟩
    choose un hun_mem hp_eq using fun n ↦ hno (Rn n) (hRn n).1 (by linarith [(hRn n).2])
    have hun_cb : ∀ n, un n ∈ Metric.closedBall (0 : ℂ) ((1 + r) / 2) := fun n ↦
      mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp (hun_mem n)).le.trans (hRn n).2)
    obtain ⟨ustar, hustar_cb, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) ((1 + r) / 2)).tendsto_subseq hun_cb
    have hRn_tend : Tendsto Rn atTop (𝓝 r) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 := (tendsto_const_nhds (x := 1 - r)).mul hinv; rw [mul_zero] at h0
      have hadd := (tendsto_const_nhds (x := r)).add h0; rw [add_zero] at hadd
      exact hadd.congr fun n ↦ by dsimp [Rn]; rw [div_eq_mul_inv]
    have hustar_r : ustar ∈ Metric.closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr <|
      le_of_tendsto_of_tendsto ((continuous_norm.tendsto ustar).comp hφ_lim)
        (hRn_tend.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun k ↦ (mem_ball_zero_iff.mp (hun_mem (φ k))).le)
    have hustar_B : ustar ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball (by linarith) hustar_cb
    have hp_ustar : p ustar = q := tendsto_nhds_unique
      ((hp_diff.differentiableAt (isOpen_ball.mem_nhds hustar_B)).continuousAt.tendsto.comp hφ_lim)
      (tendsto_const_nhds.congr fun k ↦ (hp_eq (φ k)).symm)
    have hre_ge := hclosed_ge ustar hustar_r
    rw [hp_ustar, show q.re = 2 * α - (p 0).re by simp [q]] at hre_ge; linarith
  obtain ⟨R, hrR, hR1, hp_ne_q⟩ := hex_R
  exact ⟨z₀, r, R, hr_pos, hrR, hR1, rfl, hpz₀_re, hclosed_ge, hp_ne_q⟩

/-- **Sakaguchi–Libera derivative-ratio lemma (difference-quotient form).** If `N` is holomorphic
on `Metric.ball (0 : ℂ) 1` with `N 0 = 0`, `D ∈ Complex.IsStarlikeOfOrder 0`, and
`α < (deriv N z / deriv D z).re` throughout `Metric.ball (0 : ℂ) 1`, then
`α < (dslope N 0 z / dslope D 0 z).re` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_dslope_div_gt_of_re_deriv_div_gt {N D : ℂ → ℂ} {α : ℝ}
    (hN : DifferentiableOn ℂ N (Metric.ball 0 1)) (hN0 : N 0 = 0)
    (hD : IsStarlikeOfOrder 0 D)
    (hgt : ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv N z / deriv D z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    α < (dslope N 0 z / dslope D 0 z).re := by
  by_contra hle; push Not at hle
  obtain ⟨hD_norm, hD_dslope_ne, hD_re⟩ := isStarlikeOfOrder_iff.mp hD
  obtain ⟨hD_diff, hD0, _⟩ := isNormalizedHolomorphicOn_iff.mp hD_norm
  let p : ℂ → ℂ := fun w ↦ dslope N 0 w / dslope D 0 w
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    ((_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hN).div
      ((_root_.Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hD_diff) hD_dslope_ne
  let p₀ : ℂ := p 0
  have hp₀_gt : α < p₀.re := (show p₀ = deriv N 0 / deriv D 0 by simp [p₀, p, dslope_same]) ▸
    hgt 0 (mem_ball_self one_pos)
  obtain ⟨z₀, r, R, hr_pos, hrR, hR1, hz₀_r, hpz₀_re, hclosed_ge, hp_ne_q⟩ :=
    exists_boundary_re_eq_and_ball_ne hp_diff hp₀_gt hz hle
  let q : ℂ := 2 * (α : ℂ) - starRingEnd ℂ p₀
  have hnsq_diff : ∀ v : ℂ,
      normSq (v - q) - normSq (v - p₀) = 4 * (p₀.re - α) * (v.re - α) := fun v ↦ by
    simp only [q, normSq_apply, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
      mul_zero, sub_zero, conj_re, sub_im, mul_im, conj_im]; ring
  let ω : ℂ → ℂ := fun u ↦ (p u - p₀) / (p u - q)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
    ((hp_diff.mono (Metric.ball_subset_ball hR1.le)).sub (differentiableOn_const p₀)).div
      ((hp_diff.mono (Metric.ball_subset_ball hR1.le)).sub (differentiableOn_const q))
      fun u hu ↦ sub_ne_zero.mpr (hp_ne_q u hu)
  have hω_le_one : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖ω w‖ ≤ 1 := fun w hw ↦ by
    have hnq := sub_ne_zero.mpr (hp_ne_q w (Metric.closedBall_subset_ball hrR hw))
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← normSq_eq_norm_sq, map_div₀,
      div_le_one (normSq_pos.mpr hnq)]
    nlinarith [hnsq_diff (p w), hclosed_ge w hw, hp₀_gt]
  have hz₀_R : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz₀_r]; exact hrR
  have hpz₀_ne_q : p z₀ - q ≠ 0 := sub_ne_zero.mpr (hp_ne_q z₀ hz₀_R)
  have hωz₀_norm : ‖ω z₀‖ = 1 := by
    have hd := hnsq_diff (p z₀); rw [hpz₀_re, sub_self, mul_zero] at hd
    have hnsq_one : normSq (ω z₀) = 1 := by
      dsimp only [ω]; rw [map_div₀, ← sub_eq_zero.mp hd, div_self (normSq_pos.mpr hpz₀_ne_q).ne']
    rw [normSq_eq_norm_sq] at hnsq_one; nlinarith [norm_nonneg (ω z₀)]
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨k, hk1, hk_eq⟩ := jacks_lemma hr_pos hrR hω_diff (by simp [ω, p₀]) hz₀_r
    (fun w hw ↦ (hω_le_one w hw).trans_eq hωz₀_norm.symm) hωz₀_ne
  have hz₀_ball := Metric.ball_subset_ball hR1.le hz₀_R
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_r ▸ hr_pos)
  have hpz₀_ne_p₀ : p z₀ - p₀ ≠ 0 := fun h0 ↦ hωz₀_ne (by simp [ω, h0])
  have hd_ω : deriv ω z₀ = deriv p z₀ * (p₀ - q) / (p z₀ - q) ^ 2 := by
    have hp_at := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
    dsimp only [ω]
    rw [((hp_at.sub_const p₀).fun_div (hp_at.sub_const q) hpz₀_ne_q).deriv]; congr 1; ring
  let c : ℝ := p₀.re - α; have hc_pos : 0 < c := sub_pos.mpr hp₀_gt
  let s : ℝ := normSq (p z₀ - p₀); have hs_pos : 0 < s := normSq_pos.mpr hpz₀_ne_p₀
  have hp₀_sub_q : p₀ - q = 2 * (c : ℂ) := Complex.ext (by simp [q, c]; ring) (by simp [q, c])
  have hprod_denom : (p z₀ - p₀) * (p z₀ - q) = -(s : ℂ) := by
    have hconj : p z₀ - q = -starRingEnd ℂ (p z₀ - p₀) := Complex.ext
      (by simp only [q, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
            sub_zero, conj_re, neg_re, hpz₀_re]; ring)
      (by simp only [q, sub_im, mul_im, re_ofNat, ofReal_im, mul_zero, im_ofNat, ofReal_re,
            sub_neg_eq_add, neg_im, conj_im]; ring)
    rw [hconj, mul_neg, mul_conj]
  let m : ℝ := k * s / (2 * c)
  have hm_pos : 0 < m := div_pos (mul_pos (by linarith) hs_pos) (by linarith)
  have hz₀_dp : z₀ * deriv p z₀ = -(m : ℂ) := by
    have hquot : z₀ * deriv ω z₀ / ω z₀ =
        z₀ * deriv p z₀ * (p₀ - q) / ((p z₀ - p₀) * (p z₀ - q)) := by
      dsimp only [ω]; rw [hd_ω]; field_simp [hpz₀_ne_p₀, hpz₀_ne_q]
    rw [hquot, hp₀_sub_q, hprod_denom] at hk_eq
    have hc_c : (2 : ℂ) * (c : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hc_pos.ne')
    have hmul := (div_eq_iff (neg_ne_zero.mpr (ofReal_ne_zero.mpr hs_pos.ne'))).mp hk_eq
    dsimp only [m]
    rw [ofReal_div, ofReal_mul, ofReal_mul, ofReal_ofNat, ← neg_div, eq_div_iff hc_c]
    linear_combination hmul
  have hND_eq : EqOn N (fun w ↦ p w * D w) (Metric.ball 0 1) := fun w hw ↦ by
    have hsN := sub_smul_dslope N 0 w; rw [sub_zero, smul_eq_mul, hN0, sub_zero] at hsN
    have hsD := sub_smul_dslope D 0 w; rw [sub_zero, smul_eq_mul, hD0, sub_zero] at hsD
    dsimp only [p]; rw [← hsN, ← hsD]; have hdD_ne := hD_dslope_ne w hw; field_simp [hdD_ne]
  have hdN_z₀ : deriv N z₀ = deriv p z₀ * D z₀ + p z₀ * deriv D z₀ := by
    rw [(hND_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀_ball)).deriv_eq,
      (((hp_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt).fun_mul
        ((hD_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt)).deriv]
  have hdD_z₀_ne := hD.deriv_ne_zero le_rfl hz₀_ball
  have hDz₀_ne : D z₀ ≠ 0 := fun h0 ↦ hD_dslope_ne z₀ hz₀_ball <| by
    rw [dslope_of_ne _ hz₀_ne, slope_def_field, h0, hD0, sub_self, zero_div]
  have hlogD := (hD.isSchlicht le_rfl).logDerivNormalized_eq_mul_deriv_div hz₀_ball hz₀_ne
  have hlogD_ne : logDerivNormalized D z₀ ≠ 0 := fun h0 ↦ (hD_re z₀ hz₀_ball).ne' (by simp [h0])
  have hratio : deriv N z₀ / deriv D z₀ = p z₀ - (m : ℂ) * (logDerivNormalized D z₀)⁻¹ := by
    rw [hdN_z₀, hlogD, inv_div, sub_eq_add_neg, ← neg_mul, ← hz₀_dp]
    field_simp [hz₀_ne, hdD_z₀_ne, hDz₀_ne]; ring
  have hinv_re_pos : 0 < ((logDerivNormalized D z₀)⁻¹).re :=
    inv_re _ ▸ div_pos (hD_re z₀ hz₀_ball) (normSq_pos.mpr hlogD_ne)
  have hre_lt : (deriv N z₀ / deriv D z₀).re < α := by
    rw [hratio, sub_re, hpz₀_re, re_ofReal_mul]; linarith [mul_pos hm_pos hinv_re_pos]
  linarith [hgt z₀ hz₀_ball]

/-- **Sakaguchi–Libera derivative-ratio lemma (pointwise quotient form).** Under the hypotheses of
`re_dslope_div_gt_of_re_deriv_div_gt`, every nonzero `z ∈ Metric.ball (0 : ℂ) 1` satisfies
`α < (N z / D z).re`. -/
theorem re_div_gt_of_re_deriv_div_gt {N D : ℂ → ℂ} {α : ℝ}
    (hN : DifferentiableOn ℂ N (Metric.ball 0 1)) (hN0 : N 0 = 0)
    (hD : IsStarlikeOfOrder 0 D)
    (hgt : ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv N z / deriv D z).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    α < (N z / D z).re := by
  have h := re_dslope_div_gt_of_re_deriv_div_gt hN hN0 hD hgt hz
  have hD0 : D 0 = 0 := (isNormalizedHolomorphicOn_iff.mp (isStarlikeOfOrder_iff.mp hD).1).2.1
  rwa [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, hN0, hD0,
    sub_zero, sub_zero, sub_zero, div_div_div_cancel_right₀ hz0] at h

/-- On `Metric.ball (0 : ℂ) 1`, the principal logarithm satisfies
`Complex.log ((1 - z)⁻¹) = -Complex.log (1 - z)`. -/
theorem log_inv_one_sub_eq_neg_log {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.log ((1 - z)⁻¹) = -Complex.log (1 - z) :=
  Complex.log_inv (1 - z) fun hpi ↦ by
    have hre_neg := (Complex.arg_eq_pi_iff.mp hpi).1
    rw [sub_re, one_re] at hre_neg; linarith [Complex.re_le_norm z, mem_ball_zero_iff.mp hz]

/-- The logarithmic map `z ↦ Complex.log ((1 - z)⁻¹)` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_log_inv_one_sub :
    IsConvexAnalytic (fun z : ℂ ↦ Complex.log ((1 - z)⁻¹)) := by
  let L : ℂ → ℂ := fun z ↦ -Complex.log (1 - z)
  have hL_conv : IsConvexAnalytic L := by
    have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
    have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (1 - z)⁻¹ z :=
      fun z hz ↦ hasDerivAt_neg_log_one_sub (one_sub_mem_slitPlane_of_mem_ball hz)
    have hderiv1 : EqOn (deriv L) (fun z ↦ (1 - z)⁻¹) (Metric.ball 0 1) :=
      fun z hz ↦ (hd1 z hz).deriv
    have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv L) z = ((1 - z) ^ 2)⁻¹ := fun z hz ↦ by
      have hev : deriv L =ᶠ[𝓝 z] fun w ↦ (1 - w)⁻¹ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hderiv1
      have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      rw [hev.deriv_eq, (hlin.fun_inv (h1z_ne z hz)).deriv, neg_neg, one_div]
    rw [isConvexAnalytic_iff]
    refine ⟨isNormalizedAnalytic_iff.mpr
        ⟨fun z hz ↦ (hd1 z hz).differentiableAt.differentiableWithinAt, by simp [L],
          by rw [hderiv1 (mem_ball_self one_pos)]; simp⟩,
      fun z hz ↦ by rw [hderiv1 hz]; exact inv_ne_zero (h1z_ne z hz),
      fun z hz ↦ ?_⟩
    rw [hderiv1 hz, hd2 z hz, show 1 + z * ((1 - z) ^ 2)⁻¹ / (1 - z)⁻¹ = (1 - z)⁻¹ by
      have hne := h1z_ne z hz; field_simp [hne]; ring]
    linarith [one_half_lt_re_inv_one_sub hz]
  exact hL_conv.congr fun z hz ↦ (log_inv_one_sub_eq_neg_log hz).symm

private lemma hasSum_dslope_taylorCoeffZero_on_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero g (n + 1) * z ^ n) (dslope g 0 z) := by
  by_cases hz0 : z = 0
  · subst hz0
    simpa [dslope_same, taylorCoeffZero_one] using
      (hasSum_sum_of_ne_finset_zero (s := Finset.range 1)
        (f := fun n : ℕ ↦ taylorCoeffZero g (n + 1) * (0 : ℂ) ^ n) fun n hn ↦ by
          have hpos : n ≠ 0 := fun h ↦ by subst h; simp at hn
          simp [zero_pow hpos])
  · have h := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hg hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hg0, zero_mul, sub_zero] at h
    rw [dslope_of_ne _ hz0, slope_def_field, hg0, sub_zero, sub_zero]
    exact (h.div_const z).congr_fun fun n ↦ by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz0]

/-- Differentiating the Hadamard product of `w ↦ Complex.log ((1 - w)⁻¹)` with a holomorphic
function `g` on `Metric.ball (0 : ℂ) 1` satisfying `g 0 = 0` yields `dslope g 0`. -/
theorem deriv_hadamardProd_log_inv_one_sub {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹)) g) z = dslope g 0 z := by
  let L : ℂ → ℂ := fun w ↦ Complex.log ((1 - w)⁻¹)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    isConvexAnalytic_log_inv_one_sub.isNormalizedAnalytic.differentiableOn
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | n + 1 => ((n + 1 : ℂ))⁻¹
  have hL_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) (L w) := fun w hw ↦ by
    have h1 := (hasSum_negLogOneSubDivZ hw).mul_left w
    rw [mul_negLogOneSubDivZ, ← log_inv_one_sub_eq_neg_log hw] at h1
    exact (hasSum_nat_add_iff' (f := fun k ↦ a k * w ^ k) 1).mp
      (by simpa [Finset.sum_range_one, a, pow_succ, div_eq_inv_mul, mul_assoc, mul_left_comm,
        mul_comm] using h1)
  have hL_coeff : ∀ k : ℕ, taylorCoeffZero L k = a k :=
    taylorCoeffZero_eq_of_hasSum_on_ball hL_sum
  have hz_enorm : ‖z‖ₑ < (1 : ℝ≥0∞) :=
    ofReal_norm z ▸ ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hz)
  have hderiv :=
    (hasFPowerSeriesOnBall_hadamardProd hL_diff hg).iteratedDeriv_eq_tsum_descFactorial_mul_pow
      hz_enorm 1
  rw [iteratedDeriv_one] at hderiv; rw [hderiv]
  refine (((add_left_injective 1).hasSum_iff ?_).mp ?_).tsum_eq
  · rintro (_ | n) hk
    · simp
    · exact (hk ⟨n, by ring⟩).elim
  · refine (hasSum_dslope_taylorCoeffZero_on_ball hg hg0 hz).congr_fun fun n ↦ ?_
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Function.comp_apply]
    simp only [Nat.descFactorial_one, Nat.add_sub_cancel, hL_coeff (n + 1), a, Nat.cast_add,
      Nat.cast_one]
    field_simp [hn1]

/-- Symmetric right-factor version of `deriv_hadamardProd_log_inv_one_sub`. -/
theorem deriv_hadamardProd_log_inv_one_sub_right {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (hadamardProd g (fun w ↦ Complex.log ((1 - w)⁻¹))) z = dslope g 0 z := by
  rw [hadamardProd_comm]; exact deriv_hadamardProd_log_inv_one_sub hg hg0 hz

end SakaguchiLiberaAndLogHadamard

end Papers.arxiv_2605_18412
