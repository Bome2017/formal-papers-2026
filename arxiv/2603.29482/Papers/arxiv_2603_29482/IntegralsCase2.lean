module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Papers.arxiv_2603_29482.MajoranaCase2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case (ii) Thomas--Fermi Quadrature Identity

Formalization of the Case (ii) quadrature identity linking
$-\frac{1}{4(12)^4} \int_0^1 x^{-5} \frac{d}{dx}(x^6 \Phi(x)^2)\,dx$ on $(0, 1)$ to
$\int_0^1 s^3 e^{(10/3) V(s)}\,ds$, together with automatic interval integrability via
$5/\sigma < 1$ and the local-inverse regularity proof along $x(s)$.

## Main declarations

- `Papers.arxiv_2603_29482.reconstructX2_pow_six_mul_reconstructPhi2_sq`: exact invariant
  $x(s)^6 \Phi_{\mathrm{rec}}(s)^2 = 144^2 s^4$.
- `Papers.arxiv_2603_29482.ob1_hasDerivAt`,
  `Papers.arxiv_2603_29482.ob1_s_integral`,
  `Papers.arxiv_2603_29482.ob1_rhs_intervalIntegrable`,
  `Papers.arxiv_2603_29482.ob1_x_integral_interval`,
  `Papers.arxiv_2603_29482.ob1_x_integral_tendsto`,
  `Papers.arxiv_2603_29482.ob1_x_integral_Ioo`: differential, interval, limit, and improper
  $(0, 1)$ integral forms of `\label{eq:OB1}`.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 8.2.

## Formalization Notes

- None in Section 8.2.
-/

public section

namespace Papers.arxiv_2603_29482

open Filter Topology intervalIntegral MeasureTheory

private lemma tendsto_one_div_nat_add_two_nhds_case2 :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
    (fun n => by dsimp only [Function.comp]; push_cast; ring)

private lemma tendsto_one_div_nat_add_two_case2 :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_nat_add_two_nhds_case2,
    Eventually.of_forall fun n => Set.mem_Ioi.mpr (div_pos zero_lt_one (by positivity))⟩

private lemma tendsto_one_sub_one_div_nat_add_two_case2 :
    Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (nhdsWithin 1 (Set.Iio 1)) := by
  rw [tendsto_nhdsWithin_iff]
  have ht : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_nat_add_two_nhds_case2
  refine ⟨ht, Eventually.of_forall fun n => ?_⟩
  have hpos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one (by positivity)
  exact Set.mem_Iio.mpr (by linarith)

/-- Exact cancellation $x(s)^6 \Phi_{\mathrm{rec}}(s)^2 = 144^2 s^4$ along the Case (ii)
parametric curve. -/
theorem reconstructX2_pow_six_mul_reconstructPhi2_sq (v : ℝ → ℝ) (s : ℝ) :
    (reconstructX2 v s) ^ 6 * (reconstructPhi2 v s) ^ 2 = (144 : ℝ) ^ 2 * s ^ 4 := by
  rw [reconstructX2_apply, reconstructPhi2_apply,
    show (Real.exp (-(2 / 3 : ℝ) * majoranaV v s)) ^ 6 *
        (144 * s ^ 2 * Real.exp (2 * majoranaV v s)) ^ 2 =
      (144 : ℝ) ^ 2 * s ^ 4 *
        ((Real.exp (-(2 / 3 : ℝ) * majoranaV v s)) ^ 6 *
          (Real.exp (2 * majoranaV v s)) ^ 2) by ring,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    show (6 : ℕ) * (-(2 / 3 : ℝ) * majoranaV v s) + (2 : ℕ) * (2 * majoranaV v s) = 0 by
      push_cast; ring,
    Real.exp_zero, mul_one]

/-- Derivative identity $\frac{d}{ds}(x(s)^6 \Phi_{\mathrm{rec}}(s)^2) = 4 \cdot 144^2 s^3$
along the Case (ii) parametric curve. -/
theorem ob1_hasDerivAt (v : ℝ → ℝ) (s : ℝ) :
    HasDerivAt (fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2)
      ((144 : ℝ) ^ 2 * 4 * s ^ 3) s := by
  rw [show (fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2) =
    fun r : ℝ => (144 : ℝ) ^ 2 * r ^ 4 by
      ext r; exact reconstructX2_pow_six_mul_reconstructPhi2_sq v r]
  exact ((hasDerivAt_pow 4 s).const_mul ((144 : ℝ) ^ 2)).congr_deriv (by ring)

/-- Case (ii) quadrature identity in the $s$-variable:
$\frac{1}{4 \cdot 12^4} \int_0^1 x(s)^{-5} \frac{d}{ds}(x(s)^6 \Phi_{\mathrm{rec}}(s)^2)\,ds
= \int_0^1 s^3 e^{(10/3) V(s)}\,ds$. -/
theorem ob1_s_integral (v : ℝ → ℝ)
    (hint : IntervalIntegrable
      (fun s => s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) volume 0 1) :
    IntervalIntegrable
      (fun s => (reconstructX2 v s) ^ (-(5 : ℝ)) *
        deriv (fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2) s) volume 0 1 ∧
    (1 / (4 * (12 : ℝ) ^ 4)) *
      (∫ s in (0 : ℝ)..1,
        (reconstructX2 v s) ^ (-(5 : ℝ)) *
          deriv (fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2) s) =
      ∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s) := by
  have heq :
      (fun s => (reconstructX2 v s) ^ (-(5 : ℝ)) *
        deriv (fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2) s) =
      fun s => (4 * (12 : ℝ) ^ 4) * (s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) := by
    ext s
    rw [(ob1_hasDerivAt v s).deriv, reconstructX2_apply, ← Real.exp_mul,
      show -(2 / 3 : ℝ) * majoranaV v s * -(5 : ℝ) = (10 / 3 : ℝ) * majoranaV v s by ring]
    ring
  rw [heq]
  refine ⟨hint.const_mul (4 * (12 : ℝ) ^ 4), ?_⟩
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Automatic interval integrability of the Case (ii) quadrature integrand
$s^3 e^{(10/3) V(s)}$ on $[0, 1]$, using $5/\sigma < 1$. -/
theorem ob1_rhs_intervalIntegrable {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1) :
    IntervalIntegrable
      (fun s => s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) volume 0 1 := by
  have hsig_gt5 : 5 < sigma := by
    rw [sigma_def]
    linarith [sqrt73_gt_eight]
  have hsig_lt : -(1 : ℝ) < -(5 / sigma) := by
    have hdiv : 5 / sigma < 1 := (div_lt_one sigma_pos).mpr hsig_gt5
    linarith
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hprim
  let g_tail : ℝ → ℝ := fun s =>
    s ^ 3 * Real.exp (-(10 / 3 : ℝ) * ∫ s' in (0 : ℝ)..s,
      (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
  have htail_cont : ContinuousOn g_tail (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_id.pow 3).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim))
  have hrpow : IntervalIntegrable (fun u : ℝ => u ^ (-(5 / sigma))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hsig_lt
  have hrpow_sub : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-(5 / sigma))) volume 0 1 := by
    have h := hrpow.comp_sub_left 1
    rw [show (1 : ℝ) - 0 = 1 by ring, sub_self] at h
    exact h.symm
  refine (hrpow_sub.mul_continuousOn htail_cont).congr_ae ?_
  have hne1 : ∀ᵐ s ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), s ≠ (1 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))
  filter_upwards [ae_restrict_mem measurableSet_uIoc, hne1] with s hs hs_ne1
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne1⟩
  have hreg := regularized_majoranaV_eq hs' hcont hgt
  have hsig_ne : sigma ≠ 0 := sigma_pos.ne'
  have hV : majoranaV v s = -(3 / (2 * sigma)) * Real.log (1 - s) -
      ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)) := by
    linarith
  have hexp_eq : Real.exp ((10 / 3 : ℝ) * majoranaV v s) =
      (1 - s) ^ (-(5 / sigma)) *
        Real.exp (-(10 / 3 : ℝ) * ∫ s' in (0 : ℝ)..s,
          (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))) := by
    rw [hV, show (10 / 3 : ℝ) * (-(3 / (2 * sigma)) * Real.log (1 - s) -
          ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))) =
        Real.log (1 - s) * (-(5 / sigma)) + (-(10 / 3 : ℝ) *
          ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2))) by
        field_simp [hsig_ne]; ring,
      Real.exp_add, Real.rpow_def_of_pos (sub_pos.mpr hs'.2)]
  rw [hexp_eq]
  dsimp only [g_tail]
  ring

private lemma ob1_chain {v Phi : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hPhi_eq : ∀ r ∈ Set.Ioo 0 1, Phi (reconstructX2 v r) = reconstructPhi2 v r) :
    deriv (fun y => y ^ 6 * Phi y ^ 2) (reconstructX2 v s) * deriv (reconstructX2 v) s =
      (144 : ℝ) ^ 2 * 4 * s ^ 3 := by
  have hdX := reconstructX2_hasDerivAt hs hcont hgt
  have hPhi_diff : DifferentiableAt ℝ Phi (reconstructX2 v s) :=
    (reconstructPhi2_sol_hasDerivAt hs hcont hgt hPhi_eq).differentiableAt
  have hd_prod : DifferentiableAt ℝ (fun y => y ^ 6 * Phi y ^ 2) (reconstructX2 v s) :=
    (differentiableAt_id.pow 6).mul (hPhi_diff.pow 2)
  have hcomp : HasDerivAt (fun r => (reconstructX2 v r) ^ 6 * Phi (reconstructX2 v r) ^ 2)
      (deriv (fun y => y ^ 6 * Phi y ^ 2) (reconstructX2 v s) * deriv (reconstructX2 v) s) s := by
    rw [hdX.deriv]; exact hd_prod.hasDerivAt.comp s hdX
  have hev : (fun r => (reconstructX2 v r) ^ 6 * Phi (reconstructX2 v r) ^ 2) =ᶠ[nhds s]
      fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr; rw [hPhi_eq r hr]
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique (ob1_hasDerivAt v s)

private lemma reconstructX2_deriv_continuousOn_uIcc {v : ℝ → ℝ} {a b : ℝ}
    (hsub_uIcc : Set.uIcc a b ⊆ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    ContinuousOn (deriv (reconstructX2 v)) (Set.uIcc a b) := by
  have hX_cont : ContinuousOn (reconstructX2 v) (Set.uIcc a b) := fun _s hs =>
    (reconstructX2_hasDerivAt (hsub_uIcc hs) hcont hgt).continuousAt.continuousWithinAt
  have hv_sub : ContinuousOn v (Set.uIcc a b) :=
    hcont.mono (Set.Subset.trans hsub_uIcc Set.Ioo_subset_Icc_self)
  exact (((continuousOn_const.mul continuousOn_id).div
    (hv_sub.sub (continuousOn_id.pow 2)) (fun s hs =>
      (sub_pos.mpr (hgt s ⟨(hsub_uIcc hs).1.le, (hsub_uIcc hs).2⟩)).ne')).mul hX_cont).congr
    (fun s hs => (reconstructX2_hasDerivAt (hsub_uIcc hs) hcont hgt).deriv)

private lemma ob1_g_continuousOn_image {v Phi : ℝ → ℝ} {a b : ℝ}
    (hsub_uIcc : Set.uIcc a b ⊆ Set.Ioo 0 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hPhi_eq : ∀ r ∈ Set.Ioo 0 1, Phi (reconstructX2 v r) = reconstructPhi2 v r) :
    ContinuousOn (fun x => x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x)
      (reconstructX2 v '' Set.uIcc a b) := by
  let g : ℝ → ℝ := fun x => x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x
  have hX_cont : ContinuousOn (reconstructX2 v) (Set.uIcc a b) := fun _s hs =>
    (reconstructX2_hasDerivAt (hsub_uIcc hs) hcont hgt).continuousAt.continuousWithinAt
  have hdX_cont := reconstructX2_deriv_continuousOn_uIcc hsub_uIcc hcont hgt
  let h : ℝ → ℝ := fun s => (reconstructX2 v s) ^ (-(5 : ℝ)) *
    (((144 : ℝ) ^ 2 * 4 * s ^ 3) / deriv (reconstructX2 v) s)
  have hh_cont : ContinuousOn h (Set.uIcc a b) :=
    (hX_cont.rpow_const (fun s _ => Or.inl (reconstructX2_pos v s).ne')).mul
      ((continuousOn_const.mul (continuousOn_id.pow 3)).div hdX_cont
        (fun s hs => (reconstructX2_deriv_neg (hsub_uIcc hs) hcont hgt).ne))
  have hg_comp_cont : ContinuousOn (g ∘ reconstructX2 v) (Set.uIcc a b) := by
    refine hh_cont.congr (fun s hs => ?_)
    dsimp only [Function.comp, g, h]
    congr 1
    rw [eq_div_iff (reconstructX2_deriv_neg (hsub_uIcc hs) hcont hgt).ne]
    exact ob1_chain (hsub_uIcc hs) hcont hgt hPhi_eq
  rw [continuousOn_iff_isClosed]
  intro C hC
  obtain ⟨V, hV_closed, hV_eq⟩ := continuousOn_iff_isClosed.mp hg_comp_cont C hC
  refine ⟨reconstructX2 v '' (V ∩ Set.uIcc a b),
    ((isCompact_uIcc.inter_left hV_closed).image_of_continuousOn
      (hX_cont.mono Set.inter_subset_right)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hxC, s, hs, rfl⟩
    have hs' : s ∈ (g ∘ reconstructX2 v) ⁻¹' C ∩ Set.uIcc a b := ⟨hxC, hs⟩
    rw [hV_eq] at hs'
    exact ⟨⟨s, hs', rfl⟩, ⟨s, hs, rfl⟩⟩
  · rintro ⟨⟨s, ⟨hsV, hs⟩, rfl⟩, _⟩
    have hs' : s ∈ V ∩ Set.uIcc a b := ⟨hsV, hs⟩
    rw [← hV_eq] at hs'
    exact ⟨hs'.1, ⟨s, hs, rfl⟩⟩

/-- Coordinate-change identity for `\label{eq:OB1}` on $[x(b), x(a)]$ ($0 < a \le b < 1$),
accounting for the orientation reversal $x(0) = 1$, $x(1) = 0$. -/
theorem ob1_x_integral_interval {v Phi : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hPhi_eq : ∀ r ∈ Set.Ioo 0 1, Phi (reconstructX2 v r) = reconstructPhi2 v r) :
    -(1 / (4 * (12 : ℝ) ^ 4)) *
      (∫ x in reconstructX2 v b..reconstructX2 v a,
        x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x) =
      ∫ s in a..b, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s) := by
  have hsub_uIcc : Set.uIcc a b ⊆ Set.Ioo 0 1 := by
    rw [Set.uIcc_of_le hab]; exact fun s hs => ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
  have hX_deriv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (reconstructX2 v) (deriv (reconstructX2 v) s) s := fun s hs => by
    have hd := reconstructX2_hasDerivAt (hsub_uIcc hs) hcont hgt
    exact hd.congr_deriv hd.deriv.symm
  have hdX_cont := reconstructX2_deriv_continuousOn_uIcc hsub_uIcc hcont hgt
  have hg_cont := ob1_g_continuousOn_image hsub_uIcc hcont hgt hPhi_eq
  have hsubst := intervalIntegral.integral_comp_mul_deriv' hX_deriv hdX_cont hg_cont
  have hcongr :
      (∫ s in a..b,
        ((fun x => x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x) ∘
          reconstructX2 v) s * deriv (reconstructX2 v) s) =
        ∫ s in a..b,
          ((144 : ℝ) ^ 2 * 4) * (s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    dsimp only [Function.comp]
    rw [mul_assoc, ob1_chain (hsub_uIcc hs) hcont hgt hPhi_eq, reconstructX2_apply, ← Real.exp_mul,
      show -(2 / 3 : ℝ) * majoranaV v s * -(5 : ℝ) = (10 / 3 : ℝ) * majoranaV v s by ring]
    ring
  rw [intervalIntegral.integral_symm (reconstructX2 v a) (reconstructX2 v b), ← hsubst,
    hcongr, intervalIntegral.integral_const_mul ((144 : ℝ) ^ 2 * 4)]
  ring

private lemma reconstructX2_surj_Ioo {v : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, reconstructX2 v s = x := by
  have hx_lo_lim : Tendsto (fun n : ℕ => reconstructX2 v (1 - 1 / ((n : ℝ) + 2))) atTop (nhds 0) :=
    (tendsto_nhdsWithin_iff.mp ((reconstructX2_tendsto_zero hcont hgt hint).comp
      tendsto_one_sub_one_div_nat_add_two_case2)).1
  have hx_hi_lim : Tendsto (fun n : ℕ => reconstructX2 v (1 / ((n : ℝ) + 2))) atTop (nhds 1) :=
    (tendsto_nhdsWithin_iff.mp ((reconstructX2_tendsto_one hcont hgt).comp
      tendsto_one_div_nat_add_two_case2)).1
  obtain ⟨n, hx_lo, hx_hi⟩ :=
    ((hx_lo_lim.eventually (eventually_lt_nhds hx.1)).and
      (hx_hi_lim.eventually (eventually_gt_nhds hx.2))).exists
  let a : ℝ := 1 / ((n : ℝ) + 2)
  let b : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hab : a ≤ b := by
    dsimp [a, b]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hhalf : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun s hs =>
    ⟨lt_of_lt_of_le ha0 hs.1, lt_of_le_of_lt hs.2 hb1⟩
  have hX_cont : ContinuousOn (reconstructX2 v) (Set.Icc a b) := fun _s hs =>
    (reconstructX2_hasDerivAt (hsub hs) hcont hgt).continuousAt.continuousWithinAt
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hab hX_cont ⟨hx_lo.le, hx_hi.le⟩
  exact ⟨s, hsub hs_mem, hs_eq⟩

/-- Limit form of the Case (ii) quadrature identity as
$(a, b) \to (0^+, 1^-)$. -/
theorem ob1_x_integral_tendsto {v Phi : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1)
    (hPhi_eq : ∀ s ∈ Set.Ioo 0 1, Phi (reconstructX2 v s) = reconstructPhi2 v s) :
    Tendsto
      (fun ab : ℝ × ℝ =>
        -(1 / (4 * (12 : ℝ) ^ 4)) *
          ∫ x in reconstructX2 v ab.2..reconstructX2 v ab.1,
            x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x)
      (nhdsWithin 0 (Set.Ioi 0) ×ˢ nhdsWithin 1 (Set.Iio 1))
      (nhds (∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s))) := by
  have hint_rhs := ob1_rhs_intervalIntegrable hcont hgt hint
  let rhs : ℝ → ℝ := fun s => s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)
  have hprim := intervalIntegral.continuousOn_primitive_interval' hint_rhs Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hprim
  have hint_a : Tendsto (fun a => ∫ s in (0 : ℝ)..a, rhs s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht := (hprim 0 ⟨le_rfl, zero_le_one⟩).tendsto
    rw [intervalIntegral.integral_same] at ht
    have hnhds : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) = nhdsWithin 0 (Set.Ioi 0) := by
      apply le_antisymm (nhdsWithin_mono 0 Set.Ioo_subset_Ioi_self)
      rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hlt hpos
      exact ⟨hpos, hlt⟩
    rw [← hnhds]
    exact ht.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have hint_b : Tendsto (fun b => ∫ s in (0 : ℝ)..b, rhs s)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∫ s in (0 : ℝ)..1, rhs s)) := by
    have hnhds : nhdsWithin (1 : ℝ) (Set.Ioo 0 1) = nhdsWithin 1 (Set.Iio 1) := by
      apply le_antisymm (nhdsWithin_mono 1 Set.Ioo_subset_Iio_self)
      rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hgt0 hlt
      exact ⟨hgt0, hlt⟩
    rw [← hnhds]
    exact (hprim 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hcomb := (hint_b.comp tendsto_snd).sub (hint_a.comp tendsto_fst)
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  have hev_a : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), a ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Filter.Eventually.and self_mem_nhdsWithin
      (nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hev_b : ∀ᶠ b in nhdsWithin (1 : ℝ) (Set.Iio 1), b ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Filter.Eventually.and
      (nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))) self_mem_nhdsWithin
  filter_upwards [hev_a.prod_mk hev_b] with ab hab_mem
  obtain ⟨ha, hb⟩ := hab_mem
  have hab_le : ab.1 ≤ ab.2 := by linarith [ha.2, hb.1]
  have hint_0a : IntervalIntegrable rhs volume 0 ab.1 :=
    hint_rhs.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ha.1.le (by linarith [ha.2])))
  have hint_ab : IntervalIntegrable rhs volume ab.1 ab.2 := hint_rhs.mono_set (by
    rw [Set.uIcc_of_le hab_le, Set.uIcc_of_le zero_le_one]
    exact fun s hs => ⟨le_trans ha.1.le hs.1, le_trans hs.2 hb.2.le⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab
  rw [ob1_x_integral_interval ha.1 hab_le hb.2 hcont hgt hPhi_eq]
  change (∫ s in (0 : ℝ)..ab.2, rhs s) - (∫ s in (0 : ℝ)..ab.1, rhs s) = ∫ s in ab.1..ab.2, rhs s
  linarith [hsplit]

/-- Improper $(0, 1)$ integral form of the Case (ii) quadrature identity:
$x^{-5} \frac{d}{dx}(x^6 \Phi(x)^2)$ is integrable on $(0, 1)$ and
$-\frac{1}{4(12)^4} \int_0^1 x^{-5} \frac{d}{dx}(x^6 \Phi(x)^2)\,dx =
\int_0^1 s^3 e^{(10/3) V(s)}\,ds$. -/
theorem ob1_x_integral_Ioo {v Phi : ℝ → ℝ}
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1)
    (hPhi_eq : ∀ s ∈ Set.Ioo 0 1, Phi (reconstructX2 v s) = reconstructPhi2 v s) :
    IntegrableOn
      (fun x => x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x) (Set.Ioo 0 1) ∧
    -(1 / (4 * (12 : ℝ) ^ 4)) *
      (∫ x in Set.Ioo 0 1, x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x) =
      ∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s) := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  let x_lo : ℕ → ℝ := fun n => reconstructX2 v (b n)
  let x_hi : ℕ → ℝ := fun n => reconstructX2 v (a n)
  let g : ℝ → ℝ := fun x => x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x
  let ng : ℝ → ℝ := fun x => -g x
  have ha_mem : ∀ n : ℕ, a n ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
    dsimp [a]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hb_mem : ∀ n : ℕ, b n ∈ Set.Ioo (0 : ℝ) 1 := fun n => by
    dsimp [b]
    exact ⟨by linarith [(ha_mem n).2], by linarith [(ha_mem n).1]⟩
  have hab : ∀ n : ℕ, a n ≤ b n := fun n => by
    dsimp [a, b]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hhalf : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hanti : StrictAntiOn (reconstructX2 v) (Set.Ioo 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun _s hs => (reconstructX2_hasDerivAt hs hcont hgt).continuousAt.continuousWithinAt)
      (fun s hs => by rw [interior_Ioo] at hs; exact reconstructX2_deriv_neg hs hcont hgt)
  have hx_le : ∀ n : ℕ, x_lo n ≤ x_hi n := fun n =>
    hanti.antitoneOn (ha_mem n) (hb_mem n) (hab n)
  have hx_lo_lim : Tendsto x_lo atTop (nhds 0) :=
    (tendsto_nhdsWithin_iff.mp ((reconstructX2_tendsto_zero hcont hgt hint).comp
      tendsto_one_sub_one_div_nat_add_two_case2)).1
  have hx_hi_lim : Tendsto x_hi atTop (nhds 1) :=
    (tendsto_nhdsWithin_iff.mp ((reconstructX2_tendsto_one hcont hgt).comp
      tendsto_one_div_nat_add_two_case2)).1
  have hφ : AECover (volume.restrict (Set.Ioo 0 1)) atTop
      (fun n => Set.Ioc (x_lo n) (x_hi n)) :=
    { ae_eventually_mem := (ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
        (hx_lo_lim.eventually (eventually_lt_nhds hx.1)).and
          ((hx_hi_lim.eventually (eventually_gt_nhds hx.2)).mono fun _ h => h.le)
      measurableSet := fun _ => measurableSet_Ioc }
  have hnng : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] ng := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := reconstructX2_surj_Ioo hcont hgt hint hx
    have hprod := ob1_chain hs hcont hgt hPhi_eq
    have hpos_rhs : 0 < (144 : ℝ) ^ 2 * 4 * s ^ 3 :=
      mul_pos (mul_pos (sq_pos_of_pos (by norm_num)) (by norm_num)) (pow_pos hs.1 3)
    have hdx_neg := reconstructX2_deriv_neg hs hcont hgt
    have hd_neg : deriv (fun y => y ^ 6 * Phi y ^ 2) (reconstructX2 v s) < 0 := by
      by_contra hle
      have hge : 0 ≤ deriv (fun y => y ^ 6 * Phi y ^ 2) (reconstructX2 v s) := not_lt.mp hle
      have hnonpos :
          deriv (fun y => y ^ 6 * Phi y ^ 2) (reconstructX2 v s) * deriv (reconstructX2 v) s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hge hdx_neg.le
      linarith
    have hx_rpow_pos : 0 < (reconstructX2 v s) ^ (-(5 : ℝ)) :=
      Real.rpow_pos_of_pos (reconstructX2_pos v s) _
    dsimp [ng, g]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx_rpow_pos.le hd_neg.le)
  have hfi : ∀ n : ℕ,
      IntegrableOn ng (Set.Ioc (x_lo n) (x_hi n)) (volume.restrict (Set.Ioo 0 1)) := fun n => by
    have hx_lo_pos : 0 < x_lo n := reconstructX2_pos v (b n)
    have hx_hi_lt1 : x_hi n < 1 := reconstructX2_lt_one (ha_mem n) hcont hgt
    have hsub : Set.Ioc (x_lo n) (x_hi n) ⊆ Set.Ioo 0 1 :=
      fun x hx => ⟨lt_trans hx_lo_pos hx.1, lt_of_le_of_lt hx.2 hx_hi_lt1⟩
    have hsub_uIcc : Set.uIcc (a n) (b n) ⊆ Set.Ioo 0 1 := by
      rw [Set.uIcc_of_le (hab n)]
      exact fun s hs => ⟨lt_of_lt_of_le (ha_mem n).1 hs.1, lt_of_le_of_lt hs.2 (hb_mem n).2⟩
    have hX_cont : ContinuousOn (reconstructX2 v) (Set.Icc (a n) (b n)) := fun _s hs =>
      (reconstructX2_hasDerivAt (hsub_uIcc (by rw [Set.uIcc_of_le (hab n)]; exact hs))
        hcont hgt).continuousAt.continuousWithinAt
    have himg : Set.Icc (x_lo n) (x_hi n) ⊆ reconstructX2 v '' Set.uIcc (a n) (b n) := by
      rw [Set.uIcc_of_le (hab n)]
      exact intermediate_value_Icc' (hab n) hX_cont
    have hg_cont := (ob1_g_continuousOn_image hsub_uIcc hcont hgt hPhi_eq).mono himg
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    exact (hg_cont.neg.intervalIntegrable_of_Icc (hx_le n)).1
  have htendsto :
      Tendsto (fun n : ℕ => ∫ x in Set.Ioc (x_lo n) (x_hi n), ng x ∂(volume.restrict (Set.Ioo 0 1)))
        atTop
        (nhds ((4 * (12 : ℝ) ^ 4) *
          ∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s))) := by
    have hlim := (ob1_x_integral_tendsto hcont hgt hint hPhi_eq).comp
      (tendsto_one_div_nat_add_two_case2.prodMk tendsto_one_sub_one_div_nat_add_two_case2)
    have hcomp := hlim.const_mul (4 * (12 : ℝ) ^ 4)
    refine hcomp.congr fun n => ?_
    dsimp only [Function.comp]
    have hx_lo_pos : 0 < x_lo n := reconstructX2_pos v (b n)
    have hx_hi_lt1 : x_hi n < 1 := reconstructX2_lt_one (ha_mem n) hcont hgt
    have hsub : Set.Ioc (x_lo n) (x_hi n) ⊆ Set.Ioo 0 1 :=
      fun x hx => ⟨lt_trans hx_lo_pos hx.1, lt_of_le_of_lt hx.2 hx_hi_lt1⟩
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      ← intervalIntegral.integral_of_le (hx_le n)]
    change (4 * (12 : ℝ) ^ 4) * (-(1 / (4 * (12 : ℝ) ^ 4)) * ∫ x in x_lo n..x_hi n, g x) =
      ∫ x in x_lo n..x_hi n, -g x
    rw [intervalIntegral.integral_neg]
    ring
  have hint_ng : IntegrableOn ng (Set.Ioo 0 1) :=
    hφ.integrable_of_integral_tendsto_of_nonneg_ae _ hfi hnng htendsto
  have heq_ng := hφ.integral_eq_of_tendsto_of_nonneg_ae _ hnng hfi htendsto
  have hint_g : IntegrableOn g (Set.Ioo 0 1) := by
    have hneg := hint_ng.neg
    simpa [IntegrableOn, ng, neg_neg] using hneg
  refine ⟨hint_g, ?_⟩
  change -(1 / (4 * (12 : ℝ) ^ 4)) * (∫ x in Set.Ioo 0 1, g x) = _
  dsimp only [ng] at heq_ng
  rw [MeasureTheory.integral_neg] at heq_ng
  have hval : -(∫ x in Set.Ioo 0 1, g x) =
      (4 * (12 : ℝ) ^ 4) * ∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s) :=
    heq_ng
  linarith [show -(1 / (4 * (12 : ℝ) ^ 4)) * ∫ x in Set.Ioo 0 1, g x =
    (1 / (4 * (12 : ℝ) ^ 4)) * (-(∫ x in Set.Ioo 0 1, g x)) by ring, hval]

end Papers.arxiv_2603_29482

end
