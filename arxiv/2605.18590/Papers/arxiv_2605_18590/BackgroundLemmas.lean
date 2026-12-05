module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Nunokawa, Janusz Sokół, "On
   starlikeness of $p$-valent analytic functions", arXiv:2605.18590,
   https://arxiv.org/abs/2605.18590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.18590/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2605_18590.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Auxiliary Lemmas for $p$-Valent Starlikeness and Argument Bounds

This module formalizes the principal-branch angular helpers and Section 1 background lemmas
(Lemmas 1.1 and 1.2, together with the iterated positive-real-part propagation of normalized
derivative quotients) from Mamoru Nunokawa and Janusz Sokół, *"On starlikeness of $p$-valent
analytic functions"* (`arXiv:2605.18590`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.18590».arg_mul_eq_add_of_mem_Ioc`,
  `Papers.«arxiv-2605.18590».abs_arg_mul_le`,
  `Papers.«arxiv-2605.18590».arg_inv_eq_neg_of_abs_lt_pi`,
  `Papers.«arxiv-2605.18590».abs_arg_div_le`,
  `Papers.«arxiv-2605.18590».abs_arg_lt_pi_div_two_iff_re_pos`,
  `Papers.«arxiv-2605.18590».arg_one_add_ofReal_mul_I`,
  `Papers.«arxiv-2605.18590».arg_natCast_add_ofReal_mul_I`: principal-branch argument identities
  on products, quotients, and vertical rays $k + i y$.
- `Papers.«arxiv-2605.18590».exists_holomorphic_log_ball`: existence of a normalized holomorphic
  logarithm on `Metric.ball (0 : ℂ) 1` for any nonvanishing holomorphic `q` with `q 0 = 1`.
- `Papers.«arxiv-2605.18590».exists_first_arg_exit`: existence of a minimal-modulus exit point
  $z_0 \in \mathbb{D}$ where $|\arg\{q(z)\}|$ first reaches $\pi \gamma / 2$ ($0 < \gamma < 2$).
- `Papers.«arxiv-2605.18590».nunokawa_arg_lemma`,
  `Papers.«arxiv-2605.18590».nunokawa_arg_lemma_principal`: Lemma 1.1 (`\label{l1}`, Nunokawa
  1993), giving $z_0 q'(z_0) / q(z_0) = \frac{2 i k \arg\{q(z_0)\}}{\pi}$ with
  $k \ge m (a + a^{-1}) / 2 \ge 1$ at the first exit point for all $\gamma > 0$ (continuous branch)
  and its principal-argument specialization for $0 < \gamma < 2$.
- `Papers.«arxiv-2605.18590».re_normDerivQuot_pos_of_succ`,
  `Papers.«arxiv-2605.18590».re_normDerivQuot_pos_all`,
  `Papers.«arxiv-2605.18590».re_iteratedDeriv_div_pow_pos_of_re_div_pos`: propagation of
  $\mathrm{Re}\{f^{(p-k-1)}(z) / z^{k+1}\} > 0$ for $f \in \mathcal{A}_p$ (`[Nunokawa87Tsukuba,
  Lemma 5]`).
- `Papers.«arxiv-2605.18590».nunokawa_tsukuba_lemma5`: Lemma 1.2 (`\label{l2}`, Nunokawa 1987
  Theorem 5), downward propagation of $\mathrm{Re}\{z f^{(k)}(z) / f^{(k-1)}(z)\} > 0$ for
  $f \in \mathcal{A}_p$.

## Source correspondence

In `MN_JS96.tex` (`arXiv:2605.18590`):

- Lemma 1.1 (`\label{l1}`, lines 119–131): `nunokawa_arg_lemma`, `nunokawa_arg_lemma_principal`,
  `exists_holomorphic_log_ball`, `exists_first_arg_exit`.
- Lemma 1.2 (`\label{l2}`, lines 139–147): `nunokawa_tsukuba_lemma5`.
- Cited `[Nunokawa87Tsukuba, Lemma 5]` (lines 278–288, 296–297):
  `re_normDerivQuot_pos_of_succ`, `re_normDerivQuot_pos_all`,
  `re_iteratedDeriv_div_pow_pos_of_re_div_pos`.
-/

public section

open Filter Metric Set Topology
open scoped Nat

namespace Papers.arxiv_2605_18590

/-! ### Principal-branch argument helpers -/

section AngularHelpers

/-- When `w₁ ≠ 0`, `w₂ ≠ 0`, and `Complex.arg w₁ + Complex.arg w₂ ∈ Set.Ioc (-Real.pi) Real.pi`,
the principal argument of `w₁ * w₂` is `Complex.arg w₁ + Complex.arg w₂`. -/
theorem arg_mul_eq_add_of_mem_Ioc {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hmem : Complex.arg w₁ + Complex.arg w₂ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (w₁ * w₂) = Complex.arg w₁ + Complex.arg w₂ := by
  have h1 := Complex.norm_mul_exp_arg_mul_I w₁
  have h2 := Complex.norm_mul_exp_arg_mul_I w₂
  have hprod : w₁ * w₂ = ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) *
      Complex.exp (((Complex.arg w₁ + Complex.arg w₂ : ℝ) : ℂ) * Complex.I) := by
    calc w₁ * w₂
        = ((‖w₁‖ : ℂ) * Complex.exp ((Complex.arg w₁ : ℂ) * Complex.I)) *
            ((‖w₂‖ : ℂ) * Complex.exp ((Complex.arg w₂ : ℂ) * Complex.I)) := by rw [h1, h2]
      _ = ((‖w₁‖ : ℂ) * (‖w₂‖ : ℂ)) *
            (Complex.exp ((Complex.arg w₁ : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg w₂ : ℂ) * Complex.I)) := by ring
      _ = ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) *
            Complex.exp (((Complex.arg w₁ + Complex.arg w₂ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_add]
          ring_nf
  have hr_pos : 0 < ‖w₁‖ * ‖w₂‖ := mul_pos (norm_pos_iff.mpr hw₁) (norm_pos_iff.mpr hw₂)
  rw [hprod, Complex.arg_real_mul _ hr_pos, Complex.arg_exp]
  have him : (((Complex.arg w₁ + Complex.arg w₂ : ℝ) : ℂ) * Complex.I).im =
      Complex.arg w₁ + Complex.arg w₂ := by simp
  rw [him]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hmem.1, by linarith [hmem.2]⟩

/-- Triangle inequality for `Complex.arg` of a product when `|arg w₁| + |arg w₂| < π`. -/
theorem abs_arg_mul_le {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hsum : |Complex.arg w₁| + |Complex.arg w₂| < Real.pi) :
    |Complex.arg (w₁ * w₂)| ≤ |Complex.arg w₁| + |Complex.arg w₂| := by
  have habs : |Complex.arg w₁ + Complex.arg w₂| < Real.pi := (abs_add_le _ _).trans_lt hsum
  have hmem : Complex.arg w₁ + Complex.arg w₂ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
  rw [arg_mul_eq_add_of_mem_Ioc hw₁ hw₂ hmem]
  exact abs_add_le _ _

/-- When `|Complex.arg w| < Real.pi`, `Complex.arg w⁻¹ = -Complex.arg w`. -/
theorem arg_inv_eq_neg_of_abs_lt_pi {w : ℂ} (hw : |Complex.arg w| < Real.pi) :
    Complex.arg w⁻¹ = -Complex.arg w := by
  rw [Complex.arg_inv]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (abs_lt.mp hw).2.ne

/-- Triangle inequality for `Complex.arg` of a quotient when `|arg w₁| + |arg w₂| < π`. -/
theorem abs_arg_div_le {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hsum : |Complex.arg w₁| + |Complex.arg w₂| < Real.pi) :
    |Complex.arg (w₁ / w₂)| ≤ |Complex.arg w₁| + |Complex.arg w₂| := by
  have hinv_arg : Complex.arg w₂⁻¹ = -Complex.arg w₂ :=
    arg_inv_eq_neg_of_abs_lt_pi (by linarith [abs_nonneg (Complex.arg w₁)])
  rw [div_eq_mul_inv]
  have hsum' : |Complex.arg w₁| + |Complex.arg w₂⁻¹| < Real.pi := by
    simpa [hinv_arg, abs_neg] using hsum
  simpa [hinv_arg, abs_neg] using abs_arg_mul_le hw₁ (inv_ne_zero hw₂) hsum'

/-- For a nonzero complex number `w`, `|Complex.arg w| < Real.pi / 2` iff `0 < w.re`. -/
theorem abs_arg_lt_pi_div_two_iff_re_pos {w : ℂ} (hw : w ≠ 0) :
    |Complex.arg w| < Real.pi / 2 ↔ 0 < w.re := by
  refine ⟨fun harg ↦ ?_, fun hre ↦ Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
  rw [← Complex.norm_mul_cos_arg]
  exact mul_pos (norm_pos_iff.mpr hw) (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg))

/-- Exact principal argument along the vertical line `1 + i y`: `Complex.arg (1 + y * I) =
Real.arctan y`. -/
theorem arg_one_add_ofReal_mul_I (y : ℝ) :
    Complex.arg (1 + (y : ℂ) * Complex.I) = Real.arctan y := by
  set z : ℂ := 1 + (y : ℂ) * Complex.I
  have harg_lt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [z]))
  have htan : Real.tan (Complex.arg z) = y := by rw [Complex.tan_arg]; simp [z]
  rw [← htan, Real.arctan_tan (abs_lt.mp harg_lt).1 (abs_lt.mp harg_lt).2]

/-- Exact principal argument along `k + i y` for `1 ≤ k`: `Complex.arg (k + y * I) =
Real.arctan (y / k)`. -/
theorem arg_natCast_add_ofReal_mul_I {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    Complex.arg ((k : ℂ) + (y : ℂ) * Complex.I) = Real.arctan (y / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (k : ℂ) + (y : ℂ) * Complex.I =
      ((k : ℝ) : ℂ) * (1 + ((y / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hkC]
  rw [heq, Complex.arg_real_mul _ hk_pos, arg_one_add_ofReal_mul_I]

end AngularHelpers

/-! ### Lemma 1.1 (`\label{l1}`): Nunokawa's argument lemma and first-exit radius -/

section Lemma1

private lemma arg_exp_eq_im_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) :
    Complex.arg (Complex.exp w) = w.im := by
  rw [Complex.arg_exp]
  have h := abs_lt.mp hw
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨h.1, by linarith⟩

/-- Existence of a normalized holomorphic logarithm on `Metric.ball (0 : ℂ) 1`: every nonvanishing
holomorphic function `q` on the open unit disc with `q 0 = 1` admits a holomorphic logarithm `g` on
`Metric.ball (0 : ℂ) 1` satisfying `g 0 = 0`, `Complex.exp (g z) = q z`, and
`deriv g z = deriv q z / q z` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem exists_holomorphic_log_ball {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧ g 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (g z) = q z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = deriv q z / q z) := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩
  have h0_notMem : (0 : ℂ) ∉ q '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hz0⟩; exact hq_ne z hz hz0
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hq h0_notMem
  have hL_exp' : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L w) = q w := fun w hw ↦ hL_exp hw
  have hg_diff : DifferentiableOn ℂ (fun w ↦ L w - L 0) (Metric.ball 0 1) :=
    hL_diff.sub (differentiableOn_const (L 0))
  have hg_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z - L 0) = q z := fun z hz ↦ by
    rw [Complex.exp_sub, hL_exp' z hz, hL_exp' 0 (mem_ball_self one_pos), hq0, div_one]
  refine ⟨fun z ↦ L z - L 0, hg_diff, sub_self (L 0), hg_exp, fun z hz ↦ ?_⟩
  simpa [logDeriv_apply] using
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hg_diff (fun w hw ↦ hg_exp w hw) hz

private lemma exists_first_exit_radius {ψ : ℂ → ℝ} {M : ℝ}
    (hψ : ContinuousOn ψ (Metric.ball 0 1)) (h0 : ψ 0 < M)
    (hfail : ∃ z ∈ Metric.ball (0 : ℂ) 1, M ≤ ψ z) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1,
      (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, ψ z < M) ∧ ψ z₀ = M := by
  let S : Set ℝ := { r : ℝ | ∃ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ = r ∧ M ≤ ψ z }
  have hS_ne : S.Nonempty := by obtain ⟨z, hz, hMz⟩ := hfail; exact ⟨‖z‖, z, hz, rfl, hMz⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨z, _, hr, _⟩ ↦ hr ▸ norm_nonneg z⟩
  set r₀ : ℝ := sInf S
  have hr₀_pos : 0 < r₀ := by
    have hcont0 : ContinuousAt ψ 0 :=
      hψ.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhds_iff.mp (hcont0 (Iio_mem_nhds h0))
    refine hδ_pos.trans_le (le_csInf hS_ne fun r ⟨z, _, hr, hMz⟩ ↦ ?_)
    by_contra hlt
    exact absurd hMz (not_le.mpr (hδ_lt (by rw [mem_ball_zero_iff, hr]; exact not_le.mp hlt)))
  have hr₀_lt : r₀ < 1 := by
    obtain ⟨r₁, z₁, hz₁, hr₁, hM₁⟩ := hS_ne
    exact (csInf_le hS_bdd ⟨z₁, hz₁, hr₁, hM₁⟩).trans_lt (hr₁ ▸ mem_ball_zero_iff.mp hz₁)
  have hlt_ball : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ψ z < M := fun z hz ↦ by
    by_contra hge
    exact not_le.mpr (mem_ball_zero_iff.mp hz)
      (csInf_le hS_bdd ⟨z, ball_subset_ball hr₀_lt.le hz, rfl, not_lt.mp hge⟩)
  have hle_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ψ z ≤ M := fun z hz ↦ by
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) r₀) := by rwa [closure_ball (0 : ℂ) hr₀_pos.ne']
    have : (𝓝[Metric.ball (0 : ℂ) r₀] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have hcont : ContinuousAt ψ z :=
      hψ.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr₀_lt hz))
    exact le_of_tendsto hcont.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hlt_ball w hw).le)
  set R : ℝ := (1 + r₀) / 2
  have hex_seq : ∀ n : ℕ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      r₀ ≤ ‖z‖ ∧ ‖z‖ < min R (r₀ + 1 / ((n : ℝ) + 1)) ∧ M ≤ ψ z := fun n ↦ by
    have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt_min : r₀ < min R (r₀ + 1 / ((n : ℝ) + 1)) :=
      lt_min (by dsimp [R]; linarith) (by linarith)
    obtain ⟨_, ⟨z, hz, rfl, hMz⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_min
    exact ⟨z, hz, csInf_le hS_bdd ⟨z, hz, rfl, hMz⟩, hr_lt, hMz⟩
  choose seq _ hseq_ge hseq_lt hseq_M using hex_seq
  obtain ⟨z₀, _, sub, hsub_mono, hsub_tend⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
    fun n ↦ mem_closedBall_zero_iff.mpr ((hseq_lt n).le.trans (min_le_left _ _))
  have hnorm_tend : Tendsto (fun n ↦ ‖seq (sub n)‖) atTop (𝓝 r₀) := by
    have hupper : Tendsto (fun n : ℕ ↦ r₀ + 1 / ((sub n : ℝ) + 1)) atTop (𝓝 r₀) := by
      simpa using (tendsto_const_nhds (x := r₀)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ hseq_ge (sub n)) (fun n ↦ (hseq_lt (sub n)).le.trans (min_le_right _ _))
  have hz₀_norm : ‖z₀‖ = r₀ :=
    tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hsub_tend) hnorm_tend
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz₀_norm.trans_lt hr₀_lt)
  have hψz₀_ge : M ≤ ψ z₀ := ge_of_tendsto
    ((hψ.continuousAt (isOpen_ball.mem_nhds hz₀_ball)).tendsto.comp hsub_tend)
    (Eventually.of_forall fun n ↦ hseq_M (sub n))
  exact ⟨z₀, hz₀_ball, fun z hz ↦ hlt_ball z (hz₀_norm ▸ hz),
    le_antisymm (hle_cb z₀ (mem_closedBall_zero_iff.mpr hz₀_norm.le)) hψz₀_ge⟩

/-- Existence of a minimal-modulus exit point where `|Complex.arg (q z)|` first reaches
`Real.pi * γ / 2` for `0 < γ < 2`. -/
theorem exists_first_arg_exit {q : ℂ → ℂ} {γ : ℝ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0)
    (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (hfail : ∃ z ∈ Metric.ball (0 : ℂ) 1, ¬ |Complex.arg (q z)| < Real.pi * γ / 2) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1,
      (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, |Complex.arg (q z)| < Real.pi * γ / 2) ∧
      |Complex.arg (q z₀)| = Real.pi * γ / 2 := by
  obtain ⟨g, hg_diff, hg0, hg_exp, _⟩ := exists_holomorphic_log_ball hq hq0 hq_ne
  have hM_pos : 0 < Real.pi * γ / 2 := by positivity [Real.pi_pos]
  have hM_lt : Real.pi * γ / 2 < Real.pi := by nlinarith [Real.pi_pos]
  have hfail_im : ∃ z ∈ Metric.ball (0 : ℂ) 1, Real.pi * γ / 2 ≤ |(g z).im| := by
    obtain ⟨z, hz, hz_not⟩ := hfail
    refine ⟨z, hz, ?_⟩
    by_contra hlt
    have him_lt : |(g z).im| < Real.pi * γ / 2 := not_le.mp hlt
    have harg : Complex.arg (q z) = (g z).im :=
      hg_exp z hz ▸ arg_exp_eq_im_of_abs_im_lt_pi (him_lt.trans hM_lt)
    exact hz_not (harg ▸ him_lt)
  have hcont_im : ContinuousOn (fun z ↦ |(g z).im|) (Metric.ball 0 1) :=
    continuous_abs.comp_continuousOn
      (Complex.continuous_im.comp_continuousOn hg_diff.continuousOn)
  obtain ⟨z₀, hz₀, hlt, heq⟩ :=
    exists_first_exit_radius hcont_im (by simpa [hg0] using hM_pos) hfail_im
  refine ⟨z₀, hz₀, fun z hz ↦ ?_, ?_⟩
  · have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball (mem_ball_zero_iff.mp hz₀).le hz
    rw [← hg_exp z hz1, arg_exp_eq_im_of_abs_im_lt_pi ((hlt z hz).trans hM_lt)]
    exact hlt z hz
  · rw [← hg_exp z₀ hz₀, arg_exp_eq_im_of_abs_im_lt_pi (heq.trans_lt hM_lt), heq]

private lemma analyticOrderAt_exp_sub_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) :
    analyticOrderAt (fun z ↦ Complex.exp (g z) - 1) 0 = analyticOrderAt g 0 := by
  have hdslope_an : AnalyticAt ℂ (fun z ↦ dslope Complex.exp 0 (g z)) 0 :=
    ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds trivial) |>.mpr
      Complex.differentiable_exp.differentiableOn).analyticAt
      (isOpen_univ.mem_nhds trivial)).comp_of_eq hg hg0
  have hdslope_ne : dslope Complex.exp 0 (g 0) ≠ 0 := by
    rw [hg0, dslope_same, Complex.deriv_exp, Complex.exp_zero]
    exact one_ne_zero
  have hfn : (fun z ↦ Complex.exp (g z) - 1) = g * fun z ↦ dslope Complex.exp 0 (g z) := by
    ext z
    have hs := sub_smul_dslope Complex.exp 0 (g z)
    rw [sub_zero, smul_eq_mul, Complex.exp_zero] at hs
    exact hs.symm
  rw [hfn, analyticOrderAt_mul hg hdslope_an, hdslope_an.analyticOrderAt_eq_zero.mpr hdslope_ne,
    add_zero]

private lemma natCast_le_analyticOrderAt_sub_one_iff {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 1) :
    (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ f z - 1) 0 ↔
      ∀ j, 1 ≤ j → j < m → iteratedDeriv j f 0 = 0 := by
  have hsub_an : AnalyticAt ℂ (fun z ↦ f z - 1) 0 := hf.sub analyticAt_const
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub_an]
  have hsub : ∀ j, iteratedDeriv j (fun z ↦ f z - 1) 0 =
      iteratedDeriv j f 0 - iteratedDeriv j (fun _ : ℂ ↦ (1 : ℂ)) 0 := fun j ↦
    iteratedDeriv_fun_sub hf.contDiffAt contDiffAt_const
  refine ⟨fun h j hj1 hjm ↦ ?_, fun h j hjm ↦ ?_⟩
  · have h0 := h j hjm
    rw [hsub j] at h0
    cases j with
    | zero => omega
    | succ j' => simpa [iteratedDeriv_succ', deriv_const'] using h0
  · rw [hsub j]
    cases j with
    | zero => simp [hf0]
    | succ j' =>
      rw [h (j' + 1) (Nat.succ_pos j') hjm, iteratedDeriv_succ', deriv_const']
      simp

/-- Nunokawa's argument lemma (unrestricted continuous-branch form for all `γ > 0`): let `q` be
holomorphic on `Metric.ball 0 1` with `q 0 = 1` and `iteratedDeriv j q 0 = 0` for `1 ≤ j < m`
(`1 ≤ m`), and let `g` be its holomorphic logarithm on `Metric.ball 0 1` with `g 0 = 0` and
`Complex.exp (g z) = q z` (so `(g z).im` is the continuous branch of `arg (q z)` normalized at `0`).
If `0 < γ` and `z₀ ∈ Metric.ball 0 1` satisfies `|(g z).im| < Real.pi * γ / 2` for all
`z ∈ Metric.ball 0 ‖z₀‖` and `|(g z₀).im| = Real.pi * γ / 2`, then setting `a := ‖q z₀‖ ^ (1 / γ)`
we have `0 < a`, `Complex.exp (g z₀ / (γ : ℂ)) = ± i * a`, and there exists `k : ℝ` with
`m * (a + a⁻¹) / 2 ≤ k`, `(a + a⁻¹) / 2 ≤ k`, `1 ≤ k`, and
`z₀ * deriv q z₀ / q z₀ = (2 * k * (g z₀).im / Real.pi) * Complex.I`. -/
theorem nunokawa_arg_lemma {q g : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hq_vanish : ∀ j, 1 ≤ j → j < m → iteratedDeriv j q 0 = 0)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (hg_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (g z) = q z)
    {γ : ℝ} (hγ0 : 0 < γ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (harg_lt : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, |(g z).im| < Real.pi * γ / 2)
    (harg_eq : |(g z₀).im| = Real.pi * γ / 2) :
    ∃ k : ℝ,
      let a : ℝ := ‖q z₀‖ ^ (1 / γ)
      0 < a ∧
      (Complex.exp (g z₀ / (γ : ℂ)) = (a : ℂ) * Complex.I ∨
        Complex.exp (g z₀ / (γ : ℂ)) = -((a : ℂ) * Complex.I)) ∧
      (m : ℝ) * (a + a⁻¹) / 2 ≤ k ∧ (a + a⁻¹) / 2 ≤ k ∧ 1 ≤ k ∧
      z₀ * deriv q z₀ / q z₀ =
        ((2 * k * (g z₀).im / Real.pi : ℝ) : ℂ) * Complex.I := by
  have hg_deriv : deriv g z₀ = deriv q z₀ / q z₀ := by
    simpa [logDeriv_apply] using
      TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hg (fun w hw ↦ hg_exp w hw) hz₀
  let p : ℂ → ℂ := fun z ↦ Complex.exp (((1 / γ : ℝ) : ℂ) * g z)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hg.const_mul (((1 / γ : ℝ) : ℂ))).cexp
  have hp0 : p 0 = 1 := by simp [p, hg0]
  have hp_vanish : ∀ j, 1 ≤ j → j < m → iteratedDeriv j p 0 = 0 := by
    have han_q : AnalyticAt ℂ q 0 := hq.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have han_g : AnalyticAt ℂ g 0 :=
      hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have han_p : AnalyticAt ℂ p 0 :=
      hp_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [← natCast_le_analyticOrderAt_sub_one_iff han_p hp0]
    have hord_q : (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ q z - 1) 0 :=
      (natCast_le_analyticOrderAt_sub_one_iff han_q hq0).mpr hq_vanish
    have hev_q : (fun z ↦ q z - 1) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ Complex.exp (g z) - 1) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      rw [hg_exp z hz]
    have hord_g : (m : ℕ∞) ≤ analyticOrderAt g 0 := by
      rwa [analyticOrderAt_congr hev_q, analyticOrderAt_exp_sub_one han_g hg0] at hord_q
    have hcg_an : AnalyticAt ℂ (fun z ↦ ((1 / γ : ℝ) : ℂ) * g z) 0 := analyticAt_const.mul han_g
    have hcg_ord : analyticOrderAt (fun z ↦ ((1 / γ : ℝ) : ℂ) * g z) 0 = analyticOrderAt g 0 := by
      have hprod : (fun z ↦ ((1 / γ : ℝ) : ℂ) * g z) = (fun _ ↦ ((1 / γ : ℝ) : ℂ)) * g := rfl
      rw [hprod, analyticOrderAt_mul analyticAt_const han_g,
        analyticAt_const.analyticOrderAt_eq_zero.mpr
          (Complex.ofReal_ne_zero.mpr (one_div_pos.mpr hγ0).ne'), zero_add]
    rw [show (fun z ↦ p z - 1) = fun z ↦ Complex.exp (((1 / γ : ℝ) : ℂ) * g z) - 1 from rfl,
      analyticOrderAt_exp_sub_one hcg_an (by simp [hg0]), hcg_ord]
    exact hord_g
  have hp_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re := fun z hz ↦ by
    dsimp [p]
    rw [Complex.exp_re, Complex.im_ofReal_mul]
    have hlt : |(1 / γ) * (g z).im| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hγ0), one_div, inv_mul_lt_iff₀ hγ0]
      linarith [harg_lt z hz]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt))
  have hp_re_z₀ : (p z₀).re = 0 := by
    dsimp [p]
    rw [Complex.exp_re, Complex.im_ofReal_mul]
    rcases eq_or_eq_neg_of_abs_eq harg_eq with hpos | hneg
    · rw [hpos, show (1 / γ) * (Real.pi * γ / 2) = Real.pi / 2 by field_simp [hγ0.ne'],
        Real.cos_pi_div_two, mul_zero]
    · rw [hneg, show (1 / γ) * -(Real.pi * γ / 2) = -(Real.pi / 2) by field_simp [hγ0.ne'],
        Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hp_ne_z₀ : p z₀ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨c, hc_eq, hpz₀_cases, hc_pos, hc_neg⟩ :=
    Complex.nunokawa_lemma hm hp_diff hp0 hp_vanish hz₀ hp_re_pos hp_re_z₀ hp_ne_z₀
  have hp_deriv : deriv p z₀ = p z₀ * (((1 / γ : ℝ) : ℂ) * deriv g z₀) :=
    ((Complex.hasDerivAt_exp _).comp z₀
      ((hg.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt.const_mul _)).deriv
  have hlog_rel : z₀ * deriv q z₀ / q z₀ = ((γ * c : ℝ) : ℂ) * Complex.I := by
    rw [hp_deriv, hg_deriv] at hc_eq
    have hcalc : ((1 / γ : ℝ) : ℂ) * (z₀ * deriv q z₀ / q z₀) = (c : ℂ) * Complex.I := by
      have h1 : z₀ * (p z₀ * (((1 / γ : ℝ) : ℂ) * (deriv q z₀ / q z₀))) / p z₀ =
          ((1 / γ : ℝ) : ℂ) * (z₀ * deriv q z₀ / q z₀) := by field_simp [hp_ne_z₀]
      exact h1 ▸ hc_eq
    have h2 := congrArg ((γ : ℂ) * ·) hcalc
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hγ0.ne', Complex.ofReal_one,
      one_mul] at h2
    rw [h2, Complex.ofReal_mul]; ring
  have hp_z₀_div : Complex.exp (g z₀ / (γ : ℂ)) = p z₀ := by
    dsimp [p]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div_mul_eq_div]
  have ha_eq : ‖p z₀‖ = ‖q z₀‖ ^ (1 / γ) := by
    dsimp [p]
    rw [Complex.norm_exp, Complex.re_ofReal_mul, ← hg_exp z₀ hz₀, Complex.norm_exp,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  set a : ℝ := ‖q z₀‖ ^ (1 / γ)
  have ha_pos : 0 < a := ha_eq ▸ norm_pos_iff.mpr hp_ne_z₀
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hhalf_le : (a + a⁻¹) / 2 ≤ (m : ℝ) * (a + a⁻¹) / 2 := by
    have ha_sum_pos : 0 < a + a⁻¹ := add_pos ha_pos (inv_pos.mpr ha_pos)
    nlinarith
  have hpow_cases : Complex.exp (g z₀ / (γ : ℂ)) = (a : ℂ) * Complex.I ∨
      Complex.exp (g z₀ / (γ : ℂ)) = -((a : ℂ) * Complex.I) := by
    rwa [hp_z₀_div, ← ha_eq]
  rcases eq_or_eq_neg_of_abs_eq harg_eq with hpos | hneg
  · have hp_im_pos : 0 < (p z₀).im := by
      dsimp [p]
      rw [Complex.exp_im, Complex.im_ofReal_mul, hpos,
        show (1 / γ) * (Real.pi * γ / 2) = Real.pi / 2 by field_simp [hγ0.ne'],
        Real.sin_pi_div_two, mul_one]
      exact Real.exp_pos _
    have hpz₀_eq : p z₀ = (‖p z₀‖ : ℂ) * Complex.I := hpz₀_cases.resolve_right fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [norm_nonneg (p z₀)]
    obtain ⟨hck, hcm⟩ := hc_pos hpz₀_eq
    rw [ha_eq] at hck hcm
    refine ⟨c, ha_pos, hpow_cases, by linarith, by linarith, by linarith, ?_⟩
    rw [hlog_rel, hpos]
    congr 1
    exact_mod_cast (by field_simp [Real.pi_pos.ne'] : γ * c = 2 * c * (Real.pi * γ / 2) / Real.pi)
  · have hp_im_neg : (p z₀).im < 0 := by
      dsimp [p]
      rw [Complex.exp_im, Complex.im_ofReal_mul, hneg,
        show (1 / γ) * -(Real.pi * γ / 2) = -(Real.pi / 2) by field_simp [hγ0.ne'],
        Real.sin_neg, Real.sin_pi_div_two, mul_neg_one]
      linarith [Real.exp_pos (((1 / γ : ℝ) : ℂ) * g z₀).re]
    have hpz₀_eq : p z₀ = -((‖p z₀‖ : ℂ) * Complex.I) := hpz₀_cases.resolve_left fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [norm_nonneg (p z₀)]
    obtain ⟨hck, hcm⟩ := hc_neg hpz₀_eq
    rw [ha_eq] at hck hcm
    refine ⟨-c, ha_pos, hpow_cases, by linarith, by linarith, by linarith, ?_⟩
    rw [hlog_rel, hneg]
    congr 1
    exact_mod_cast
      (by field_simp [Real.pi_pos.ne'] : γ * c = 2 * (-c) * -(Real.pi * γ / 2) / Real.pi)

/-- Principal-branch specialization of `nunokawa_arg_lemma` for `0 < γ < 2`, stated directly in
terms of `Complex.arg` and principal `Complex.cpow`. -/
theorem nunokawa_arg_lemma_principal {q : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hq_vanish : ∀ j, 1 ≤ j → j < m → iteratedDeriv j q 0 = 0)
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (harg_lt : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, |Complex.arg (q z)| < Real.pi * γ / 2)
    (harg_eq : |Complex.arg (q z₀)| = Real.pi * γ / 2) :
    ∃ k : ℝ,
      let a : ℝ := ‖q z₀‖ ^ (1 / γ)
      0 < a ∧
      ((q z₀) ^ ((1 / γ : ℝ) : ℂ) = (a : ℂ) * Complex.I ∨
        (q z₀) ^ ((1 / γ : ℝ) : ℂ) = -((a : ℂ) * Complex.I)) ∧
      (m : ℝ) * (a + a⁻¹) / 2 ≤ k ∧ (a + a⁻¹) / 2 ≤ k ∧ 1 ≤ k ∧
      z₀ * deriv q z₀ / q z₀ =
        ((2 * k * Complex.arg (q z₀) / Real.pi : ℝ) : ℂ) * Complex.I := by
  have hz₀_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    rw [h0, hq0, Complex.arg_one, abs_zero] at harg_eq
    linarith [show 0 < Real.pi * γ / 2 by positivity [Real.pi_pos]]
  have hr₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  have hpi_lt : Real.pi * γ / 2 < Real.pi := by nlinarith [Real.pi_pos]
  obtain ⟨g, hg_diff, hg0, hg_exp, hg_deriv⟩ := exists_holomorphic_log_ball hq hq0 hq_ne
  have hsub_slit : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, q z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff_arg.mpr
      ⟨(abs_lt.mp ((harg_lt z hz).trans hpi_lt)).2.ne, hq_ne z (ball_subset_ball hz₀_norm.le hz)⟩
  have hg_eq_log : Set.EqOn g (fun z ↦ Complex.log (q z)) (Metric.ball 0 ‖z₀‖) := by
    have hlog_d : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖,
        HasDerivAt (fun w ↦ Complex.log (q w)) ((q z)⁻¹ * deriv q z) z := fun z hz ↦
      (Complex.hasDerivAt_log (hsub_slit z hz)).comp z
        (hq.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hz₀_norm.le hz))).hasDerivAt
    exact isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) ‖z₀‖).isPreconnected
      (hg_diff.mono (ball_subset_ball hz₀_norm.le))
      (fun z hz ↦ (hlog_d z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [hg_deriv z (ball_subset_ball hz₀_norm.le hz), (hlog_d z hz).deriv, div_eq_inv_mul])
      (mem_ball_self hr₀_pos) (by simp [hg0, hq0])
  have hg_im_lt : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, |(g z).im| < Real.pi * γ / 2 := fun z hz ↦ by
    rw [hg_eq_log hz, Complex.log_im]; exact harg_lt z hz
  have hg_im_z₀_le : |(g z₀).im| ≤ Real.pi * γ / 2 := by
    have hz₀_cl : z₀ ∈ closure (Metric.ball (0 : ℂ) ‖z₀‖) := by
      rw [closure_ball (0 : ℂ) hr₀_pos.ne']; exact mem_closedBall_zero_iff.mpr le_rfl
    have : (𝓝[Metric.ball (0 : ℂ) ‖z₀‖] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₀_cl
    have hcont : ContinuousAt (fun w ↦ |(g w).im|) z₀ :=
      continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)).continuousAt)
    exact le_of_tendsto hcont.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hg_im_lt w hw).le)
  have harg_z₀_eq : Complex.arg (q z₀) = (g z₀).im :=
    hg_exp z₀ hz₀ ▸ arg_exp_eq_im_of_abs_im_lt_pi (hg_im_z₀_le.trans_lt hpi_lt)
  have hg_im_z₀_abs : |(g z₀).im| = Real.pi * γ / 2 := by rw [← harg_z₀_eq, harg_eq]
  obtain ⟨k, ha_pos, hpow_cases, hkm, hkh, hk1, hlog_eq⟩ :=
    nunokawa_arg_lemma hm hq hq0 hq_vanish hg_diff hg0 hg_exp hγ0 hz₀ hg_im_lt hg_im_z₀_abs
  have hlog_z₀ : Complex.log (q z₀) = g z₀ := by
    apply Complex.ext
    · rw [Complex.log_re, ← hg_exp z₀ hz₀, Complex.norm_exp, Real.log_exp]
    · rw [Complex.log_im, harg_z₀_eq]
  have hcpow_eq : (q z₀) ^ ((1 / γ : ℝ) : ℂ) = Complex.exp (g z₀ / (γ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (hq_ne z₀ hz₀), hlog_z₀, Complex.ofReal_div,
      Complex.ofReal_one, mul_one_div]
  exact ⟨k, ha_pos, hcpow_eq.symm ▸ hpow_cases, hkm, hkh, hk1, harg_z₀_eq.symm ▸ hlog_eq⟩

end Lemma1

/-! ### Lemma 1.2 (`\label{l2}`) and positive-real-part propagation -/

section Lemma2

private lemma hasDerivAt_comp_mul_const {F : ℂ → ℂ} {c w : ℂ}
    (hF : DifferentiableAt ℂ F (w * c)) :
    HasDerivAt (fun u : ℂ ↦ F (u * c)) (deriv F (w * c) * c) w := by
  have hm : HasDerivAt (fun u : ℂ ↦ u * c) c w := by
    simpa using (hasDerivAt_id' w).mul_const c
  exact HasDerivAt.comp w hF.hasDerivAt hm

/-- Single-step upward propagation of positivity for `normDerivQuot`: if
`0 < (normDerivQuot p (k - 1) f z).re` on `Metric.ball 0 1`, then
`0 < (normDerivQuot p k f z).re` on `Metric.ball 0 1`. -/
theorem re_normDerivQuot_pos_of_succ {p k : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (hprev : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (normDerivQuot p (k - 1) f z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (normDerivQuot p k f z).re := by
  obtain ⟨hq_diff, _, _, _⟩ := hf.normDerivQuot_spec hkp
  set q : ℂ → ℂ := normDerivQuot p k f
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let e : ℂ → ℂ := fun w ↦ w ^ k * q (w * z)
  have htz_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg z, ht.2]
  have he_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (e (s : ℂ)).re)
        ((k : ℝ) * t ^ (k - 1) * (normDerivQuot p (k - 1) f ((t : ℂ) * z)).re) t := by
    intro t ht
    have hq_at : DifferentiableAt ℂ q ((t : ℂ) * z) :=
      hq_diff.differentiableAt (isOpen_ball.mem_nhds (htz_mem t ht))
    have hcomp : HasDerivAt (fun w : ℂ ↦ q (w * z)) (deriv q ((t : ℂ) * z) * z) (t : ℂ) :=
      hasDerivAt_comp_mul_const hq_at
    have hmul : HasDerivAt e
        ((k : ℂ) * (t : ℂ) ^ (k - 1) * q ((t : ℂ) * z) +
          (t : ℂ) ^ k * (deriv q ((t : ℂ) * z) * z)) (t : ℂ) :=
      (hasDerivAt_pow k (t : ℂ)).mul hcomp
    have hpow_rel : (t : ℂ) ^ k = (t : ℂ) ^ (k - 1) * (t : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hid := hf.normDerivQuot_succ_identity hk1 hkp ((t : ℂ) * z) (htz_mem t ht)
    have hderiv_eq : (k : ℂ) * (t : ℂ) ^ (k - 1) * q ((t : ℂ) * z) +
        (t : ℂ) ^ k * (deriv q ((t : ℂ) * z) * z) =
        (((k : ℝ) * t ^ (k - 1) : ℝ) : ℂ) * normDerivQuot p (k - 1) f ((t : ℂ) * z) := by
      rw [hpow_rel]
      calc (k : ℂ) * (t : ℂ) ^ (k - 1) * q ((t : ℂ) * z) +
            (t : ℂ) ^ (k - 1) * (t : ℂ) * (deriv q ((t : ℂ) * z) * z)
          = (t : ℂ) ^ (k - 1) * ((k : ℂ) * q ((t : ℂ) * z) +
              ((t : ℂ) * z) * deriv q ((t : ℂ) * z)) := by ring
        _ = (t : ℂ) ^ (k - 1) * ((k : ℂ) * normDerivQuot p (k - 1) f ((t : ℂ) * z)) := by rw [hid]
        _ = (((k : ℝ) * t ^ (k - 1) : ℝ) : ℂ) * normDerivQuot p (k - 1) f ((t : ℂ) * z) := by
            push_cast; ring
    simpa only [Complex.re_ofReal_mul] using (hmul.congr_deriv hderiv_eq).real_of_complex
  have hcont : ContinuousOn (fun s : ℝ ↦ (e (s : ℂ)).re) (Set.Icc 0 1) := fun t ht ↦
    (he_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (e (s : ℂ)).re)
    (fun t ↦ (k : ℝ) * t ^ (k - 1) * (normDerivQuot p (k - 1) f ((t : ℂ) * z)).re)
    zero_lt_one hcont (fun t ht ↦ he_deriv t (Ioo_subset_Icc_self ht))
  have he0 : (e 0).re = 0 := by simp [e, zero_pow (by omega : k ≠ 0)]
  have he1 : (e 1).re = (q z).re := by simp [e]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, he1, he0, sub_zero, div_one] at hslope
  rw [← hslope]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hk1) (pow_pos hc.1 (k - 1)))
    (hprev _ (htz_mem c (Ioo_subset_Icc_self hc)))

/-- Iterated positive-real-part propagation for normalized derivative quotients: if
`f ∈ IsPNormalizedAnalytic p` and `0 < (normDerivQuot p 1 f z).re` on `Metric.ball 0 1`, then
`0 < (normDerivQuot p k f z).re` for all `1 ≤ k ≤ p` and `z ∈ Metric.ball 0 1`. -/
theorem re_normDerivQuot_pos_all {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (h1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (normDerivQuot p 1 f z).re) :
    ∀ k, 1 ≤ k → k ≤ p → ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (normDerivQuot p k f z).re := by
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkp
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact h1
    · exact re_normDerivQuot_pos_of_succ hf (Nat.succ_le_succ (Nat.zero_le k)) hkp
        (ih hk_pos (Nat.le_of_succ_le hkp))

/-- Positive-real-part propagation for derivative-power quotients: if
`f ∈ IsPNormalizedAnalytic p` and `0 < (iteratedDeriv (p - 1) f z / z).re` on
`Metric.ball 0 1 \ {0}`, then `0 < (iteratedDeriv (p - k - 1) f z / z ^ (k + 1)).re` for all
`k < p` and `z ∈ Metric.ball 0 1 \ {0}`. -/
theorem re_iteratedDeriv_div_pow_pos_of_re_div_pos {p : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f)
    (h1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (iteratedDeriv (p - 1) f z / z).re) :
    ∀ k < p, ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      0 < (iteratedDeriv (p - k - 1) f z / z ^ (k + 1)).re := by
  have hq1_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (normDerivQuot p 1 f z).re := by
    obtain ⟨_, hq1_0, _, hq1_eq⟩ := hf.normDerivQuot_spec hf.one_le
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [hq1_0]
    · rw [hq1_eq z hz0, pow_one,
        show ((1 ! : ℂ) / (p ! : ℂ)) = (((1 : ℝ) / (p ! : ℝ) : ℝ) : ℂ) by simp,
        Complex.re_ofReal_mul]
      exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p))) (h1 z hz hz0)
  have hall := re_normDerivQuot_pos_all hf hq1_pos
  intro k hk z hz hz0
  have hkp : k + 1 ≤ p := Nat.succ_le_of_lt hk
  obtain ⟨_, _, _, hqk_eq⟩ := hf.normDerivQuot_spec hkp
  have hpos := hall (k + 1) (Nat.succ_pos k) hkp z hz
  rw [hqk_eq z hz0, show p - (k + 1) = p - k - 1 by omega,
    show (((k + 1)! : ℂ) / (p ! : ℂ)) = ((((k + 1)! : ℝ) / (p ! : ℝ) : ℝ) : ℂ) by simp,
    Complex.re_ofReal_mul] at hpos
  have hfac_pos : (0 : ℝ) < ((k + 1)! : ℝ) / (p ! : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))
      (Nat.cast_pos.mpr (Nat.factorial_pos p))
  exact (mul_pos_iff_of_pos_left hfac_pos).mp hpos

private lemma ratio_normDerivQuot_eq {p m : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hm1 : 1 ≤ m) (hmp : m ≤ p) {z : ℂ} (hz0 : z ≠ 0) :
    (m : ℂ) * normDerivQuot p (m - 1) f z / normDerivQuot p m f z =
      z * iteratedDeriv (p - (m - 1)) f z / iteratedDeriv (p - m) f z := by
  obtain ⟨_, _, _, hqm⟩ := hf.normDerivQuot_spec hmp
  obtain ⟨_, _, _, hqm1⟩ := hf.normDerivQuot_spec (by omega : m - 1 ≤ p)
  rw [hqm z hz0, hqm1 z hz0]
  have hp_fac : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hm1_fac : ((m - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  have hm_fac : (m ! : ℂ) = (m : ℂ) * ((m - 1)! : ℂ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_pow : z ^ m = z * z ^ (m - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm1]
  have hz_pow_ne : z ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hz0
  rw [hm_fac, hz_pow]
  by_cases hden : iteratedDeriv (p - m) f z = 0
  · simp [hden]
  · field_simp [hp_fac, hm1_fac, hmC, hz0, hz_pow_ne, hden]

private lemma normDerivQuot_step_re_pos {p m : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hm1 : 1 ≤ m) (hmp : m + 1 ≤ p)
    (hne_m : ∀ z ∈ Metric.ball (0 : ℂ) 1, normDerivQuot p m f z ≠ 0)
    (hre_m : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < ((m : ℂ) * normDerivQuot p (m - 1) f z / normDerivQuot p m f z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      normDerivQuot p (m + 1) f z ≠ 0 ∧
        0 < (((m + 1 : ℕ) : ℂ) * normDerivQuot p m f z / normDerivQuot p (m + 1) f z).re := by
  let q₁ : ℂ → ℂ := normDerivQuot p m f
  let q₂ : ℂ → ℂ := normDerivQuot p (m + 1) f
  let Q : ℂ → ℂ := fun z ↦ (m : ℂ) * normDerivQuot p (m - 1) f z / q₁ z
  let h : ℂ → ℂ := fun z ↦ q₂ z / q₁ z
  obtain ⟨hq₁_diff, hq₁_0, _, _⟩ := hf.normDerivQuot_spec (by omega : m ≤ p)
  obtain ⟨hq₂_diff, hq₂_0, _, _⟩ := hf.normDerivQuot_spec hmp
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := hq₂_diff.div hq₁_diff hne_m
  have hh0 : h 0 = 1 := by simp [h, q₁, q₂, hq₁_0, hq₂_0]
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + Q z) * h z + z * deriv h z = ((m + 1 : ℕ) : ℂ) := by
    intro z hz
    have hq₁_ne : q₁ z ≠ 0 := hne_m z hz
    have hdh : deriv h z = (deriv q₂ z * q₁ z - q₂ z * deriv q₁ z) / (q₁ z) ^ 2 :=
      ((hq₂_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.div
        (hq₁_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt hq₁_ne).deriv
    have hid1 := hf.normDerivQuot_succ_identity hm1 (by omega : m ≤ p) z hz
    have hid2 := hf.normDerivQuot_succ_identity (Nat.succ_pos m) hmp z hz
    dsimp [h, Q]
    rw [hdh]
    change (1 + (m : ℂ) * normDerivQuot p (m - 1) f z / q₁ z) * (q₂ z / q₁ z) +
        z * ((deriv q₂ z * q₁ z - q₂ z * deriv q₁ z) / (q₁ z) ^ 2) = ((m + 1 : ℕ) : ℂ)
    field_simp [hq₁_ne]
    push_cast at hid2 ⊢
    linear_combination q₁ z * hid2 + q₂ z * (-hid1)
  have hh_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (h z).re := by
    by_contra hnot
    push Not at hnot
    have hfail : ∃ z ∈ Metric.ball (0 : ℂ) 1, (0 : ℝ) ≤ -(h z).re := by
      obtain ⟨z, hz, hle⟩ := hnot; exact ⟨z, hz, neg_nonneg.mpr hle⟩
    have hcont : ContinuousOn (fun z ↦ -(h z).re) (Metric.ball 0 1) :=
      (Complex.continuous_re.comp_continuousOn hh_diff.continuousOn).neg
    obtain ⟨z₀, hz₀, hlt, heq⟩ := exists_first_exit_radius hcont (by simp [hh0]) hfail
    have hh_pos_ball : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (h z).re := fun z hz ↦ by
      linarith [hlt z hz]
    have hh_re_z₀ : (h z₀).re = 0 := by linarith
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      rw [h0, hh0, Complex.one_re] at hh_re_z₀; norm_num at hh_re_z₀
    by_cases hz₀_zero : h z₀ = 0
    · have hzd : z₀ * deriv h z₀ = ((m + 1 : ℕ) : ℂ) := by
        have h := hode z₀ hz₀; rw [hz₀_zero, mul_zero, zero_add] at h; exact h
      have hzd_re : (z₀ * deriv h z₀).re = (m : ℝ) + 1 := by rw [hzd]; simp
      have hh_at : DifferentiableAt ℂ h (1 * z₀) := by
        simpa using hh_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)
      have he_at : HasDerivAt (fun w : ℂ ↦ h (w * z₀)) (z₀ * deriv h z₀) 1 :=
        (hasDerivAt_comp_mul_const hh_at).congr_deriv (by rw [one_mul, mul_comm])
      have htend : Tendsto (slope (fun t : ℝ ↦ (h ((t : ℂ) * z₀)).re) 1)
          (𝓝[<] (1 : ℝ)) (𝓝 (z₀ * deriv h z₀).re) :=
        (hasDerivAt_iff_tendsto_slope.mp he_at.real_of_complex).mono_left (nhdsLT_le_nhdsNE 1)
      have hnonpos : ∀ᶠ t in 𝓝[<] (1 : ℝ),
          slope (fun s : ℝ ↦ (h ((s : ℂ) * z₀)).re) 1 t ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have htz_mem : (t : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) ‖z₀‖ := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          nlinarith [norm_pos_iff.mpr hz₀_ne, ht.2]
        rw [slope_def_field, Complex.ofReal_one, one_mul, hh_re_z₀, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hh_pos_ball _ htz_mem).le (by linarith [ht.2])
      linarith [le_of_tendsto htend hnonpos, Nat.cast_nonneg (α := ℝ) m]
    · obtain ⟨c, hc_eq, _, _, _⟩ := Complex.nunokawa_lemma (le_rfl : 1 ≤ 1) hh_diff hh0
        (fun _ _ hklt ↦ by omega) hz₀ hh_pos_ball hh_re_z₀ hz₀_zero
      have hdiv : 1 + Q z₀ + z₀ * deriv h z₀ / h z₀ = ((m + 1 : ℕ) : ℂ) / h z₀ := by
        have h := hode z₀ hz₀; field_simp [hz₀_zero] at h ⊢; linear_combination h
      have hre_eq := congrArg Complex.re hdiv
      rw [hc_eq] at hre_eq
      have hrhs_re : (((m + 1 : ℕ) : ℂ) / h z₀).re = 0 := by
        rw [Complex.div_re]; simp [hh_re_z₀]
      have hlhs_re : (1 + Q z₀ + (c : ℂ) * Complex.I).re = 1 + (Q z₀).re := by simp
      rw [hlhs_re, hrhs_re] at hre_eq
      linarith [hre_m z₀ hz₀]
  intro z hz
  have hh_pos := hh_re_pos z hz
  have hh_ne : h z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hh_pos; exact lt_irrefl 0 hh_pos
  refine ⟨fun h0 ↦ hh_ne (by simp [h, q₂, h0]), ?_⟩
  have hrel : ((m + 1 : ℕ) : ℂ) * q₁ z / q₂ z = ((m + 1 : ℕ) : ℂ) / h z := by
    dsimp [h]; rw [div_div_eq_mul_div]
  rw [hrel, Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hh_pos)
    (Complex.normSq_pos.mpr hh_ne)

/-- Downward propagation of positive-real-part logarithmic derivative ratios: if
`f ∈ IsPNormalizedAnalytic p`, `iteratedDeriv (p - 1) f z ≠ 0`, and
`0 < (z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z).re` for all
`z ∈ Metric.ball 0 1 \ {0}`, then for every `k` with `1 ≤ k ≤ p` and every
`z ∈ Metric.ball 0 1 \ {0}`, we have `iteratedDeriv (k - 1) f z ≠ 0` and
`0 < (z * iteratedDeriv k f z / iteratedDeriv (k - 1) f z).re`. -/
theorem nunokawa_tsukuba_lemma5 {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (hne_top : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → iteratedDeriv (p - 1) f z ≠ 0)
    (hre_top : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      0 < (z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z).re) :
    ∀ k, 1 ≤ k → k ≤ p →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        iteratedDeriv (k - 1) f z ≠ 0 ∧
          0 < (z * iteratedDeriv k f z / iteratedDeriv (k - 1) f z).re := by
  have hbase : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      normDerivQuot p 1 f z ≠ 0 ∧
        0 < ((1 : ℂ) * normDerivQuot p 0 f z / normDerivQuot p 1 f z).re := by
    obtain ⟨_, hq1_0, _, hq1_eq⟩ := hf.normDerivQuot_spec hf.one_le
    obtain ⟨_, hq0_0, _, _⟩ := hf.normDerivQuot_spec (Nat.zero_le p)
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [hq1_0, hq0_0]
    · have hq1_ne : normDerivQuot p 1 f z ≠ 0 := by
        rw [hq1_eq z hz0, pow_one]
        exact mul_ne_zero
          (div_ne_zero (by simp) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)))
          (div_ne_zero (hne_top z hz hz0) hz0)
      refine ⟨hq1_ne, ?_⟩
      have hrat := ratio_normDerivQuot_eq hf le_rfl hf.one_le hz0
      rw [Nat.sub_self, Nat.sub_zero, Nat.cast_one] at hrat
      rw [hrat]
      exact hre_top z hz hz0
  have hind : ∀ m, 1 ≤ m → m ≤ p → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      normDerivQuot p m f z ≠ 0 ∧
        0 < ((m : ℂ) * normDerivQuot p (m - 1) f z / normDerivQuot p m f z).re := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmp
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simpa using hbase
      · have hprev := ih hm_pos (Nat.le_of_succ_le hmp)
        exact normDerivQuot_step_re_pos hf hm_pos hmp
          (fun z hz ↦ (hprev z hz).1) (fun z hz ↦ (hprev z hz).2)
  intro k hk1 hkp z hz hz0
  set m : ℕ := p + 1 - k
  have hm1 : 1 ≤ m := by omega
  have hmp : m ≤ p := by omega
  obtain ⟨hqm_ne, hre_m⟩ := hind m hm1 hmp z hz
  obtain ⟨_, _, hfac_m, _⟩ := hf.normDerivQuot_spec hmp
  have hsub1 : p - m = k - 1 := by omega
  have hsub2 : p - (m - 1) = k := by omega
  have hne_k : iteratedDeriv (k - 1) f z ≠ 0 := by
    rw [← hsub1, hfac_m z]
    exact mul_ne_zero
      (mul_ne_zero
        (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
        (pow_ne_zero m hz0))
      hqm_ne
  refine ⟨hne_k, ?_⟩
  have hrat := ratio_normDerivQuot_eq hf hm1 hmp hz0
  rw [hsub1, hsub2] at hrat
  rwa [← hrat]

end Lemma2

end Papers.arxiv_2605_18590
