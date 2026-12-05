module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06239.LocalAsymptotics
public import Papers.arxiv_2604_06239.PeriodPolynomial

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Proof of the Domb Apéry-Limit, the Domb Sum, and the Ramanujan Machine Conjecture Z2

Completes the proofs of all main theorems and final remarks in Sections 1, 2, 3, and 6 of Alex
Shvets's paper *"The Domb Apéry-limit and a proof of the Ramanujan Machine conjecture Z2"*
(`arXiv:2604.06239`) under standard Lean axioms:

1. **Meromorphic functional equation of $L^*$ and branching ratio**:
   punctured-neighborhood meromorphic equality for the completed $L^*$-functional equation at every
   $s \in \mathbb{C}$, explicit evaluation $\beta_1 / \alpha_1 = \frac{7}{24}\zeta(3)$ and
   $\beta_1 = -\frac{7}{6\pi}\zeta(3)$, and closed-constant coefficient asymptotics for $D_n$ and
   $B_n$.
2. **Domb Apéry-limit**: unconditional convergence $\lim_{n \to \infty} B_n / D_n =
   \frac{7}{24}\zeta(3)$ over `ℝ` and `ℂ`, both for `dombCompanion` and for any rational sequence
   satisfying the recurrence and initial conditions $B_0 = 0$, $B_1 = 1$.
3. **Cohen's Domb sum**: unconditional `HasSum` and `tsum` identities
   $\sum_{n \ge 1} \frac{64^n}{n^3 D_n D_{n-1}} = \frac{56}{3}\zeta(3)$ in shifted `ℕ`, subtype
   `{n : ℕ // 1 ≤ n}`, and complex forms.
4. **Ramanujan Machine continued-fraction conjecture Z2**: convergence of both Mathlib convergent
   sequences (`convs` and `convs'`) of `ramanujanZ2ContFract` (as well as rational-cast
   convergents of `ramanujanZ2ContFractRat`) to $\frac{12}{7\zeta(3)}$.
5. **Non-CM-value remark at $\tau_*$**: strict inequality $E(\tau_*) < \frac{7}{24}\zeta(3) =
   -L(g, 3)$, disproving the naive identity $E(\tau_*) = -L(g, 3)$ and showing $E'(\tau_*) \ne 0$.

## Main declarations

- `dombLStar_funcEq_nhdsNE`, `dombBeta1_div_dombAlpha1_eq_zeta`,
  `dombBeta1_re_div_dombAlpha1_re_eq_zeta`, `dombBeta1_eq`, `dombBeta1_re`,
  `isEquivalent_dombNumber_closed`, `isEquivalent_dombNumber_real_closed`,
  `isEquivalent_dombCompanion_closed`, `isEquivalent_dombCompanion_real_closed`.
- `tendsto_dombCompanion_div_dombNumber_real`, `tendsto_dombCompanion_div_dombNumber`,
  `eq_dombCompanion_of_recurrence`, `tendsto_div_dombNumber_of_recurrence_real`,
  `tendsto_div_dombNumber_of_recurrence`.
- `hasSum_domb_series`, `tsum_domb_series`, `hasSum_domb_series_subtype`,
  `tsum_domb_series_subtype`, `hasSum_domb_series_complex`, `tsum_domb_series_complex`.
- `ramanujanZ2PartDen_one`, `ramanujanZ2PartDen_two`, `ramanujanZ2PartDen_three`,
  `ramanujanZ2NumSeq_div_ramanujanZ2DenSeq`, `ramanujanZ2ContFractRat_convs_cast`,
  `tendsto_ramanujanZ2ContFract_convs`, `tendsto_ramanujanZ2ContFract_convs'`,
  `tendsto_ramanujanZ2ContFractRat_convs`.
- `dombCompanion_div_dombNumber_lt_zeta`, `dombEichler_dombTauStar_im`,
  `dombEichler_dombTauStar_re_lt`, `dombEichler_dombTauStar_ne_neg_dombGLFunction_three`,
  `deriv_dombEichler_dombTauStar_ne_zero`.

## Source correspondence

- `domb_apery_lim.tex`,
  `\eqref{eq:main-limit-intro}`, `\eqref{eq:B-recurrence-intro}`, and Section 6 (lines 105–115,
  736–756):
  `dombBeta1_div_dombAlpha1_eq_zeta`, `tendsto_dombCompanion_div_dombNumber_real`,
  `tendsto_dombCompanion_div_dombNumber`, `eq_dombCompanion_of_recurrence`,
  `tendsto_div_dombNumber_of_recurrence_real`, `tendsto_div_dombNumber_of_recurrence`.
- `domb_apery_lim.tex`,
  `\eqref{eq:cohen-intro}`, and lines 197–202:
  `hasSum_domb_series`, `tsum_domb_series`, `hasSum_domb_series_subtype`,
  `tsum_domb_series_subtype`, `hasSum_domb_series_complex`, `tsum_domb_series_complex`.
- `domb_apery_lim.tex`,
  `\eqref{eq:convergent-ratio}`, and lines 124–137, 256–265:
  `ramanujanZ2PartDen_one`, `ramanujanZ2PartDen_two`, `ramanujanZ2PartDen_three`,
  `ramanujanZ2NumSeq_div_ramanujanZ2DenSeq`, `tendsto_ramanujanZ2ContFract_convs`,
  `tendsto_ramanujanZ2ContFract_convs'`, `tendsto_ramanujanZ2ContFractRat_convs`.
- `domb_apery_lim.tex`, `\eqref{eq:Lstar-fe}` (line 397):
  `dombLStar_funcEq_nhdsNE`.
- `domb_apery_lim.tex`, Remark in Section 6 (lines 758–764):
  `dombEichler_dombTauStar_re_lt`, `dombEichler_dombTauStar_ne_neg_dombGLFunction_three`,
  `deriv_dombEichler_dombTauStar_ne_zero`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2604_06239

open UpperHalfPlane hiding I
open Asymptotics Complex Filter Metric Real Set
open scoped Asymptotics Topology

/-! ### 1. Meromorphic $L^*$-Symmetry and Branching Ratio -/

section BranchingRatio

private lemma riemannZeta_three_im : (riemannZeta 3).im = 0 := by
  have h1 : 1 < (3 : ℂ).re := by norm_num
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (3 : ℂ)) := by
    refine (Complex.summable_one_div_nat_cpow.mpr h1).comp_injective
      (fun a b h ↦ Nat.succ.inj h) |>.congr fun n ↦ ?_
    simp
  have him := Complex.imCLM.hasSum hsum.hasSum
  refine him.unique (hasSum_zero.congr_fun fun n ↦ ?_)
  simp only [Complex.imCLM_apply]
  have hcast : 1 / ((n : ℂ) + 1) ^ (3 : ℂ) = ((1 / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_im]

private lemma riemannZeta_three_eq_ofReal : riemannZeta 3 = ((riemannZeta 3).re : ℂ) :=
  Complex.ext rfl (by simp [riemannZeta_three_im])

private lemma riemannZeta_three_re_pos : 0 < (riemannZeta 3).re := by
  simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 3)

/-- Unconditional punctured-neighborhood functional equation for `dombLStar` at every $s \in
\mathbb{C}$: both sides of the completed functional equation define the exact same meromorphic germ
on `𝓝[≠] s` for every `s : ℂ`. -/
theorem dombLStar_funcEq_nhdsNE (s : ℂ) :
    (fun z : ℂ ↦ Complex.Gamma z * ((Real.pi : ℂ) / Real.sqrt 3) ^ (-z) * dombLStar (z + 3))
      =ᶠ[𝓝[≠] s]
    (fun z : ℂ ↦
      Complex.Gamma (-z - 2) * ((Real.pi : ℂ) / Real.sqrt 3) ^ (z + 2) * dombLStar (1 - z)) := by
  by_cases him : s.im = 0
  · let k : ℤ := ⌊s.re⌋
    by_cases hre : s.re = (k : ℝ)
    · have hs_eq : s = (k : ℂ) := Complex.ext (by simpa [Complex.intCast_re] using hre)
        (by simpa [Complex.intCast_im] using him)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds s one_pos)] with z hz_ne hz_ball
      refine dombLStar_funcEq fun m hm ↦ ?_
      have hkm : m ≠ k := fun hmk ↦
        Set.mem_compl_singleton_iff.mp hz_ne (by rw [hm, hs_eq, hmk])
      have hdist : (1 : ℝ) ≤ ‖(m : ℂ) - (k : ℂ)‖ := by
        rw [← Int.cast_sub, Complex.norm_intCast]
        have hsub : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr hkm)
        exact_mod_cast hsub
      have hlt : ‖z - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
      rw [hm, hs_eq] at hlt
      linarith
    · have hgt : (k : ℝ) < s.re := lt_of_le_of_ne (Int.floor_le s.re) (Ne.symm hre)
      have hlt1 : s.re < (k : ℝ) + 1 := Int.lt_floor_add_one s.re
      let δ : ℝ := min (s.re - (k : ℝ)) ((k : ℝ) + 1 - s.re)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hgt) (sub_pos.mpr hlt1)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ_pos)] with z hz_ball
      refine dombLStar_funcEq fun m hm ↦ ?_
      have hz_re : |z.re - s.re| < δ :=
        (Complex.abs_re_le_norm (z - s)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball)
      have h1 : (k : ℝ) < z.re := by
        have := (abs_lt.mp hz_re).1
        have := min_le_left (s.re - (k : ℝ)) ((k : ℝ) + 1 - s.re)
        linarith
      have h2 : z.re < (k : ℝ) + 1 := by
        have := (abs_lt.mp hz_re).2
        have := min_le_right (s.re - (k : ℝ)) ((k : ℝ) + 1 - s.re)
        linarith
      have hm_re : z.re = (m : ℝ) := by simpa using congrArg Complex.re hm
      rw [hm_re] at h1 h2
      have hk_lt : k < m := by exact_mod_cast h1
      have hm_lt : m < k + 1 := by exact_mod_cast h2
      omega
  · have him_pos : 0 < |s.im| := abs_pos.mpr him
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s him_pos)] with z hz_ball
    refine dombLStar_funcEq fun m hm ↦ ?_
    have hz_im : |z.im - s.im| < |s.im| :=
      (Complex.abs_im_le_norm (z - s)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball)
    have hm_im : z.im = 0 := by simpa using congrArg Complex.im hm
    rw [hm_im, zero_sub, abs_neg] at hz_im
    exact lt_irrefl _ hz_im

/-- Exact evaluation of the singular branching ratio:
$\frac{\beta_1}{\alpha_1} = \frac{7}{24}\zeta(3)$. -/
theorem dombBeta1_div_dombAlpha1_eq_zeta :
    dombBeta1 / dombAlpha1 = (7 / 24 : ℂ) * riemannZeta 3 :=
  dombBeta1_div_dombAlpha1_eq_dombEichler_add.trans dombEichler_dombTauStar_add_deriv

/-- Real-part form of the singular branching ratio:
$\frac{\mathrm{Re}\,\beta_1}{\mathrm{Re}\,\alpha_1} = \frac{7}{24}\mathrm{Re}\,\zeta(3)$. -/
theorem dombBeta1_re_div_dombAlpha1_re_eq_zeta :
    dombBeta1.re / dombAlpha1.re = 7 / 24 * (riemannZeta 3).re := by
  have hb : dombBeta1 = (dombBeta1.re : ℂ) := Complex.ext rfl dombBeta1_im
  have ha : dombAlpha1 = (dombAlpha1.re : ℂ) := Complex.ext rfl dombAlpha1_im
  have heq := congrArg Complex.re dombBeta1_div_dombAlpha1_eq_zeta
  conv_lhs at heq => rw [hb, ha, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [riemannZeta_three_eq_ofReal, show (7 / 24 : ℂ) = ((7 / 24 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re] at heq
  exact heq

/-- Explicit evaluation $\beta_1 = -\frac{7}{6\pi}\zeta(3)$ of the companion square-root
coefficient. -/
theorem dombBeta1_eq :
    dombBeta1 = -(7 / (6 * (Real.pi : ℂ))) * riemannZeta 3 := by
  have hdiv := dombBeta1_div_dombAlpha1_eq_zeta
  rw [div_eq_iff dombAlpha1_ne_zero, dombAlpha1_eq] at hdiv
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hdiv]
  field_simp [hpi]
  ring

/-- Real part $\mathrm{Re}\,\beta_1 = -\frac{7}{6\pi}\mathrm{Re}\,\zeta(3)$. -/
theorem dombBeta1_re :
    dombBeta1.re = -(7 / (6 * Real.pi)) * (riemannZeta 3).re := by
  conv_lhs => rw [dombBeta1_eq, riemannZeta_three_eq_ofReal]
  have hcast : -(7 / (6 * (Real.pi : ℂ))) * ((riemannZeta 3).re : ℂ) =
      ((-(7 / (6 * Real.pi)) * (riemannZeta 3).re : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

/-- Closed-constant asymptotic equivalence $D_n \sim \frac{2}{\pi \sqrt{\pi}} 16^n n^{-3/2}$ over
`ℂ`. -/
theorem isEquivalent_dombNumber_closed :
    (fun n : ℕ ↦ (dombNumber n : ℂ)) ~[atTop]
      (fun n : ℕ ↦ 2 / ((Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * (16 : ℂ) ^ n *
        (n : ℂ) ^ (-(3 / 2 : ℂ))) := by
  refine isEquivalent_dombNumber.congr_right (Eventually.of_forall fun n ↦ ?_)
  rw [dombAlpha1_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hpi, hsp]
  ring

/-- Closed-constant asymptotic equivalence $D_n \sim \frac{2}{\pi \sqrt{\pi}} 16^n n^{-3/2}$ over
`ℝ`. -/
theorem isEquivalent_dombNumber_real_closed :
    (fun n : ℕ ↦ (dombNumber n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 2 / (Real.pi * Real.sqrt Real.pi) * (16 : ℝ) ^ n *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine isEquivalent_dombNumber_real.congr_right (Eventually.of_forall fun n ↦ ?_)
  rw [dombAlpha1_re]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hpi, hsp]
  ring

/-- Closed-constant asymptotic equivalence $B_n \sim \frac{7 \zeta(3)}{12 \pi \sqrt{\pi}} 16^n
n^{-3/2}$ over `ℂ`. -/
theorem isEquivalent_dombCompanion_closed :
    (fun n : ℕ ↦ (dombCompanion n : ℂ)) ~[atTop]
      (fun n : ℕ ↦ 7 * riemannZeta 3 / (12 * (Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) *
        (16 : ℂ) ^ n * (n : ℂ) ^ (-(3 / 2 : ℂ))) := by
  refine isEquivalent_dombCompanion.congr_right (Eventually.of_forall fun n ↦ ?_)
  rw [dombBeta1_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hpi, hsp]
  ring

/-- Closed-constant asymptotic equivalence $B_n \sim \frac{7\,\mathrm{Re}\,\zeta(3)}{12 \pi
\sqrt{\pi}} 16^n n^{-3/2}$ over `ℝ`. -/
theorem isEquivalent_dombCompanion_real_closed :
    (fun n : ℕ ↦ (dombCompanion n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 7 * (riemannZeta 3).re / (12 * Real.pi * Real.sqrt Real.pi) *
        (16 : ℝ) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine isEquivalent_dombCompanion_real.congr_right (Eventually.of_forall fun n ↦ ?_)
  rw [dombBeta1_re]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hpi, hsp]
  ring

end BranchingRatio

/-! ### 2. The Domb Apéry-Limit -/

section DombAperyLimit

/-- Unconditional Domb Apéry-limit over `ℝ`:
$\lim_{n \to \infty} \frac{B_n}{D_n} = \frac{7}{24}\mathrm{Re}\,\zeta(3)$. -/
theorem tendsto_dombCompanion_div_dombNumber_real :
    Tendsto (fun n : ℕ ↦ (dombCompanion n : ℝ) / (dombNumber n : ℝ)) atTop
      (𝓝 (7 / 24 * (riemannZeta 3).re)) := by
  rw [← dombBeta1_re_div_dombAlpha1_re_eq_zeta]
  exact tendsto_dombCompanion_div_dombNumber_real_eq_ratio

/-- Unconditional Domb Apéry-limit over `ℂ`:
$\lim_{n \to \infty} \frac{B_n}{D_n} = \frac{7}{24}\zeta(3)$. -/
theorem tendsto_dombCompanion_div_dombNumber :
    Tendsto (fun n : ℕ ↦ (dombCompanion n : ℂ) / (dombNumber n : ℂ)) atTop
      (𝓝 ((7 / 24 : ℂ) * riemannZeta 3)) := by
  rw [← dombBeta1_div_dombAlpha1_eq_zeta]
  exact tendsto_dombCompanion_div_dombNumber_eq_ratio

/-- Any rational sequence `B : ℕ → ℚ` satisfying $B_0 = 0$, $B_1 = 1$, and the Domb three-term
recurrence $(n+1)^3 B_{n+1} = 2(2n+1)(5n^2+5n+2) B_n - 64 n^3 B_{n-1}$ for all $n \ge 1$ coincides
with `dombCompanion`. -/
theorem eq_dombCompanion_of_recurrence {B : ℕ → ℚ} (h0 : B 0 = 0) (h1 : B 1 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℚ) ^ 3) * B (n + 1) =
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * B n -
          64 * ((n : ℚ) ^ 3) * B (n - 1)) :
    B = dombCompanion := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | m
    · simp [h0]
    · simp [h1]
    · have hB := hrec (m + 1) (Nat.succ_pos m)
      have hC := dombCompanion_recurrence (show 1 ≤ m + 1 from Nat.succ_pos m)
      rw [Nat.add_sub_cancel, ih (m + 1) (by omega), ih m (by omega)] at hB
      rw [Nat.add_sub_cancel] at hC
      have hne : (((m + 1 : ℕ) : ℚ) + 1) ^ 3 ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (hB.trans hC.symm)

/-- Domb Apéry-limit over `ℝ` for any rational sequence `B : ℕ → ℚ` satisfying $B_0 = 0$,
$B_1 = 1$, and the Domb three-term recurrence for $n \ge 1$. -/
theorem tendsto_div_dombNumber_of_recurrence_real {B : ℕ → ℚ} (h0 : B 0 = 0) (h1 : B 1 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℚ) ^ 3) * B (n + 1) =
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * B n -
          64 * ((n : ℚ) ^ 3) * B (n - 1)) :
    Tendsto (fun n : ℕ ↦ (B n : ℝ) / (dombNumber n : ℝ)) atTop
      (𝓝 (7 / 24 * (riemannZeta 3).re)) := by
  rw [eq_dombCompanion_of_recurrence h0 h1 hrec]
  exact tendsto_dombCompanion_div_dombNumber_real

/-- Domb Apéry-limit over `ℂ` for any rational sequence `B : ℕ → ℚ` satisfying $B_0 = 0$,
$B_1 = 1$, and the Domb three-term recurrence for $n \ge 1$. -/
theorem tendsto_div_dombNumber_of_recurrence {B : ℕ → ℚ} (h0 : B 0 = 0) (h1 : B 1 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℚ) ^ 3) * B (n + 1) =
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * B n -
          64 * ((n : ℚ) ^ 3) * B (n - 1)) :
    Tendsto (fun n : ℕ ↦ (B n : ℂ) / (dombNumber n : ℂ)) atTop
      (𝓝 ((7 / 24 : ℂ) * riemannZeta 3)) := by
  rw [eq_dombCompanion_of_recurrence h0 h1 hrec]
  exact tendsto_dombCompanion_div_dombNumber

end DombAperyLimit

/-! ### 3. Cohen's Domb Sum -/

section DombSum

/-- Unconditional `HasSum` form of Cohen's Domb sum:
$\sum_{n=0}^\infty \frac{64^{n+1}}{(n+1)^3 D_{n+1} D_n} = \frac{56}{3}\mathrm{Re}\,\zeta(3)$. -/
theorem hasSum_domb_series :
    HasSum (fun n : ℕ ↦
        (64 : ℝ) ^ (n + 1) /
          (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)))
      (56 / 3 * (riemannZeta 3).re) :=
  domb_hasSum_of_apery_limit tendsto_dombCompanion_div_dombNumber_real

/-- Unconditional `tsum` form of Cohen's Domb sum:
$\sum_{n=0}^\infty \frac{64^{n+1}}{(n+1)^3 D_{n+1} D_n} = \frac{56}{3}\mathrm{Re}\,\zeta(3)$. -/
theorem tsum_domb_series :
    ∑' n : ℕ,
        (64 : ℝ) ^ (n + 1) /
          (((n + 1 : ℝ) ^ 3) * (dombNumber (n + 1) : ℝ) * (dombNumber n : ℝ)) =
      56 / 3 * (riemannZeta 3).re :=
  hasSum_domb_series.tsum_eq

/-- Positive-integer subtype `HasSum` form of Cohen's Domb sum:
$\sum_{n \ge 1} \frac{64^n}{n^3 D_n D_{n-1}} = \frac{56}{3}\mathrm{Re}\,\zeta(3)$. -/
theorem hasSum_domb_series_subtype :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦
        (64 : ℝ) ^ (n : ℕ) /
          (((n : ℕ) : ℝ) ^ 3 * (dombNumber n : ℝ) * (dombNumber ((n : ℕ) - 1) : ℝ)))
      (56 / 3 * (riemannZeta 3).re) := by
  let e : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ Nat.add_sub_cancel k 1
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.sub_add_cancel hn) }
  rw [← e.hasSum_iff]
  refine hasSum_domb_series.congr_fun fun k ↦ ?_
  dsimp only [e, Function.comp_apply, Equiv.coe_fn_mk]
  rw [Nat.add_sub_cancel]
  push_cast
  rfl

/-- Positive-integer subtype `tsum` form of Cohen's Domb sum:
$\sum_{n \ge 1} \frac{64^n}{n^3 D_n D_{n-1}} = \frac{56}{3}\mathrm{Re}\,\zeta(3)$. -/
theorem tsum_domb_series_subtype :
    ∑' n : {n : ℕ // 1 ≤ n},
        (64 : ℝ) ^ (n : ℕ) /
          (((n : ℕ) : ℝ) ^ 3 * (dombNumber n : ℝ) * (dombNumber ((n : ℕ) - 1) : ℝ)) =
      56 / 3 * (riemannZeta 3).re :=
  hasSum_domb_series_subtype.tsum_eq

/-- Complex `HasSum` form of Cohen's Domb sum over `{n : ℕ // 1 ≤ n}`:
$\sum_{n \ge 1} \frac{64^n}{n^3 D_n D_{n-1}} = \frac{56}{3}\zeta(3)$. -/
theorem hasSum_domb_series_complex :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦
        (64 : ℂ) ^ (n : ℕ) /
          (((n : ℕ) : ℂ) ^ 3 * (dombNumber n : ℂ) * (dombNumber ((n : ℕ) - 1) : ℂ)))
      ((56 / 3 : ℂ) * riemannZeta 3) := by
  have hc := Complex.ofRealCLM.hasSum hasSum_domb_series_subtype
  rw [riemannZeta_three_eq_ofReal]
  convert hc using 1
  · ext n
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rfl
  · simp only [Complex.ofRealCLM_apply]
    push_cast
    rfl

/-- Complex `tsum` form of Cohen's Domb sum over `{n : ℕ // 1 ≤ n}`:
$\sum_{n \ge 1} \frac{64^n}{n^3 D_n D_{n-1}} = \frac{56}{3}\zeta(3)$. -/
theorem tsum_domb_series_complex :
    ∑' n : {n : ℕ // 1 ≤ n},
        (64 : ℂ) ^ (n : ℕ) /
          (((n : ℕ) : ℂ) ^ 3 * (dombNumber n : ℂ) * (dombNumber ((n : ℕ) - 1) : ℂ)) =
      (56 / 3 : ℂ) * riemannZeta 3 :=
  hasSum_domb_series_complex.tsum_eq

end DombSum

/-! ### 4. Proof of the Ramanujan Machine Continued-Fraction Conjecture Z2 -/

section RamanujanZ2

/-- First partial denominator $a_1 = 36$. -/
@[grind =]
theorem ramanujanZ2PartDen_one : ramanujanZ2PartDen 1 = 36 := by
  norm_num [ramanujanZ2PartDen_def]

/-- Second partial denominator $a_2 = 160$. -/
@[grind =]
theorem ramanujanZ2PartDen_two : ramanujanZ2PartDen 2 = 160 := by
  norm_num [ramanujanZ2PartDen_def]

/-- Third partial denominator $a_3 = 434$. -/
@[grind =]
theorem ramanujanZ2PartDen_three : ramanujanZ2PartDen 3 = 434 := by
  norm_num [ramanujanZ2PartDen_def]

/-- Exact rational continuant-ratio identity $\frac{P_n}{Q_n} = \frac{D_{n+1}}{2 B_{n+1}}$ for all
`n : ℕ`. -/
theorem ramanujanZ2NumSeq_div_ramanujanZ2DenSeq (n : ℕ) :
    ramanujanZ2NumSeq (n : ℤ) / ramanujanZ2DenSeq (n : ℤ) =
      (dombNumber (n + 1) : ℚ) / (2 * dombCompanion (n + 1)) := by
  rw [ramanujanZ2NumSeq_eq_dombNumber, ramanujanZ2DenSeq_eq_dombCompanion]
  have hfac : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [pow_succ']
  field_simp
  ring

private lemma ramanujanZ2ContFractRat_contsAux_cast (k : ℕ) :
    ((ramanujanZ2ContFractRat.contsAux k).a : ℝ) = (ramanujanZ2ContFract.contsAux k).a ∧
      ((ramanujanZ2ContFractRat.contsAux k).b : ℝ) = (ramanujanZ2ContFract.contsAux k).b := by
  induction k using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | j
    · simp [GenContFract.contsAux]
    · simp [GenContFract.contsAux, ramanujanZ2ContFractRat_def]
    · have hs_rat : ramanujanZ2ContFractRat.s.get? j =
          some ⟨ramanujanZ2PartNum (j + 1), ramanujanZ2PartDen (j + 1)⟩ := by
        rw [ramanujanZ2ContFractRat_def]
        rfl
      have hs_real : ramanujanZ2ContFract.s.get? j =
          some ⟨(ramanujanZ2PartNum (j + 1) : ℝ), (ramanujanZ2PartDen (j + 1) : ℝ)⟩ :=
        ramanujanZ2ContFract_s_get? j
      rw [GenContFract.contsAux_recurrence hs_rat rfl rfl,
        GenContFract.contsAux_recurrence hs_real rfl rfl]
      obtain ⟨ha1, hb1⟩ := ih (j + 1) (by omega)
      obtain ⟨ha0, hb0⟩ := ih j (by omega)
      dsimp only
      push_cast
      rw [ha1, hb1, ha0, hb0]
      exact ⟨rfl, rfl⟩

/-- Agreement between the cast rational convergents of `ramanujanZ2ContFractRat` and the real
convergents of `ramanujanZ2ContFract`. -/
theorem ramanujanZ2ContFractRat_convs_cast (n : ℕ) :
    (ramanujanZ2ContFractRat.convs n : ℝ) = ramanujanZ2ContFract.convs n := by
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den]
  change (((ramanujanZ2ContFractRat.contsAux (n + 1)).a /
      (ramanujanZ2ContFractRat.contsAux (n + 1)).b : ℚ) : ℝ) =
    (ramanujanZ2ContFract.contsAux (n + 1)).a / (ramanujanZ2ContFract.contsAux (n + 1)).b
  obtain ⟨ha, hb⟩ := ramanujanZ2ContFractRat_contsAux_cast (n + 1)
  push_cast
  rw [ha, hb]

/-- Proof of the Ramanujan Machine continued-fraction conjecture Z2 (`convs` formulation):
the continuant convergents of `ramanujanZ2ContFract` converge to $\frac{12}{7\zeta(3)}$. -/
theorem tendsto_ramanujanZ2ContFract_convs :
    Tendsto ramanujanZ2ContFract.convs atTop
      (𝓝 (12 / (7 * (riemannZeta 3).re))) :=
  ramanujan_z2_of_apery_limit tendsto_dombCompanion_div_dombNumber_real

/-- Proof of the Ramanujan Machine continued-fraction conjecture Z2 (`convs'` formulation):
the nested-fraction convergents of `ramanujanZ2ContFract` converge to $\frac{12}{7\zeta(3)}$. -/
theorem tendsto_ramanujanZ2ContFract_convs' :
    Tendsto ramanujanZ2ContFract.convs' atTop
      (𝓝 (12 / (7 * (riemannZeta 3).re))) := by
  refine tendsto_ramanujanZ2ContFract_convs.congr fun n ↦ ?_
  exact ramanujanZ2ContFract_convs_eq_convs' n

/-- Proof of the Ramanujan Machine continued-fraction conjecture Z2 for the rational-valued model
`ramanujanZ2ContFractRat`. -/
theorem tendsto_ramanujanZ2ContFractRat_convs :
    Tendsto (fun n : ℕ ↦ (ramanujanZ2ContFractRat.convs n : ℝ)) atTop
      (𝓝 (12 / (7 * (riemannZeta 3).re))) := by
  refine tendsto_ramanujanZ2ContFract_convs.congr fun n ↦ ?_
  exact (ramanujanZ2ContFractRat_convs_cast n).symm

end RamanujanZ2

/-! ### 5. Non-CM-Value Behavior of $E(\tau_*)$ at the Elliptic Fixed Point -/

section NonCMRemark

/-- Strict monotonicity bound $\frac{B_n}{D_n} < \frac{7}{24}\mathrm{Re}\,\zeta(3)$ for every
`n : ℕ`. -/
theorem dombCompanion_div_dombNumber_lt_zeta (n : ℕ) :
    (dombCompanion n : ℝ) / (dombNumber n : ℝ) < 7 / 24 * (riemannZeta 3).re := by
  have hmono : StrictMono (fun k : ℕ ↦ (dombCompanion k : ℝ) / (dombNumber k : ℝ)) :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have hq := (Rat.cast_lt (K := ℝ)).mpr (dombCompanion_div_lt_succ k)
      push_cast at hq
      exact hq
  have hle : (dombCompanion (n + 1) : ℝ) / (dombNumber (n + 1) : ℝ) ≤
      7 / 24 * (riemannZeta 3).re :=
    ge_of_tendsto tendsto_dombCompanion_div_dombNumber_real
      (eventually_ge_atTop (n + 1) |>.mono fun m hm ↦ (hmono.monotone hm))
  exact (hmono (Nat.lt_succ_self n)).trans_le hle

/-- `dombEichler dombTauStar` is real (`(dombEichler dombTauStar).im = 0`). -/
theorem dombEichler_dombTauStar_im : (dombEichler dombTauStar).im = 0 := by
  have hb : (dombA dombTauStar * dombEichler dombTauStar).im = 0 := by
    rw [← dombBeta0_def]
    exact dombBeta0_im
  rw [Complex.mul_im, dombA_dombTauStar_im, zero_mul, add_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_left dombA_dombTauStar_re_pos.ne'

private lemma dombGenSeries_ofReal_re_hasSum {x : ℝ} (hx0 : 0 < x) (hx16 : x < 1 / 16) :
    HasSum (fun n : ℕ ↦ (dombNumber n : ℝ) * x ^ n) (dombGenSeries (x : ℂ)).re ∧
      HasSum (fun n : ℕ ↦ (dombCompanion n : ℝ) * x ^ n) (dombCompanionGenSeries (x : ℂ)).re := by
  have hball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 16) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact hx16
  refine ⟨?_, ?_⟩
  · refine (Complex.reCLM.hasSum (hasSum_dombGenSeries hball)).congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply]
    have hcast : (dombNumber n : ℂ) * (x : ℂ) ^ n = (((dombNumber n : ℝ) * x ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  · refine (Complex.reCLM.hasSum (hasSum_dombCompanionGenSeries hball)).congr_fun fun n ↦ ?_
    simp only [Complex.reCLM_apply]
    have hcast : (dombCompanion n : ℂ) * (x : ℂ) ^ n =
        (((dombCompanion n : ℝ) * x ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]

/-- Strict inequality $\mathrm{Re}\,E(\tau_*) < \frac{7}{24}\mathrm{Re}\,\zeta(3)$ at the order-$2$
elliptic fixed point $\tau_*$. -/
theorem dombEichler_dombTauStar_re_lt :
    (dombEichler dombTauStar).re < 7 / 24 * (riemannZeta 3).re := by
  set L : ℝ := 7 / 24 * (riemannZeta 3).re
  have hL_pos : 0 < L := by dsimp only [L]; exact mul_pos (by norm_num) riemannZeta_three_re_pos
  let z_of : ℝ → ℂ := fun t ↦ (((1 - t ^ 2) / 16 : ℝ) : ℂ)
  have hz_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, z_of t ∈ dombSlitDisc := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
    have ht0' : 0 < t := ht0
    have ht1' : t < 1 := ht1
    refine ball_one_div_sixteen_subset_dombSlitDisc ?_
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [z_of]
    rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have hz_tend : Tendsto z_of (𝓝[>] 0) (𝓝[dombSlitDisc] (1 / 16 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hz_mem⟩
    have hc : Continuous z_of := by dsimp only [z_of]; fun_prop
    have h0 : z_of 0 = (1 / 16 : ℂ) := by simp [z_of]
    rw [← h0]
    exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htend_lin : ∀ (F : ℂ → ℂ) (c₀ c₁ : ℂ),
      ((fun z : ℂ ↦ F z - c₀ - c₁ * (1 - 16 * z) ^ (1 / 2 : ℂ))
        =O[𝓝[dombSlitDisc] (1 / 16 : ℂ)] (fun z : ℂ ↦ 1 - 16 * z)) →
      Tendsto (fun t : ℝ ↦ (F (z_of t)).re) (𝓝[>] 0) (𝓝 c₀.re) := by
    intro F c₀ c₁ hO
    have hrem_zero : Tendsto (fun z : ℂ ↦ 1 - 16 * z)
        (𝓝[dombSlitDisc] (1 / 16 : ℂ)) (𝓝 0) := by
      have hc : Continuous (fun z : ℂ ↦ 1 - 16 * z) := by fun_prop
      have h0 : (fun z : ℂ ↦ 1 - 16 * z) (1 / 16 : ℂ) = 0 := by norm_num
      rw [← h0]
      exact (hc.continuousAt (x := (1 / 16 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have hrem : Tendsto (fun t : ℝ ↦
        F (z_of t) - c₀ - c₁ * (1 - 16 * z_of t) ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (hO.trans_tendsto hrem_zero).comp hz_tend
    have hsq_zero : Tendsto (fun t : ℝ ↦ c₁ * (1 - 16 * z_of t) ^ (1 / 2 : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have ht_tend : Tendsto (fun t : ℝ ↦ c₁ * (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ c₁ * (t : ℂ)) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine ht_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
      have h16 : 1 - 16 * z_of t = ((t ^ 2 : ℝ) : ℂ) := by dsimp only [z_of]; push_cast; ring
      have hsqrt : ((t ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (t : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (sq_nonneg t)]
        norm_cast
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ht0.le]
      rw [h16, hsqrt]
    have hF_c0 : Tendsto (fun t : ℝ ↦ F (z_of t)) (𝓝[>] 0) (𝓝 c₀) := by
      have hsum := (hrem.add hsq_zero).add (tendsto_const_nhds (x := c₀))
      simpa using hsum
    exact Complex.continuous_re.continuousAt.tendsto.comp hF_c0
  have hA_lim := htend_lin dombGenSeriesExt dombAlpha0 dombAlpha1 isBigO_dombGenSeriesExt_local
  have hB_lim := htend_lin dombCompanionGenSeriesExt dombBeta0 dombBeta1
    isBigO_dombCompanionGenSeriesExt_local
  have hdiff_lim : Tendsto (fun t : ℝ ↦
      L * (dombGenSeriesExt (z_of t)).re - (dombCompanionGenSeriesExt (z_of t)).re)
      (𝓝[>] 0) (𝓝 (L * dombAlpha0.re - dombBeta0.re)) :=
    (hA_lim.const_mul L).sub hB_lim
  have hge_L : ∀ᶠ t : ℝ in 𝓝[>] 0,
      L ≤ L * (dombGenSeriesExt (z_of t)).re - (dombCompanionGenSeriesExt (z_of t)).re := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t (ht0 : 0 < t) (ht1 : t < 1)
    set x : ℝ := (1 - t ^ 2) / 16
    have hx0 : 0 < x := by dsimp only [x]; nlinarith
    have hx16 : x < 1 / 16 := by dsimp only [x]; nlinarith
    have hball : (x : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 16) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact hx16
    change L ≤ L * (dombGenSeriesExt (x : ℂ)).re - (dombCompanionGenSeriesExt (x : ℂ)).re
    rw [eqOn_dombGenSeriesExt_ball hball, eqOn_dombCompanionGenSeriesExt_ball hball]
    obtain ⟨hA_sum, hB_sum⟩ := dombGenSeries_ofReal_re_hasSum hx0 hx16
    have hcomb : HasSum (fun n : ℕ ↦ (L * (dombNumber n : ℝ) - (dombCompanion n : ℝ)) * x ^ n)
        (L * (dombGenSeries (x : ℂ)).re - (dombCompanionGenSeries (x : ℂ)).re) :=
      ((hA_sum.mul_left L).sub hB_sum).congr_fun fun n ↦ by ring
    have hterm_nn : ∀ n : ℕ, 0 ≤ (L * (dombNumber n : ℝ) - (dombCompanion n : ℝ)) * x ^ n := by
      intro n
      have hlt := dombCompanion_div_dombNumber_lt_zeta n
      have hDn : (0 : ℝ) < (dombNumber n : ℝ) := Nat.cast_pos.mpr (dombNumber_pos n)
      have hsub : 0 ≤ L * (dombNumber n : ℝ) - (dombCompanion n : ℝ) := by
        have hm := (div_lt_iff₀ hDn).mp hlt
        dsimp only [L]
        linarith
      exact mul_nonneg hsub (pow_nonneg hx0.le n)
    have h0_le := le_hasSum hcomb 0 fun n _ ↦ hterm_nn n
    simpa [dombNumber_zero, dombCompanion_zero] using h0_le
  have hineq : L ≤ L * dombAlpha0.re - dombBeta0.re := ge_of_tendsto hdiff_lim hge_L
  rw [dombAlpha0_def, dombBeta0_def, Complex.mul_re, dombA_dombTauStar_im,
    dombEichler_dombTauStar_im, mul_zero, sub_zero] at hineq
  have hprod_pos : 0 < (dombA dombTauStar).re * (L - (dombEichler dombTauStar).re) := by
    linarith
  have hsub_pos : 0 < L - (dombEichler dombTauStar).re :=
    (mul_pos_iff_of_pos_left dombA_dombTauStar_re_pos).mp hprod_pos
  linarith

/-- Disproof of the naive CM-value identity $E(\tau_*) = -L(g, 3)$: at the order-$2$ elliptic
fixed point $\tau_*$, `dombEichler dombTauStar ≠ -dombGLFunction 3`. -/
theorem dombEichler_dombTauStar_ne_neg_dombGLFunction_three :
    dombEichler dombTauStar ≠ -dombGLFunction 3 := by
  intro heq
  have hre := congrArg Complex.re heq
  rw [dombGLFunction_three, neg_mul, neg_neg, riemannZeta_three_eq_ofReal,
    show (7 / 24 : ℂ) = ((7 / 24 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact dombEichler_dombTauStar_re_lt.ne hre

/-- Nonvanishing of the coordinate derivative $E'(\tau_*)$ at the order-$2$ elliptic fixed point
$\tau_*$. -/
theorem deriv_dombEichler_dombTauStar_ne_zero :
    deriv (dombEichler ∘ ofComplex) (dombTauStar : ℂ) ≠ 0 := by
  intro h0
  have hrel := dombEichler_dombTauStar_add_deriv
  rw [h0, zero_div, add_zero] at hrel
  have hre := congrArg Complex.re hrel
  rw [riemannZeta_three_eq_ofReal, show (7 / 24 : ℂ) = ((7 / 24 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact dombEichler_dombTauStar_re_lt.ne hre

end NonCMRemark

end Papers.arxiv_2604_06239

end
