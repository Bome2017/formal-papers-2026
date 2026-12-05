module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari M. Srivastava, Pradip Das, Firdoshi
   Parveen, "Sharp Bounds for Higher-Order Schippers Functionals Associated with Lune and Bean
   Domains", arXiv:2608.06667, https://arxiv.org/abs/2608.06667. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Carathéodory Coefficient Parametrizations, Cayley–Schwarz Bridges, and Fekete–Szegö Bounds

This module formalizes under standard Lean axioms the auxiliary Carathéodory theory and
Cayley–Schwarz coefficient relations from Section 2 and Section 3 of F. Parveen, P. Das, and
H. M. Srivastava (`arXiv:2608.06667`):

1. **Carathéodory Taylor expansion, coefficient bound, and rotational scaling**: convergent
   Maclaurin expansion $p(z) - 1 = \sum_{n=0}^{\infty} c_{n+1} z^{n+1}$ on `Metric.ball (0 : ℂ) 1`,
   the sharp Carathéodory bound $|c_n| \le 2$ for $n \ge 1$, and the rotational action
   $c_k(z \mapsto p(u z)) = u^k c_k(p)$ for $k = 1, 2, 3$.
2. **Cayley–Schwarz coefficient bridge up to order 4**: for $\omega = (p - 1)/(p + 1)$ and
   $p = (1 + \omega)/(1 - \omega)$ on `Metric.ball (0 : ℂ) 1`, exact formulas expressing the
   initial Schwarz Taylor coefficients $\omega_1, \omega_2, \omega_3, \omega_4$ in terms of
   $c_1, c_2, c_3, c_4$.
3. **Cho–Kowalczyk–Lecko third-order parametrization and extremal uniqueness**: the rational
   third-order extremal Carathéodory family `caratheodoryExtremalThree`, its normalized
   Carathéodory membership and exact first three Taylor coefficients, the repaired parametrization
   of $(c_1, c_2, c_3)$ over the closed unit disc, bidirectional uniqueness characterizations on
   `Metric.ball (0 : ℂ) 1` in all three boundary regimes ($|\tau_1| = 1$; $|\tau_1| < 1$ and
   $|\tau_2| = 1$; $|\tau_1| < 1$, $|\tau_2| < 1$, and $|\tau_3| = 1$), and counterexample
   witnesses refuting the unbarred factor $(1 - \tau_1^2)$ printed in the compiled source.
4. **Ma–Minda real Fekete–Szegö inequality and equality characterizations**: the piecewise real
   bound `maMindaFeketeBound`, the sharp estimate
   $|c_2 - v c_1^2| \le \mathrm{maMindaFeketeBound}(v)$ for all $v \in \mathbb{R}$, and
   bidirectional equality characterizations for $v < 0 \lor 1 < v$ (rotations of $(1 + z)/(1 - z)$)
   and for $0 < v < 1$ (rotations of $(1 + z^2)/(1 - z^2)$).

## Main declarations

- `Papers.arxiv_2608_06667.hasSum_taylorSeries_of_isNormalizedCaratheodory`,
  `Papers.arxiv_2608_06667.norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_comp_mul_one`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_comp_mul_two`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_comp_mul_three`
- `Papers.arxiv_2608_06667.isSchwarzMap_cayleySchwarzMap`,
  `Papers.arxiv_2608_06667.eq_one_add_div_one_sub_cayleySchwarzMap`,
  `Papers.arxiv_2608_06667.cayleySchwarzMap_eq_sub_one_div_add_one`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_cayleySchwarzMap_one`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_cayleySchwarzMap_two`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_cayleySchwarzMap_three`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_cayleySchwarzMap_four`
- `Papers.arxiv_2608_06667.caratheodoryExtremalThree`,
  `Papers.arxiv_2608_06667.isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_caratheodoryExtremalThree_one`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_caratheodoryExtremalThree_two`,
  `Papers.arxiv_2608_06667.taylorCoeffZero_caratheodoryExtremalThree_three`,
  `Papers.arxiv_2608_06667.exists_caratheodory_coeff_one_two_three`,
  `Papers.arxiv_2608_06667.caratheodory_coeff_one_eq_iff_eqOn_caratheodoryExtremalOne`,
  `Papers.arxiv_2608_06667.caratheodory_coeff_one_two_eq_iff_eqOn_caratheodoryExtremalTwo`,
  `Papers.arxiv_2608_06667.caratheodory_coeff_one_two_three_eq_iff_eqOn_caratheodoryExtremalThree`
- `Papers.arxiv_2608_06667.caratheodoryExtremalThree_coeff_three_ne_unbarred`,
  `Papers.arxiv_2608_06667.not_exists_isNormalizedCaratheodory_unbarred_coeff_three`
- `Papers.arxiv_2608_06667.maMindaFeketeBound`,
  `Papers.arxiv_2608_06667.norm_caratheodory_feketeSzego_real_le`,
  `Papers.arxiv_2608_06667.norm_caratheodory_feketeSzego_eq_iff_of_lt_zero_or_gt_one`,
  `Papers.arxiv_2608_06667.norm_caratheodory_feketeSzego_eq_iff_of_mem_Ioo`

## Source correspondence

In `FD_PD.tex` (`arXiv:2608.06667`):

- Section 2, equation `\label{p1}` and coefficient bound $|c_n| \le 2$ (lines 193–197):
  `hasSum_taylorSeries_of_isNormalizedCaratheodory`,
  `norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory`,
  `taylorCoeffZero_comp_mul_one`, `taylorCoeffZero_comp_mul_two`,
  `taylorCoeffZero_comp_mul_three`.
- Section 3, Cayley–Schwarz relations between $\omega_k$ and $c_k$ (lines 306, 577–582, 796–808):
  `isSchwarzMap_cayleySchwarzMap`, `eq_one_add_div_one_sub_cayleySchwarzMap`,
  `cayleySchwarzMap_eq_sub_one_div_add_one`, `taylorCoeffZero_cayleySchwarzMap_one`,
  `taylorCoeffZero_cayleySchwarzMap_two`, `taylorCoeffZero_cayleySchwarzMap_three`,
  `taylorCoeffZero_cayleySchwarzMap_four`.
- Section 2, Lemma 2.1 (`\label{L1}`, equations `\label{c1}`–`\label{c3}`, lines 201–228):
  `caratheodoryExtremalThree`, `caratheodoryExtremalThree_def`,
  `caratheodoryExtremalThree_apply`, `caratheodoryExtremalThree_zero`,
  `eqOn_one_add_div_one_sub_of_caratheodoryExtremalThree`,
  `isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `taylorCoeffZero_caratheodoryExtremalThree_one`,
  `taylorCoeffZero_caratheodoryExtremalThree_two`,
  `taylorCoeffZero_caratheodoryExtremalThree_three`,
  `exists_caratheodory_coeff_one_two_three`,
  `eqOn_caratheodoryExtremalOne_of_coeff_one`,
  `caratheodory_coeff_one_eq_iff_eqOn_caratheodoryExtremalOne`,
  `eqOn_caratheodoryExtremalTwo_of_coeff_one_two`,
  `caratheodory_coeff_one_two_eq_iff_eqOn_caratheodoryExtremalTwo`,
  `eqOn_caratheodoryExtremalThree_of_coeff_one_two_three`,
  `caratheodory_coeff_one_two_three_eq_iff_eqOn_caratheodoryExtremalThree`.
- Section 2, Lemma 2.3 (`\label{L3}`, lines 266–280):
  `maMindaFeketeBound`, `maMindaFeketeBound_def`, `maMindaFeketeBound_of_lt_zero`,
  `maMindaFeketeBound_of_mem_Icc`, `maMindaFeketeBound_of_gt_one`,
  `maMindaFeketeBound_eq_max`, `norm_caratheodory_feketeSzego_real_le`,
  `norm_caratheodory_feketeSzego_eq_iff_of_lt_zero_or_gt_one`,
  `norm_caratheodory_feketeSzego_eq_iff_of_mem_Ioo`.

## Formalization Notes

In `FD_PD.tex` (`arXiv:2608.06667`), Lemma 2.1 equation `\label{c3}` (line 208) prints
`+ 2(1 - \tau_1^2)(1 - |\tau_2|^2)\tau_3` without modulus bars on `\tau_1`. For
`\tau_1 = i / 2`, `\tau_2 = 0`, `\tau_3 = 1`, the rational extremal function of lines 221–226 has
third Taylor coefficient `-i / 4 + 3 / 2` rather than `-i / 4 + 5 / 2`, and no normalized
Carathéodory function realizes the unbarred triple `(c_1, c_2, c_3) = (i, -1 / 2, -i / 4 + 5 / 2)`.
See `caratheodoryExtremalThree_coeff_three_ne_unbarred`,
`not_exists_isNormalizedCaratheodory_unbarred_coeff_three`, and `README.md#formalization-notes`
for the repaired factor `2 * (1 - ‖τ₁‖ ^ 2) * (1 - ‖τ₂‖ ^ 2) * τ₃`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2608_06667

/-! ### 1. Carathéodory Taylor expansion, coefficient bound, and rotational scaling -/

section CaratheodoryBasic

/-- Convergent Maclaurin expansion of $p(z) - 1$ on the open unit disc `Metric.ball (0 : ℂ) 1`
for a normalized Carathéodory function $p \in \mathcal{P}$. -/
theorem hasSum_taylorSeries_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.taylorCoeffZero p (n + 1) * z ^ (n + 1)) (p z - 1) := by
  have hp' := Complex.isNormalizedCaratheodory_iff.mp hp
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp hp'.1).1
  have hsum := Complex.hasSum_taylorCoeffZero_mul_pow hp_diff hz
  rw [← hasSum_nat_add_iff' 1] at hsum
  simpa [Finset.sum_range_one, Complex.taylorCoeffZero_zero, hp'.2, pow_zero, mul_one] using hsum

/-- Carathéodory's sharp coefficient inequality in `Complex.taylorCoeffZero` form: every normalized
Carathéodory function $p \in \mathcal{P}$ satisfies $\|c_n\| \le 2$ for all $1 \le n$, proved via
Herglotz circle moments. -/
theorem norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero p n‖ ≤ 2 := by
  obtain ⟨μ, hprob, hrep⟩ := Complex.exists_isProbabilityMeasure_herglotzTransform_eq hp
  have heq : Complex.taylorCoeffZero p n =
      Complex.taylorCoeffZero μ.herglotzTransform n :=
    Complex.taylorCoeffZero_congr_ball hrep n
  rw [heq, Complex.taylorCoeffZero_def,
    Complex.iteratedDeriv_herglotzTransform_zero_div_factorial μ hn, norm_mul, Complex.norm_ofNat]
  linarith [Complex.norm_circleMoment_le_one μ n]

/-- Rotational and radial scaling formula for the first Taylor coefficient of a normalized
Carathéodory function: $c_1(z \mapsto p(u z)) = u c_1(p)$. -/
theorem taylorCoeffZero_comp_mul_one {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    (u : ℂ) :
    Complex.taylorCoeffZero (fun z ↦ p (u * z)) 1 = u ^ 1 * Complex.taylorCoeffZero p 1 := by
  rw [pow_one, Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_one]
  exact hp.deriv_comp_mul_zero u

/-- Rotational and radial scaling formula for the second Taylor coefficient of a normalized
Carathéodory function: $c_2(z \mapsto p(u z)) = u^2 c_2(p)$. -/
theorem taylorCoeffZero_comp_mul_two {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    (u : ℂ) :
    Complex.taylorCoeffZero (fun z ↦ p (u * z)) 2 = u ^ 2 * Complex.taylorCoeffZero p 2 := by
  rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_two]
  exact hp.iteratedDeriv_two_comp_mul_zero_div_two u

/-- Rotational and radial scaling formula for the third Taylor coefficient of a normalized
Carathéodory function: $c_3(z \mapsto p(u z)) = u^3 c_3(p)$. -/
theorem taylorCoeffZero_comp_mul_three {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    (u : ℂ) :
    Complex.taylorCoeffZero (fun z ↦ p (u * z)) 3 = u ^ 3 * Complex.taylorCoeffZero p 3 := by
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  let r : ℝ := 1 / (‖u‖ + 1)
  have hr_pos : 0 < r := div_pos one_pos (by linarith [norm_nonneg u])
  have hmaps : Set.MapsTo (fun z : ℂ ↦ u * z) (Metric.ball (0 : ℂ) r) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul]
    have hlt : ‖u‖ * ‖z‖ ≤ ‖u‖ * r := mul_le_mul_of_nonneg_left hz.le (norm_nonneg u)
    have hur : ‖u‖ * r < 1 := by
      dsimp only [r]
      rw [mul_one_div, div_lt_one (by linarith [norm_nonneg u])]
      linarith
    exact hlt.trans_lt hur
  have hd1_ev : deriv (fun z ↦ p (u * z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv p (u * z) * u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with z hz
    have hpd : HasDerivAt p (deriv p (u * z)) (u * z) :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hc : HasDerivAt (fun w ↦ p (u * w)) (deriv p (u * z) * u) z := hpd.comp z hlin
    exact hc.deriv
  have hd2_ev : deriv (deriv (fun z ↦ p (u * z))) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv (deriv p) (u * z) * u * u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos),
      hd1_ev.eventuallyEq_nhds] with z hz heq
    have hp2 : HasDerivAt (deriv p) (deriv (deriv p) (u * z)) (u * z) :=
      ((hp_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id z).const_mul u
    have hc : HasDerivAt (fun w ↦ deriv p (u * w) * u)
        (deriv (deriv p) (u * z) * u * u) z := (hp2.comp z hlin).mul_const u
    exact heq.deriv_eq.trans hc.deriv
  have hp3_0 : HasDerivAt (deriv (deriv p)) (deriv (deriv (deriv p)) 0) (u * 0) := by
    rw [mul_zero]
    exact (((hp_diff.deriv isOpen_ball).deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hlin0 : HasDerivAt (fun w : ℂ ↦ u * w) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  have hc3 : HasDerivAt (fun w ↦ deriv (deriv p) (u * w) * u * u)
      (deriv (deriv (deriv p)) 0 * u * u * u) 0 := ((hp3_0.comp 0 hlin0).mul_const u).mul_const u
  have hd3_0 := hd2_ev.deriv_eq.trans hc3.deriv
  rw [Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_three,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3_0]
  ring

end CaratheodoryBasic

/-! ### 2. Cayley–Schwarz coefficient bridge up to order 4 -/

section CayleySchwarzBridge

/-- For every normalized Carathéodory function $p \in \mathcal{P}$, its Cayley–Schwarz transform
`Complex.cayleySchwarzMap p` belongs to the Schwarz class `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_cayleySchwarzMap {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p) :
    Complex.IsSchwarzMap (Complex.cayleySchwarzMap p) := by
  obtain ⟨hdiff, h0, hnorm, _⟩ := hp.cayleySchwarzMap_spec
  exact Complex.isSchwarzMap_iff.mpr
    ⟨hdiff, fun z hz ↦ mem_ball_zero_iff.mpr ((hnorm z hz).trans_lt (mem_ball_zero_iff.mp hz)), h0⟩

/-- Cayley recovery formula: for $p \in \mathcal{P}$ and $z \in B(0, 1)$,
$p(z) = (1 + \omega(z)) / (1 - \omega(z))$ where $\omega = \mathrm{cayleySchwarzMap}(p)$. -/
theorem eq_one_add_div_one_sub_cayleySchwarzMap {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    p z = (1 + Complex.cayleySchwarzMap p z) / (1 - Complex.cayleySchwarzMap p z) :=
  hp.cayleySchwarzMap_spec.2.2.2 z hz

/-- Non-vanishing denominator and inverse Cayley formula: for $p \in \mathcal{P}$ and
$z \in B(0, 1)$, $p(z) + 1 \neq 0$ and $\omega(z) = (p(z) - 1) / (p(z) + 1)$. -/
theorem cayleySchwarzMap_eq_sub_one_div_add_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    p z + 1 ≠ 0 ∧ Complex.cayleySchwarzMap p z = (p z - 1) / (p z + 1) := by
  refine ⟨fun h0 ↦ ?_, Complex.cayleySchwarzMap_apply p z⟩
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [hp.re_pos hz]

private lemma cayleySchwarzMap_taylor_system {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    let ω := Complex.cayleySchwarzMap p
    let c := Complex.taylorCoeffZero p
    Complex.taylorCoeffZero ω 1 = c 1 / 2 ∧
      Complex.taylorCoeffZero ω 2 = (c 2 - c 1 ^ 2 / 2) / 2 ∧
      Complex.taylorCoeffZero ω 3 = (c 3 - c 1 * c 2 + c 1 ^ 3 / 4) / 2 ∧
      Complex.taylorCoeffZero ω 4 =
        (c 4 - c 1 * c 3 + (3 / 4 : ℂ) * c 1 ^ 2 * c 2 - c 2 ^ 2 / 2 - c 1 ^ 4 / 8) / 2 := by
  intro ω c
  have hω : Complex.IsSchwarzMap ω := isSchwarzMap_cayleySchwarzMap hp
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (Complex.isNormalizedCaratheodory_iff.mp hp).2
  have h1mω_0 : iteratedDeriv 0 (fun z ↦ 1 - ω z) 0 = 1 := by
    rw [iteratedDeriv_zero]
    simp [hω.map_zero]
  have hp_cd : ∀ n : ℕ, ContDiffAt ℂ n p 0 := fun n ↦
    ((hp_diff.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have hω_cd : ∀ n : ℕ, ContDiffAt ℂ n ω 0 := fun n ↦
    ((hω.differentiableOn.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have h1mω_cd : ∀ n : ℕ, ContDiffAt ℂ n (fun z ↦ 1 - ω z) 0 := fun n ↦
    contDiffAt_const.sub (hω_cd n)
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [eq_one_add_div_one_sub_cayleySchwarzMap hp hz, div_mul_cancel₀ _ h1ω]
  have hid_eq : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i p 0 * iteratedDeriv (n - i) (fun z ↦ 1 - ω z) 0) =
      iteratedDeriv n ω 0 := fun n hn ↦ by
    have h1 := hrel.iteratedDeriv_eq n
    rw [iteratedDeriv_fun_mul (hp_cd n) (h1mω_cd n), iteratedDeriv_const_add hn 1] at h1
    exact h1
  have hsub_id : ∀ k : ℕ, 1 ≤ k →
      iteratedDeriv k (fun z ↦ 1 - ω z) 0 = -iteratedDeriv k ω 0 := fun k hk ↦ by
    rw [iteratedDeriv_const_sub hk 1, iteratedDeriv_neg]
  have hp_it : ∀ k : ℕ, iteratedDeriv k p 0 = (k.factorial : ℂ) * c k := fun k ↦ by
    dsimp only [c]
    rw [Complex.taylorCoeffZero_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hω_it : ∀ k : ℕ, iteratedDeriv k ω 0 = (k.factorial : ℂ) * Complex.taylorCoeffZero ω k :=
    fun k ↦ by
      rw [Complex.taylorCoeffZero_def,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have he1 := hid_eq 1 (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he1
  rw [Nat.sub_self, h1mω_0, hsub_id 1 (by decide)] at he1
  simp only [iteratedDeriv_zero, hp0, Nat.choose, hp_it 1, hω_it 1, Nat.factorial] at he1
  have hω1 : Complex.taylorCoeffZero ω 1 = c 1 / 2 := by
    push_cast at he1
    linear_combination -he1 / 2
  have he2 := hid_eq 2 (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he2
  rw [Nat.sub_self, h1mω_0, hsub_id 2 (by decide), hsub_id 1 (by decide)] at he2
  simp only [iteratedDeriv_zero, hp0, Nat.choose, hp_it 1, hp_it 2,
    hω_it 1, hω_it 2, Nat.factorial] at he2
  have hω2 : Complex.taylorCoeffZero ω 2 = (c 2 - c 1 ^ 2 / 2) / 2 := by
    push_cast at he2
    rw [hω1] at he2
    linear_combination -he2 / 4
  have he3 := hid_eq 3 (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he3
  rw [Nat.sub_self, h1mω_0, hsub_id 3 (by decide), hsub_id 2 (by decide),
    hsub_id 1 (by decide)] at he3
  simp only [iteratedDeriv_zero, hp0, Nat.choose, hp_it 1, hp_it 2, hp_it 3,
    hω_it 1, hω_it 2, hω_it 3, Nat.factorial] at he3
  have hω3 : Complex.taylorCoeffZero ω 3 = (c 3 - c 1 * c 2 + c 1 ^ 3 / 4) / 2 := by
    push_cast at he3
    rw [hω1, hω2] at he3
    linear_combination -he3 / 12
  have he4 := hid_eq 4 (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he4
  rw [Nat.sub_self, h1mω_0, hsub_id 4 (by decide), hsub_id 3 (by decide), hsub_id 2 (by decide),
    hsub_id 1 (by decide)] at he4
  simp only [iteratedDeriv_zero, hp0, Nat.choose, hp_it 1, hp_it 2, hp_it 3,
    hp_it 4, hω_it 1, hω_it 2, hω_it 3, hω_it 4, Nat.factorial] at he4
  have hω4 : Complex.taylorCoeffZero ω 4 =
      (c 4 - c 1 * c 3 + (3 / 4 : ℂ) * c 1 ^ 2 * c 2 - c 2 ^ 2 / 2 - c 1 ^ 4 / 8) / 2 := by
    push_cast at he4
    rw [hω1, hω2, hω3] at he4
    linear_combination -he4 / 48
  exact ⟨hω1, hω2, hω3, hω4⟩

/-- First Taylor coefficient of `Complex.cayleySchwarzMap p` for $p \in \mathcal{P}$:
$\omega_1 = c_1 / 2$. -/
theorem taylorCoeffZero_cayleySchwarzMap_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 1 = Complex.taylorCoeffZero p 1 / 2 :=
  (cayleySchwarzMap_taylor_system hp).1

/-- Second Taylor coefficient of `Complex.cayleySchwarzMap p` for $p \in \mathcal{P}$:
$\omega_2 = (c_2 - c_1^2 / 2) / 2$. -/
theorem taylorCoeffZero_cayleySchwarzMap_two {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 2 =
      (Complex.taylorCoeffZero p 2 - Complex.taylorCoeffZero p 1 ^ 2 / 2) / 2 :=
  (cayleySchwarzMap_taylor_system hp).2.1

/-- Third Taylor coefficient of `Complex.cayleySchwarzMap p` for $p \in \mathcal{P}$:
$\omega_3 = (c_3 - c_1 c_2 + c_1^3 / 4) / 2$. -/
theorem taylorCoeffZero_cayleySchwarzMap_three {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 3 =
      (Complex.taylorCoeffZero p 3 - Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        Complex.taylorCoeffZero p 1 ^ 3 / 4) / 2 :=
  (cayleySchwarzMap_taylor_system hp).2.2.1

/-- Fourth Taylor coefficient of `Complex.cayleySchwarzMap p` for $p \in \mathcal{P}$:
$\omega_4 = (c_4 - c_1 c_3 + \frac{3}{4} c_1^2 c_2 - \frac{1}{2} c_2^2 - \frac{1}{8} c_1^4) / 2$.
-/
theorem taylorCoeffZero_cayleySchwarzMap_four {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    Complex.taylorCoeffZero (Complex.cayleySchwarzMap p) 4 =
      (Complex.taylorCoeffZero p 4 - Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 3 +
        (3 / 4 : ℂ) * Complex.taylorCoeffZero p 1 ^ 2 * Complex.taylorCoeffZero p 2 -
        Complex.taylorCoeffZero p 2 ^ 2 / 2 - Complex.taylorCoeffZero p 1 ^ 4 / 8) / 2 :=
  (cayleySchwarzMap_taylor_system hp).2.2.2

end CayleySchwarzBridge

/-! ### 3. Third-order extremal Carathéodory parametrization, uniqueness, and errata witnesses -/

section ChoKowalczykLecko

/-- The third-order extremal rational Carathéodory function associated to parameters
`t₁, t₂, t₃ : ℂ`:
$$p_3(t_1, t_2, t_3; z) =
  \frac{1 + (\overline{t_2} t_3 + \overline{t_1} t_2 + t_1) z +
    (\overline{t_1} t_3 + t_1 \overline{t_2} t_3 + t_2) z^2 + t_3 z^3}
  {1 + (\overline{t_2} t_3 + \overline{t_1} t_2 - t_1) z +
    (\overline{t_1} t_3 - t_1 \overline{t_2} t_3 - t_2) z^2 - t_3 z^3}.$$ -/
noncomputable def caratheodoryExtremalThree (t₁ t₂ t₃ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
      (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
    (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
      (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3)

/-- Definitional formula for `caratheodoryExtremalThree t₁ t₂ t₃` as a function `ℂ → ℂ`. -/
theorem caratheodoryExtremalThree_def (t₁ t₂ t₃ : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ = fun z ↦
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
          (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
        (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
          (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) := by
  ext z
  rw [caratheodoryExtremalThree]

/-- Pointwise evaluation formula for `caratheodoryExtremalThree`. -/
@[simp, grind =]
theorem caratheodoryExtremalThree_apply (t₁ t₂ t₃ z : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ z =
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
          (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
        (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
          (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) := by
  rw [caratheodoryExtremalThree]

/-- Every third-order extremal Carathéodory function evaluates to `1` at the origin. -/
theorem caratheodoryExtremalThree_zero (t₁ t₂ t₃ : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ 0 = 1 := by
  simp

private lemma isSchwarzMap_mul_moebius_of_isSchwarzMap {t : ℂ} (ht : ‖t‖ < 1) {h : ℂ → ℂ}
    (hh : Complex.IsSchwarzMap h) :
    Complex.IsSchwarzMap (fun z ↦ z * ((t + h z) / (1 + starRingEnd ℂ t * h z))) := by
  have hneg : ‖-t‖ < 1 := by simpa using ht
  let ψ : ℂ → ℂ := (fun w : ℂ ↦ (w - (-t)) / (1 - starRingEnd ℂ (-t) * w)) ∘ h
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp
      hh.differentiableOn hh.mapsTo
  have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) :=
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp hh.mapsTo
  have h_eq : (fun z ↦ z * ((t + h z) / (1 + starRingEnd ℂ t * h z))) = fun z ↦ z * ψ z := by
    ext z
    simp only [ψ, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm t (h z)]
  rw [h_eq]
  refine Complex.isSchwarzMap_iff.mpr ⟨differentiableOn_id.mul hψ_diff, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, norm_mul]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hψ1 : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
  nlinarith [norm_nonneg z, norm_nonneg (ψ z)]

private lemma one_add_div_one_sub_eq_caratheodoryExtremalThree {t₁ t₂ t₃ z : ℂ}
    (hD₁ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0)
    (hD₂ : 1 + starRingEnd ℂ t₁ * (z * ((t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z))) ≠ 0) :
    let g := z * ((t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z))
    let ω := z * ((t₁ + g) / (1 + starRingEnd ℂ t₁ * g))
    (1 + ω) / (1 - ω) = caratheodoryExtremalThree t₁ t₂ t₃ z := by
  intro g ω
  let E : ℂ :=
    1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂) * z + starRingEnd ℂ t₁ * t₃ * z ^ 2
  let F : ℂ := t₁ * z + (t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3
  have hg_mul : g * (1 + starRingEnd ℂ t₂ * t₃ * z) = z * (t₂ + t₃ * z) := by
    dsimp only [g]
    rw [mul_assoc, div_mul_cancel₀ _ hD₁]
  have hE_div : 1 + starRingEnd ℂ t₁ * g = E / (1 + starRingEnd ℂ t₂ * t₃ * z) := by
    rw [eq_div_iff hD₁]
    dsimp only [E]
    linear_combination starRingEnd ℂ t₁ * hg_mul
  have hE_ne : E ≠ 0 := by
    intro hE0
    rw [hE0, zero_div] at hE_div
    exact hD₂ hE_div
  have hω_eq : ω = F / E := by
    dsimp only [ω]
    rw [hE_div, eq_div_iff hE_ne]
    have hstep : (t₁ + g) / (E / (1 + starRingEnd ℂ t₂ * t₃ * z)) * E =
        (t₁ + g) * (1 + starRingEnd ℂ t₂ * t₃ * z) := by
      rw [div_div_eq_mul_div, div_mul_cancel₀ _ hE_ne]
    calc z * ((t₁ + g) / (E / (1 + starRingEnd ℂ t₂ * t₃ * z))) * E
        = z * ((t₁ + g) / (E / (1 + starRingEnd ℂ t₂ * t₃ * z)) * E) := by ring
      _ = z * ((t₁ + g) * (1 + starRingEnd ℂ t₂ * t₃ * z)) := by rw [hstep]
      _ = F := by
          dsimp only [F]
          linear_combination z * hg_mul
  have h1 : 1 + ω =
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
        (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) / E := by
    rw [hω_eq, eq_div_iff hE_ne]
    field_simp [hE_ne]
    dsimp only [E, F]
    ring
  have h2 : 1 - ω =
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
        (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) / E := by
    rw [hω_eq, eq_div_iff hE_ne]
    field_simp [hE_ne]
    dsimp only [E, F]
    ring
  rw [caratheodoryExtremalThree_apply, h1, h2, div_div_div_cancel_right₀ hE_ne]

/-- Two-step Schur–Cayley decomposition of `caratheodoryExtremalThree`: for `‖t₁‖ < 1`,
`‖t₂‖ < 1`, and `‖t₃‖ ≤ 1`, the maps
`g z = z * ((t₂ + t₃ * z) / (1 + conj t₂ * t₃ * z))` and
`ω z = z * ((t₁ + g z) / (1 + conj t₁ * g z))` belong to `Complex.IsSchwarzMap`, and
`caratheodoryExtremalThree t₁ t₂ t₃ z = (1 + ω z) / (1 - ω z)` for all `z ∈ Metric.ball 0 1`. -/
theorem eqOn_one_add_div_one_sub_of_caratheodoryExtremalThree {t₁ t₂ t₃ : ℂ}
    (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) (ht₃ : ‖t₃‖ ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z * ((t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z))
    let ω : ℂ → ℂ := fun z ↦ z * ((t₁ + g z) / (1 + starRingEnd ℂ t₁ * g z))
    Complex.IsSchwarzMap g ∧ Complex.IsSchwarzMap ω ∧
      Set.EqOn (caratheodoryExtremalThree t₁ t₂ t₃)
        (fun z ↦ (1 + ω z) / (1 - ω z)) (Metric.ball 0 1) := by
  intro g ω
  have hh : Complex.IsSchwarzMap (fun z : ℂ ↦ t₃ * z) := by
    refine Complex.isSchwarzMap_iff.mpr
      ⟨(differentiableOn_const t₃).mul differentiableOn_id, fun z hz ↦ ?_, by simp⟩
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖t₃‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht₃ (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hg : Complex.IsSchwarzMap g := by
    simpa only [g, mul_assoc] using isSchwarzMap_mul_moebius_of_isSchwarzMap ht₂ hh
  have hω : Complex.IsSchwarzMap ω := isSchwarzMap_mul_moebius_of_isSchwarzMap ht₁ hg
  refine ⟨hg, hω, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hD₁ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0 := by
    have hlt : ‖-(starRingEnd ℂ t₂ * t₃ * z)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj]
      have h23 : ‖t₂‖ * ‖t₃‖ < 1 := by nlinarith [norm_nonneg t₂, norm_nonneg t₃]
      nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg t₂) (norm_nonneg t₃)]
    have hne := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    simpa [sub_neg_eq_add] using hne
  have hD₂ : 1 + starRingEnd ℂ t₁ * g z ≠ 0 := by
    have hgz : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hg.mapsTo hz)
    have hlt : ‖-(starRingEnd ℂ t₁ * g z)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg t₁, norm_nonneg (g z)]
    have hne := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    simpa [sub_neg_eq_add] using hne
  exact (one_add_div_one_sub_eq_caratheodoryExtremalThree hD₁ hD₂).symm

/-- For `‖t₁‖ < 1`, `‖t₂‖ < 1`, and `‖t₃‖ ≤ 1`, `caratheodoryExtremalThree t₁ t₂ t₃` belongs to
the normalized Carathéodory class `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree {t₁ t₂ t₃ : ℂ}
    (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) (ht₃ : ‖t₃‖ ≤ 1) :
    Complex.IsNormalizedCaratheodory (caratheodoryExtremalThree t₁ t₂ t₃) := by
  obtain ⟨_, hω, heq⟩ := eqOn_one_add_div_one_sub_of_caratheodoryExtremalThree ht₁ ht₂ ht₃
  exact Complex.isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨_, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun z hz ↦ heq hz⟩

private lemma caratheodoryExtremalThree_taylor_one_two_three (t₁ t₂ t₃ : ℂ) :
    let f := caratheodoryExtremalThree t₁ t₂ t₃
    Complex.taylorCoeffZero f 1 = 2 * t₁ ∧
      Complex.taylorCoeffZero f 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      Complex.taylorCoeffZero f 3 =
        2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
  intro f
  let a₁ : ℂ := starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁
  let a₂ : ℂ := starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂
  let b₁ : ℂ := starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁
  let b₂ : ℂ := starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂
  let N : ℂ → ℂ := fun z ↦ 1 + a₁ * z + a₂ * z ^ 2 + t₃ * z ^ 3
  let D : ℂ → ℂ := fun z ↦ 1 + b₁ * z + b₂ * z ^ 2 - t₃ * z ^ 3
  have hN_an : AnalyticAt ℂ N 0 := by fun_prop
  have hD_an : AnalyticAt ℂ D 0 := by fun_prop
  have hD0 : D 0 = 1 := by simp [D]
  have hD0_ne : D 0 ≠ 0 := by rw [hD0]; exact one_ne_zero
  have hf_eq : f = fun z ↦ N z / D z := by
    ext z
    simp [f, N, D, a₁, a₂, b₁, b₂, caratheodoryExtremalThree_apply]
  have hf_an : AnalyticAt ℂ f 0 := by
    rw [hf_eq]
    exact hN_an.div hD_an hD0_ne
  have hf_cd : ∀ n : ℕ, ContDiffAt ℂ n f 0 := fun n ↦ hf_an.contDiffAt.of_le le_top
  have hD_cd : ∀ n : ℕ, ContDiffAt ℂ n D 0 := fun n ↦ hD_an.contDiffAt.of_le le_top
  have hprod_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [hD_an.continuousAt.eventually_ne hD0_ne] with z hz
    rw [hf_eq, div_mul_cancel₀ _ hz]
  have hid_eq : ∀ n : ℕ,
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n - i) D 0) =
      iteratedDeriv n N 0 := fun n ↦ by
    have h1 := hprod_ev.iteratedDeriv_eq n
    rw [iteratedDeriv_fun_mul (hf_cd n) (hD_cd n)] at h1
    exact h1
  have hpoly_derivs : ∀ c₁ c₂ c₃ : ℂ,
      let P : ℂ → ℂ := fun z ↦ 1 + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3
      iteratedDeriv 1 P 0 = c₁ ∧ iteratedDeriv 2 P 0 = 2 * c₂ ∧ iteratedDeriv 3 P 0 = 6 * c₃ := by
    intro c₁ c₂ c₃ P
    have hd1 : deriv P = fun z ↦ c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2 := by
      ext z
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 + c₁ * w) c₁ z := by
        simpa using ((hasDerivAt_id z).const_mul c₁).const_add 1
      have h2 : HasDerivAt (fun w : ℂ ↦ c₂ * w ^ 2) (2 * c₂ * z) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 z).const_mul c₂
      have h3 : HasDerivAt (fun w : ℂ ↦ c₃ * w ^ 3) (3 * c₃ * z ^ 2) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 3 z).const_mul c₃
      exact ((h1.add h2).add h3).deriv
    have hd2 : deriv (deriv P) = fun z ↦ 2 * c₂ + 6 * c₃ * z := by
      rw [hd1]
      ext z
      have h1 : HasDerivAt (fun w : ℂ ↦ c₁ + 2 * c₂ * w) (2 * c₂) z := by
        simpa using ((hasDerivAt_id z).const_mul (2 * c₂)).const_add c₁
      have h2 : HasDerivAt (fun w : ℂ ↦ 3 * c₃ * w ^ 2) (6 * c₃ * z) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_pow 2 z).const_mul (3 * c₃)).congr_deriv (by ring)
      exact (h1.add h2).deriv
    have hd3 : deriv (deriv (deriv P)) = fun _ ↦ 6 * c₃ := by
      rw [hd2]
      ext z
      have h1 : HasDerivAt (fun w : ℂ ↦ 2 * c₂ + 6 * c₃ * w) (6 * c₃) z := by
        simpa using ((hasDerivAt_id z).const_mul (6 * c₃)).const_add (2 * c₂)
      exact h1.deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [iteratedDeriv_one, hd1]; simp
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
    · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3]
  obtain ⟨hN1, hN2, hN3⟩ := hpoly_derivs a₁ a₂ t₃
  have hD_eq : D = fun z ↦ 1 + b₁ * z + b₂ * z ^ 2 + (-t₃) * z ^ 3 := by
    ext z; simp [D, sub_eq_add_neg, neg_mul]
  obtain ⟨hD1, hD2, hD3⟩ := hpoly_derivs b₁ b₂ (-t₃)
  rw [← hD_eq] at hD1 hD2 hD3
  have hf0 : f 0 = 1 := caratheodoryExtremalThree_zero t₁ t₂ t₃
  have hf_it : ∀ k : ℕ, iteratedDeriv k f 0 = (k.factorial : ℂ) * Complex.taylorCoeffZero f k :=
    fun k ↦ by
      rw [Complex.taylorCoeffZero_def,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hconj1 : t₁ * starRingEnd ℂ t₁ = ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hconj2 : t₂ * starRingEnd ℂ t₂ = ((‖t₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hcast1 : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - t₁ * starRingEnd ℂ t₁ := by
    rw [hconj1]; push_cast; rfl
  have hcast2 : ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) = 1 - t₂ * starRingEnd ℂ t₂ := by
    rw [hconj2]; push_cast; rfl
  have he1 := hid_eq 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he1
  rw [Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_zero, hf0, hD0, hD1, hN1, hf_it 1] at he1
  simp only [Nat.choose, Nat.factorial] at he1
  have hc1 : Complex.taylorCoeffZero f 1 = 2 * t₁ := by
    push_cast at he1
    dsimp only [a₁, b₁] at he1
    linear_combination he1
  have he2 := hid_eq 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he2
  rw [Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_zero, hf0, hD0, hD1, hD2, hN2,
    hf_it 1, hf_it 2] at he2
  simp only [Nat.choose, Nat.factorial] at he2
  have hc2 : Complex.taylorCoeffZero f 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    push_cast at he2
    rw [hc1] at he2
    rw [hcast1]
    dsimp only [a₂, b₁, b₂] at he2
    linear_combination he2 / 2
  have he3 := hid_eq 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at he3
  rw [Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_zero, hf0, hD0, hD1, hD2, hD3, hN3,
    hf_it 1, hf_it 2, hf_it 3] at he3
  simp only [Nat.choose, Nat.factorial] at he3
  have hc3 : Complex.taylorCoeffZero f 3 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
    push_cast at he3
    rw [hc1, hc2] at he3
    rw [hcast1] at he3 ⊢
    rw [hcast2]
    dsimp only [b₁, b₂] at he3
    linear_combination he3 / 6
  exact ⟨hc1, hc2, hc3⟩

/-- First Taylor coefficient at `0` of `caratheodoryExtremalThree t₁ t₂ t₃`: equals `2 * t₁`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_one (t₁ t₂ t₃ : ℂ) :
    Complex.taylorCoeffZero (caratheodoryExtremalThree t₁ t₂ t₃) 1 = 2 * t₁ :=
  (caratheodoryExtremalThree_taylor_one_two_three t₁ t₂ t₃).1

/-- Second Taylor coefficient at `0` of `caratheodoryExtremalThree t₁ t₂ t₃`: equals
`2 * t₁ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * t₂`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_two (t₁ t₂ t₃ : ℂ) :
    Complex.taylorCoeffZero (caratheodoryExtremalThree t₁ t₂ t₃) 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ :=
  (caratheodoryExtremalThree_taylor_one_two_three t₁ t₂ t₃).2.1

/-- Third Taylor coefficient at `0` of `caratheodoryExtremalThree t₁ t₂ t₃`: equals
`2 * t₁ ^ 3 + 4 * (1 - ‖t₁‖ ^ 2) * t₁ * t₂ - 2 * (1 - ‖t₁‖ ^ 2) * conj t₁ * t₂ ^ 2 +
  2 * (1 - ‖t₁‖ ^ 2) * (1 - ‖t₂‖ ^ 2) * t₃`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_three (t₁ t₂ t₃ : ℂ) :
    Complex.taylorCoeffZero (caratheodoryExtremalThree t₁ t₂ t₃) 3 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ :=
  (caratheodoryExtremalThree_taylor_one_two_three t₁ t₂ t₃).2.2

/-- **Cho–Kowalczyk–Lecko third-order Carathéodory coefficient parametrization.** Every normalized
Carathéodory function $p \in \mathcal{P}$ admits parameters $\tau_1, \tau_2, \tau_3$ in the closed
unit disc ($\|\tau_k\| \le 1$) expressing its first three Taylor coefficients $c_1, c_2, c_3$ at
the origin (with the modulus-squared factor $1 - \|\tau_1\|^2$ in $c_3$). -/
theorem exists_caratheodory_coeff_one_two_three {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ∃ τ₁ τ₂ τ₃ : ℂ, ‖τ₁‖ ≤ 1 ∧ ‖τ₂‖ ≤ 1 ∧ ‖τ₃‖ ≤ 1 ∧
      Complex.taylorCoeffZero p 1 = 2 * τ₁ ∧
      Complex.taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      Complex.taylorCoeffZero p 3 =
        2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  rw [Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_three]
  exact hp.exists_coeff_one_two_three_repr

/-- Forward first-order extremal uniqueness on `Metric.ball (0 : ℂ) 1` in `Complex.taylorCoeffZero`
form: when `‖τ₁‖ = 1`, `c₁ = 2 * τ₁` forces `p` to agree with `Complex.caratheodoryExtremalOne τ₁`
on `Metric.ball 0 1`. -/
theorem eqOn_caratheodoryExtremalOne_of_coeff_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {τ₁ : ℂ} (hτ₁ : ‖τ₁‖ = 1)
    (hc₁ : Complex.taylorCoeffZero p 1 = 2 * τ₁) :
    Set.EqOn p (Complex.caratheodoryExtremalOne τ₁) (Metric.ball 0 1) := by
  rw [Complex.taylorCoeffZero_one] at hc₁
  exact hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hτ₁ hc₁

/-- Bidirectional first-order extremal uniqueness characterization: for $p \in \mathcal{P}$ and
$\|\tau_1\| = 1$, $c_1(p) = 2 \tau_1$ holds if and only if $p$ agrees with
`Complex.caratheodoryExtremalOne τ₁` on `Metric.ball 0 1`. -/
theorem caratheodory_coeff_one_eq_iff_eqOn_caratheodoryExtremalOne {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {τ₁ : ℂ} (hτ₁ : ‖τ₁‖ = 1) :
    Complex.taylorCoeffZero p 1 = 2 * τ₁ ↔
      Set.EqOn p (Complex.caratheodoryExtremalOne τ₁) (Metric.ball 0 1) := by
  refine ⟨eqOn_caratheodoryExtremalOne_of_coeff_one hp hτ₁, fun heq ↦ ?_⟩
  rw [Complex.taylorCoeffZero_congr_ball heq 1, Complex.taylorCoeffZero_one,
    Complex.deriv_caratheodoryExtremalOne_zero]

/-- Forward second-order extremal uniqueness on `Metric.ball (0 : ℂ) 1` in `Complex.taylorCoeffZero`
form: when `‖τ₁‖ < 1` and `‖τ₂‖ = 1`, the prescribed coefficients `c₁, c₂` force `p` to agree with
`Complex.caratheodoryExtremalTwo τ₁ τ₂` on `Metric.ball 0 1`. -/
theorem eqOn_caratheodoryExtremalTwo_of_coeff_one_two {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {τ₁ τ₂ : ℂ} (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ = 1)
    (hc₁ : Complex.taylorCoeffZero p 1 = 2 * τ₁)
    (hc₂ : Complex.taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂) :
    Set.EqOn p (Complex.caratheodoryExtremalTwo τ₁ τ₂) (Metric.ball 0 1) := by
  rw [Complex.taylorCoeffZero_one] at hc₁
  rw [Complex.taylorCoeffZero_two] at hc₂
  exact hp.eqOn_caratheodoryExtremalTwo_of_coeff hτ₁ hτ₂ hc₁ hc₂

/-- Bidirectional second-order extremal uniqueness characterization: for $p \in \mathcal{P}$,
$\|\tau_1\| < 1$, and $\|\tau_2\| = 1$, $p$ has first two Taylor coefficients matching the
second-order parametrization at $(\tau_1, \tau_2)$ if and only if $p$ agrees with
`Complex.caratheodoryExtremalTwo τ₁ τ₂` on `Metric.ball 0 1`. -/
theorem caratheodory_coeff_one_two_eq_iff_eqOn_caratheodoryExtremalTwo {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {τ₁ τ₂ : ℂ} (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ = 1) :
    (Complex.taylorCoeffZero p 1 = 2 * τ₁ ∧
      Complex.taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂) ↔
      Set.EqOn p (Complex.caratheodoryExtremalTwo τ₁ τ₂) (Metric.ball 0 1) := by
  refine ⟨fun ⟨hc₁, hc₂⟩ ↦ eqOn_caratheodoryExtremalTwo_of_coeff_one_two hp hτ₁ hτ₂ hc₁ hc₂,
    fun heq ↦ ⟨?_, ?_⟩⟩
  · rw [Complex.taylorCoeffZero_congr_ball heq 1, Complex.taylorCoeffZero_one,
      Complex.deriv_caratheodoryExtremalTwo_zero]
  · rw [Complex.taylorCoeffZero_congr_ball heq 2, Complex.taylorCoeffZero_two,
      Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]

private lemma isSchwarzMap_eqOn_mul_of_norm_deriv_eq_one {ω : ℂ → ℂ}
    (hω : Complex.IsSchwarzMap ω) (hnorm : ‖deriv ω 0‖ = 1) :
    Set.EqOn ω (fun z ↦ deriv ω 0 * z) (Metric.ball 0 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (Metric.ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, dslope_same, hnorm]
    exact hω.norm_dslope_le_one hz
  have hconst : Set.EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (Metric.ball 0 1) :=
    Complex.eq_const_of_exists_max hψ_diff h0 hismax
  intro z hz
  have h := sub_smul_dslope ω 0 z
  rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
  rw [← h, hconst hz, Function.const_apply, dslope_same, mul_comm]

private lemma isSchwarzMap_schurStep_spec {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    (ht : ‖deriv ω 0‖ < 1) :
    let t := deriv ω 0
    let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t) / (1 - starRingEnd ℂ t * dslope ω 0 z)
    Set.MapsTo (dslope ω 0) (Metric.ball 0 1) (Metric.ball 0 1) ∧
      Complex.IsSchwarzMap g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ω z = z * ((t + g z) / (1 + starRingEnd ℂ t * g z))) ∧
      Complex.taylorCoeffZero ω 2 = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * deriv g 0 ∧
      Complex.taylorCoeffZero ω 3 =
        ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * Complex.taylorCoeffZero g 2 -
          ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t * (deriv g 0) ^ 2 := by
  intro t g
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = t := dslope_same ω 0
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hψ_maps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : Set.EqOn ψ (Function.const ℂ (ψ z)) (Metric.ball 0 1) :=
      Complex.eq_const_of_exists_max hψ_diff hz hismax
    have h0_eq : ‖ψ 0‖ = 1 := by rw [hconst h0]; exact hmax
    rw [hψ0] at h0_eq
    linarith
  have hg : Complex.IsSchwarzMap g := Complex.isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht).comp hψ_maps,
      by dsimp only [g, t]; rw [dslope_same]; simp⟩
  have hrec : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ω z = z * ((t + g z) / (1 + starRingEnd ℂ t * g z)) := fun z hz ↦ by
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht (hψ_maps hz)
    dsimp only at hinv
    change (g z - -t) / (1 - starRingEnd ℂ (-t) * g z) = ψ z at hinv
    simp only [sub_neg_eq_add, map_neg, neg_mul, add_comm (g z) t] at hinv
    rw [hω_eq z, ← hinv]
  have hψ_cd : ∀ n : ℕ, ContDiffAt ℂ n ψ 0 := fun n ↦
    ((hψ_diff.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have hg_cd : ∀ n : ℕ, ContDiffAt ℂ n g 0 := fun n ↦
    ((hg.differentiableOn.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have hω_psi : ∀ k : ℕ, iteratedDeriv (k + 1) ω 0 = (k + 1 : ℂ) * iteratedDeriv k ψ 0 :=
    fun k ↦ by
      have hmul := iteratedDeriv_fun_mul (n := k + 1) (f := fun z : ℂ ↦ z) (g := ψ)
        (contDiffAt_id (x := (0 : ℂ))) (hψ_cd (k + 1))
      have hfn : (fun z : ℂ ↦ z * ψ z) = ω := funext fun z ↦ (hω_eq z).symm
      rw [hfn] at hmul
      rw [hmul, Finset.sum_range_succ', Finset.sum_range_succ']
      have hzero : ∀ i ∈ Finset.range k,
          ((k + 1).choose (i + 2) : ℂ) * iteratedDeriv (i + 2) (fun z : ℂ ↦ z) 0 *
            iteratedDeriv (k + 1 - (i + 2)) ψ 0 = 0 := fun i _ ↦ by
        rw [iteratedDeriv_fun_id_zero]
        simp
      rw [Finset.sum_eq_zero hzero, zero_add, Nat.choose_zero_right, Nat.choose_one_right]
      simp only [iteratedDeriv_fun_id_zero, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel]
      push_cast
      ring
  have hω2_psi : Complex.taylorCoeffZero ω 2 = deriv ψ 0 := by
    rw [Complex.taylorCoeffZero_two, hω_psi 1, iteratedDeriv_one]
    ring
  have hω3_psi : Complex.taylorCoeffZero ω 3 = Complex.taylorCoeffZero ψ 2 := by
    rw [Complex.taylorCoeffZero_three, Complex.taylorCoeffZero_two, hω_psi 2]
    ring
  let c : ℂ := starRingEnd ℂ t
  have h1cg_0 : iteratedDeriv 0 (fun z ↦ 1 + c * g z) 0 = 1 := by
    rw [iteratedDeriv_zero]
    simp [hg.map_zero]
  have hbilin : (fun z ↦ ψ z * (1 + c * g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ t + g z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hψz_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    have hcψ_lt : ‖c * ψ z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg t, norm_nonneg (ψ z)]
    have hden : 1 - c * ψ z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hcψ_lt).ne_zero
    have hmul : g z * (1 - c * ψ z) = ψ z - t := div_mul_cancel₀ (ψ z - t) hden
    linear_combination -hmul
  have h1cg_cd : ∀ n : ℕ, ContDiffAt ℂ n (fun z ↦ 1 + c * g z) 0 := fun n ↦
    contDiffAt_const.add (contDiffAt_const.mul (hg_cd n))
  have h1t_eq : 1 - c * t = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hb1 := hbilin.iteratedDeriv_eq 1
  rw [iteratedDeriv_fun_mul (hψ_cd 1) (h1cg_cd 1), iteratedDeriv_const_add (by decide) t] at hb1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb1
  rw [Nat.sub_self, h1cg_0, iteratedDeriv_zero, hψ0,
    iteratedDeriv_const_add (by decide) 1, iteratedDeriv_const_mul_field,
    iteratedDeriv_one, iteratedDeriv_one] at hb1
  simp only [Nat.choose] at hb1
  have hdψ0 : deriv ψ 0 = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * deriv g 0 := by
    push_cast at hb1
    rw [← h1t_eq]
    linear_combination hb1
  have hb2 := hbilin.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul (hψ_cd 2) (h1cg_cd 2), iteratedDeriv_const_add (by decide) t] at hb2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb2
  rw [Nat.sub_self, h1cg_0, iteratedDeriv_zero, hψ0,
    iteratedDeriv_const_add (by decide) 1, iteratedDeriv_const_add (by decide) 1,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_one, iteratedDeriv_one] at hb2
  simp only [Nat.choose] at hb2
  have hd2ψ0 : Complex.taylorCoeffZero ψ 2 =
      ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * Complex.taylorCoeffZero g 2 -
        ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * c * (deriv g 0) ^ 2 := by
    push_cast at hb2
    rw [hdψ0] at hb2
    rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_two]
    rw [← h1t_eq] at hb2 ⊢
    linear_combination hb2 / 2
  exact ⟨hψ_maps, hg, hrec, hω2_psi.trans hdψ0, hω3_psi.trans hd2ψ0⟩

/-- **Third-order extremal uniqueness for $\mathcal{P}$.** If $p \in \mathcal{P}$ has first three
Taylor coefficients matching the repaired parametrization at $(\tau_1, \tau_2, \tau_3)$ with
$\|\tau_1\| < 1$, $\|\tau_2\| < 1$, and $\|\tau_3\| = 1$, then $p$ agrees on
`Metric.ball (0 : ℂ) 1` with `caratheodoryExtremalThree τ₁ τ₂ τ₃`. -/
theorem eqOn_caratheodoryExtremalThree_of_coeff_one_two_three {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ = 1)
    (hc₁ : Complex.taylorCoeffZero p 1 = 2 * τ₁)
    (hc₂ : Complex.taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂)
    (hc₃ : Complex.taylorCoeffZero p 3 =
      2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) :
    Set.EqOn p (caratheodoryExtremalThree τ₁ τ₂ τ₃) (Metric.ball 0 1) := by
  let ω : ℂ → ℂ := Complex.cayleySchwarzMap p
  have hω : Complex.IsSchwarzMap ω := isSchwarzMap_cayleySchwarzMap hp
  have h1τ₁_ne : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg τ₁])
  have h1τ₂_ne : ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg τ₂])
  have hω1 : deriv ω 0 = τ₁ := by
    have h := taylorCoeffZero_cayleySchwarzMap_one hp
    rw [Complex.taylorCoeffZero_one, hc₁] at h
    linear_combination h
  have hω2 : Complex.taylorCoeffZero ω 2 = ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ := by
    have h := taylorCoeffZero_cayleySchwarzMap_two hp
    rw [hc₁, hc₂] at h
    change Complex.taylorCoeffZero ω 2 = _ at h
    rw [h]
    ring
  have hω3 : Complex.taylorCoeffZero ω 3 =
      -((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    have h := taylorCoeffZero_cayleySchwarzMap_three hp
    rw [hc₁, hc₂, hc₃] at h
    change Complex.taylorCoeffZero ω 3 = _ at h
    rw [h]
    ring
  have hω1_lt : ‖deriv ω 0‖ < 1 := by rwa [hω1]
  obtain ⟨_, hg, hω_rec, hω2_g, hω3_g⟩ := isSchwarzMap_schurStep_spec hω hω1_lt
  let g : ℂ → ℂ := fun z ↦
    (dslope ω 0 z - deriv ω 0) / (1 - starRingEnd ℂ (deriv ω 0) * dslope ω 0 z)
  have hg1 : deriv g 0 = τ₂ := by
    change Complex.taylorCoeffZero ω 2 =
      ((1 - ‖deriv ω 0‖ ^ 2 : ℝ) : ℂ) * deriv g 0 at hω2_g
    rw [hω1, hω2] at hω2_g
    exact mul_left_cancel₀ h1τ₁_ne hω2_g.symm
  have hg2 : Complex.taylorCoeffZero g 2 = ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    change Complex.taylorCoeffZero ω 3 =
      ((1 - ‖deriv ω 0‖ ^ 2 : ℝ) : ℂ) * Complex.taylorCoeffZero g 2 -
        ((1 - ‖deriv ω 0‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (deriv ω 0) * (deriv g 0) ^ 2 at hω3_g
    rw [hω1, hg1, hω3] at hω3_g
    have hmul : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * Complex.taylorCoeffZero g 2 =
        ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
      linear_combination -hω3_g
    exact mul_left_cancel₀ h1τ₁_ne hmul
  have hg1_lt : ‖deriv g 0‖ < 1 := by rwa [hg1]
  obtain ⟨_, hh, hg_rec, hg2_h, _⟩ := isSchwarzMap_schurStep_spec hg hg1_lt
  let h : ℂ → ℂ := fun z ↦
    (dslope g 0 z - deriv g 0) / (1 - starRingEnd ℂ (deriv g 0) * dslope g 0 z)
  have hh1 : deriv h 0 = τ₃ := by
    change Complex.taylorCoeffZero g 2 =
      ((1 - ‖deriv g 0‖ ^ 2 : ℝ) : ℂ) * deriv h 0 at hg2_h
    rw [hg1, hg2] at hg2_h
    exact mul_left_cancel₀ h1τ₂_ne hg2_h.symm
  have hh_norm : ‖deriv h 0‖ = 1 := by rw [hh1]; exact hτ₃
  have hh_eq0 : Set.EqOn h (fun z ↦ deriv h 0 * z) (Metric.ball 0 1) :=
    isSchwarzMap_eqOn_mul_of_norm_deriv_eq_one hh hh_norm
  have hh_eq : Set.EqOn h (fun z ↦ τ₃ * z) (Metric.ball 0 1) := fun z hz ↦ by
    rw [hh_eq0 hz, hh1]
  obtain ⟨_, _, hext_eq⟩ :=
    eqOn_one_add_div_one_sub_of_caratheodoryExtremalThree hτ₁ hτ₂ hτ₃.le
  intro z hz
  have hgz : g z = z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)) := by
    have h1 := hg_rec z hz
    change g z = z * ((deriv g 0 + h z) / (1 + starRingEnd ℂ (deriv g 0) * h z)) at h1
    rw [h1, hg1, hh_eq hz, mul_assoc]
  have hωz : ω z = z * ((τ₁ + (z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)))) /
      (1 + starRingEnd ℂ τ₁ * (z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z))))) := by
    have h1 := hω_rec z hz
    change ω z = z * ((deriv ω 0 + g z) / (1 + starRingEnd ℂ (deriv ω 0) * g z)) at h1
    rw [h1, hω1, hgz]
  rw [eq_one_add_div_one_sub_cayleySchwarzMap hp hz]
  change (1 + ω z) / (1 - ω z) = caratheodoryExtremalThree τ₁ τ₂ τ₃ z
  rw [hωz]
  exact (hext_eq hz).symm

/-- **Bidirectional third-order extremal uniqueness characterization.** For $p \in \mathcal{P}$,
$\|\tau_1\| < 1$, $\|\tau_2\| < 1$, and $\|\tau_3\| = 1$, $p$ has first three Taylor coefficients
matching the repaired Cho–Kowalczyk–Lecko parametrization at $(\tau_1, \tau_2, \tau_3)$ if and only
if $p$ agrees with `caratheodoryExtremalThree τ₁ τ₂ τ₃` on `Metric.ball (0 : ℂ) 1`. -/
theorem caratheodory_coeff_one_two_three_eq_iff_eqOn_caratheodoryExtremalThree {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ = 1) :
    (Complex.taylorCoeffZero p 1 = 2 * τ₁ ∧
      Complex.taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      Complex.taylorCoeffZero p 3 =
        2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) ↔
      Set.EqOn p (caratheodoryExtremalThree τ₁ τ₂ τ₃) (Metric.ball 0 1) := by
  refine ⟨fun ⟨hc₁, hc₂, hc₃⟩ ↦
      eqOn_caratheodoryExtremalThree_of_coeff_one_two_three hp hτ₁ hτ₂ hτ₃ hc₁ hc₂ hc₃,
    fun heq ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [Complex.taylorCoeffZero_congr_ball heq 1, taylorCoeffZero_caratheodoryExtremalThree_one]
  · rw [Complex.taylorCoeffZero_congr_ball heq 2, taylorCoeffZero_caratheodoryExtremalThree_two]
  · rw [Complex.taylorCoeffZero_congr_ball heq 3, taylorCoeffZero_caratheodoryExtremalThree_three]

/-- **Errata witness 1 (rational extremal discrepancy).** At $\tau_1 = i / 2$ ($\|\tau_1\| < 1$),
$\tau_2 = 0$ ($\|\tau_2\| < 1$), and $\tau_3 = 1$ ($\|\tau_3\| = 1$), the third Taylor coefficient
of `caratheodoryExtremalThree (I / 2) 0 1` does not equal the unbarred expression
$2 (i / 2)^3 + 2 (1 - (i / 2)^2) \cdot 1$. -/
theorem caratheodoryExtremalThree_coeff_three_ne_unbarred :
    Complex.taylorCoeffZero (caratheodoryExtremalThree (Complex.I / 2) 0 1) 3 ≠
      2 * (Complex.I / 2) ^ 3 + 2 * (1 - (Complex.I / 2) ^ 2) * 1 := by
  rw [taylorCoeffZero_caratheodoryExtremalThree_three]
  have hn1 : ‖(Complex.I / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  rw [hn1, norm_zero]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [pow_three, pow_two, Complex.ofReal_sub, Complex.ofReal_one] at hre
  norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.I_re, Complex.I_im] at hre

/-- **Errata witness 2 (non-existence in $\mathcal{P}$).** No normalized Carathéodory function
$p \in \mathcal{P}$ simultaneously has $c_1 = 2 (i / 2)$, $c_2 = 2 (i / 2)^2$, and the unbarred
third coefficient $c_3 = 2 (i / 2)^3 + 2 (1 - (i / 2)^2) \cdot 1$. -/
theorem not_exists_isNormalizedCaratheodory_unbarred_coeff_three :
    ¬ ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      Complex.taylorCoeffZero p 1 = 2 * (Complex.I / 2) ∧
      Complex.taylorCoeffZero p 2 = 2 * (Complex.I / 2) ^ 2 ∧
      Complex.taylorCoeffZero p 3 =
        2 * (Complex.I / 2) ^ 3 + 2 * (1 - (Complex.I / 2) ^ 2) * 1 := by
  rintro ⟨p, hp, hc₁, hc₂, hc₃⟩
  obtain ⟨τ₁, τ₂, τ₃, _, _, hτ₃_le, hp₁, hp₂, hp₃⟩ := exists_caratheodory_coeff_one_two_three hp
  have hτ₁_eq : τ₁ = Complex.I / 2 := by
    have h1 := hc₁.symm.trans hp₁
    linear_combination -h1 / 2
  subst hτ₁_eq
  have hn1 : ‖(Complex.I / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  have hτ₂_eq : τ₂ = 0 := by
    have h := hc₂.symm.trans hp₂
    rw [hn1] at h
    have h' : ((3 / 2 : ℝ) : ℂ) * τ₂ = 0 := by
      push_cast at h ⊢
      linear_combination -h
    exact (mul_eq_zero.mp h').resolve_left (by norm_num)
  subst hτ₂_eq
  have hisq : (Complex.I / 2 : ℂ) ^ 2 = -(1 / 4 : ℂ) := by
    rw [div_pow, Complex.I_sq]
    ring
  have hτ₃_eq : (3 / 2 : ℂ) * τ₃ = 5 / 2 := by
    have h := hc₃.symm.trans hp₃
    rw [hn1, norm_zero] at h
    push_cast at h
    have h' : 2 * (Complex.I / 2) ^ 3 + 2 * (1 - -(1 / 4 : ℂ)) * 1 =
        2 * (Complex.I / 2) ^ 3 + (3 / 2 : ℂ) * τ₃ := by
      rw [← hisq]
      linear_combination h
    linear_combination -h'
  have hnorm := congrArg norm hτ₃_eq
  rw [norm_mul] at hnorm
  have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have h52 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by norm_num
  rw [h32, h52] at hnorm
  linarith

end ChoKowalczykLecko

/-! ### 4. Ma–Minda real Fekete–Szegö inequality and equality characterizations -/

section MaMindaFeketeSzego

/-- The piecewise linear sharp Ma–Minda Fekete–Szegö bound on the normalized Carathéodory class
$\mathcal{P}$ for a real parameter $v \in \mathbb{R}$:
$$\mathrm{maMindaFeketeBound}(v) = \begin{cases}
  -4v + 2, & v < 0, \\
  2, & 0 \le v \le 1, \\
  4v - 2, & v > 1.
\end{cases}$$ -/
noncomputable def maMindaFeketeBound (v : ℝ) : ℝ :=
  if v < 0 then -4 * v + 2 else if v ≤ 1 then 2 else 4 * v - 2

/-- Definitional unfolding of `maMindaFeketeBound`. -/
theorem maMindaFeketeBound_def (v : ℝ) :
    maMindaFeketeBound v = if v < 0 then -4 * v + 2 else if v ≤ 1 then 2 else 4 * v - 2 := by
  rw [maMindaFeketeBound]

/-- Branch formula for `maMindaFeketeBound v` when `v < 0`. -/
theorem maMindaFeketeBound_of_lt_zero {v : ℝ} (hv : v < 0) :
    maMindaFeketeBound v = -4 * v + 2 := by
  rw [maMindaFeketeBound_def, ite_eq_left hv]

/-- Branch formula for `maMindaFeketeBound v` when `v ∈ Set.Icc 0 1`. -/
theorem maMindaFeketeBound_of_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    maMindaFeketeBound v = 2 := by
  rw [maMindaFeketeBound_def, ite_eq_right (not_lt.mpr hv.1), ite_eq_left hv.2]

/-- Branch formula for `maMindaFeketeBound v` when `1 < v`. -/
theorem maMindaFeketeBound_of_gt_one {v : ℝ} (hv : 1 < v) :
    maMindaFeketeBound v = 4 * v - 2 := by
  rw [maMindaFeketeBound_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hv)]

/-- Closed-form equivalence `maMindaFeketeBound v = 2 * max 1 |2 * v - 1|`. -/
theorem maMindaFeketeBound_eq_max (v : ℝ) :
    maMindaFeketeBound v = 2 * max 1 |2 * v - 1| := by
  by_cases hv0 : v < 0
  · rw [maMindaFeketeBound_of_lt_zero hv0, abs_of_neg (by linarith),
      max_eq_right (by linarith)]
    ring
  · by_cases hv1 : v ≤ 1
    · rw [maMindaFeketeBound_of_mem_Icc ⟨not_lt.mp hv0, hv1⟩,
        max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring
    · rw [maMindaFeketeBound_of_gt_one (not_le.mp hv1), abs_of_pos (by linarith),
        max_eq_right (by linarith)]
      ring

/-- **Ma–Minda real Fekete–Szegö inequality on $\mathcal{P}$.** For every normalized Carathéodory
function $p \in \mathcal{P}$ and every real parameter $v \in \mathbb{R}$,
$\|c_2 - v c_1^2\| \le \mathrm{maMindaFeketeBound}(v)$. -/
theorem norm_caratheodory_feketeSzego_real_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) (v : ℝ) :
    ‖Complex.taylorCoeffZero p 2 - (v : ℂ) * Complex.taylorCoeffZero p 1 ^ 2‖ ≤
      maMindaFeketeBound v := by
  rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_one, maMindaFeketeBound_eq_max]
  have hnorm : ‖2 * (v : ℂ) - 1‖ = |2 * v - 1| := by
    rw [show 2 * (v : ℂ) - 1 = ((2 * v - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  rw [← hnorm]
  exact hp.norm_feketeSzego_le (v : ℂ)

/-- **Ma–Minda Fekete–Szegö equality characterization for $v < 0$ or $v > 1$.** For
$p \in \mathcal{P}$ and $v < 0 \lor 1 < v$, equality
$\|c_2 - v c_1^2\| = \mathrm{maMindaFeketeBound}(v)$ holds if and only if $p$ agrees on
`Metric.ball (0 : ℂ) 1` with a rotation $z \mapsto (1 + u z) / (1 - u z)$ ($\|u\| = 1$) of the
Cayley–Carathéodory kernel. -/
theorem norm_caratheodory_feketeSzego_eq_iff_of_lt_zero_or_gt_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {v : ℝ} (hv : v < 0 ∨ 1 < v) :
    ‖Complex.taylorCoeffZero p 2 - (v : ℂ) * Complex.taylorCoeffZero p 1 ^ 2‖ =
      maMindaFeketeBound v ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn p (fun z ↦ (1 + u * z) / (1 - u * z)) (Metric.ball 0 1) := by
  have habs_gt : 1 < |2 * v - 1| := by
    rcases hv with hv0 | hv1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hbound_eq : maMindaFeketeBound v = 2 * |2 * v - 1| := by
    rw [maMindaFeketeBound_eq_max, max_eq_right habs_gt.le]
  have hnorm_12v : ‖((1 - 2 * v : ℝ) : ℂ)‖ = |2 * v - 1| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨τ₁, τ₂, hτ₁_le, hτ₂_le, hp₁, hp₂⟩ := hp.exists_coeff_one_two_repr
    have hexpr : Complex.taylorCoeffZero p 2 - (v : ℂ) * Complex.taylorCoeffZero p 1 ^ 2 =
        2 * (((1 - 2 * v : ℝ) : ℂ) * τ₁ ^ 2 + ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂) := by
      rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_one, hp₁, hp₂]
      push_cast
      ring
    have h1τ₁_nonneg : 0 ≤ 1 - ‖τ₁‖ ^ 2 := by nlinarith [norm_nonneg τ₁]
    have htri : ‖Complex.taylorCoeffZero p 2 - (v : ℂ) * Complex.taylorCoeffZero p 1 ^ 2‖ ≤
        2 * (|2 * v - 1| * ‖τ₁‖ ^ 2 + (1 - ‖τ₁‖ ^ 2)) := by
      rw [hexpr, norm_mul, Complex.norm_ofNat]
      have h1 := norm_add_le (((1 - 2 * v : ℝ) : ℂ) * τ₁ ^ 2) (((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂)
      rw [norm_mul, norm_pow, hnorm_12v, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1τ₁_nonneg] at h1
      have h2 : (1 - ‖τ₁‖ ^ 2) * ‖τ₂‖ ≤ 1 - ‖τ₁‖ ^ 2 :=
        mul_le_of_le_one_right h1τ₁_nonneg hτ₂_le
      linarith
    rw [heq, hbound_eq] at htri
    have hτ₁_sq : ‖τ₁‖ ^ 2 = 1 := by
      have hsq_le : ‖τ₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg τ₁]
      nlinarith
    have hτ₁_one : ‖τ₁‖ = 1 := by nlinarith [norm_nonneg τ₁]
    have hp_eq := hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hτ₁_one hp₁
    exact ⟨τ₁, hτ₁_one, fun z hz ↦ (hp_eq hz).trans (Complex.caratheodoryExtremalOne_apply τ₁ z)⟩
  · rintro ⟨u, hu, heq⟩
    have heq' : Set.EqOn p (Complex.caratheodoryExtremalOne u) (Metric.ball 0 1) :=
      fun z hz ↦ (heq hz).trans (Complex.caratheodoryExtremalOne_apply u z).symm
    rw [Complex.taylorCoeffZero_congr_ball heq' 1, Complex.taylorCoeffZero_congr_ball heq' 2,
      Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_two,
      Complex.deriv_caratheodoryExtremalOne_zero,
      Complex.iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two, hbound_eq]
    have hrew : 2 * u ^ 2 - (v : ℂ) * (2 * u) ^ 2 = 2 * ((1 - 2 * v : ℝ) : ℂ) * u ^ 2 := by
      push_cast; ring
    rw [hrew, norm_mul, norm_mul, Complex.norm_ofNat, hnorm_12v, norm_pow, hu, one_pow, mul_one]

/-- **Ma–Minda Fekete–Szegö equality characterization for $0 < v < 1$.** For $p \in \mathcal{P}$
and $0 < v < 1$, equality $\|c_2 - v c_1^2\| = 2$ holds if and only if $p$ agrees on
`Metric.ball (0 : ℂ) 1` with a rotation $z \mapsto (1 + (u z)^2) / (1 - (u z)^2)$ ($\|u\| = 1$) of
$(1 + z^2)/(1 - z^2)$. -/
theorem norm_caratheodory_feketeSzego_eq_iff_of_mem_Ioo {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ‖Complex.taylorCoeffZero p 2 - (v : ℂ) * Complex.taylorCoeffZero p 1 ^ 2‖ = 2 ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧
        Set.EqOn p (fun z ↦ (1 + (u * z) ^ 2) / (1 - (u * z) ^ 2)) (Metric.ball 0 1) := by
  have habs_lt : |1 - 2 * v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hnorm_12v : ‖((1 - 2 * v : ℝ) : ℂ)‖ = |1 - 2 * v| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨τ₁, τ₂, hτ₁_le, hτ₂_le, hp₁, hp₂⟩ := hp.exists_coeff_one_two_repr
    have hexpr : Complex.taylorCoeffZero p 2 - (v : ℂ) * Complex.taylorCoeffZero p 1 ^ 2 =
        2 * (((1 - 2 * v : ℝ) : ℂ) * τ₁ ^ 2 + ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂) := by
      rw [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_one, hp₁, hp₂]
      push_cast
      ring
    have h1τ₁_nonneg : 0 ≤ 1 - ‖τ₁‖ ^ 2 := by nlinarith [norm_nonneg τ₁]
    have htri : ‖Complex.taylorCoeffZero p 2 - (v : ℂ) * Complex.taylorCoeffZero p 1 ^ 2‖ ≤
        2 * (|1 - 2 * v| * ‖τ₁‖ ^ 2 + (1 - ‖τ₁‖ ^ 2) * ‖τ₂‖) := by
      rw [hexpr, norm_mul, Complex.norm_ofNat]
      have h1 := norm_add_le (((1 - 2 * v : ℝ) : ℂ) * τ₁ ^ 2) (((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂)
      rw [norm_mul, norm_pow, hnorm_12v, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1τ₁_nonneg] at h1
      linarith
    rw [heq] at htri
    have hτ₂_bound : (1 - ‖τ₁‖ ^ 2) * ‖τ₂‖ ≤ 1 - ‖τ₁‖ ^ 2 :=
      mul_le_of_le_one_right h1τ₁_nonneg hτ₂_le
    have hτ₁_sq_zero : ‖τ₁‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖τ₁‖]
    have hτ₁_zero : τ₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hτ₁_sq_zero)
    subst hτ₁_zero
    rw [norm_zero] at htri
    have hτ₂_one : ‖τ₂‖ = 1 := by linarith
    let u : ℂ := Complex.exp (((Complex.arg τ₂ / 2 : ℝ) : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg τ₂ / 2)
    have hu_sq : u ^ 2 = τ₂ := by
      dsimp only [u]
      rw [sq, ← Complex.exp_add,
        show ((Complex.arg τ₂ / 2 : ℝ) : ℂ) * Complex.I +
            ((Complex.arg τ₂ / 2 : ℝ) : ℂ) * Complex.I =
          (Complex.arg τ₂ : ℂ) * Complex.I by push_cast; ring]
      have hpolar := Complex.norm_mul_exp_arg_mul_I τ₂
      rw [hτ₂_one, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    have hp_eq := hp.eqOn_caratheodoryExtremalTwo_of_coeff (by simp) hτ₂_one hp₁ hp₂
    refine ⟨u, hu_norm, fun z hz ↦ ?_⟩
    rw [hp_eq hz, Complex.caratheodoryExtremalTwo_apply, ← hu_sq]
    simp only [map_zero, zero_mul, add_zero, sub_zero, mul_pow]
  · rintro ⟨u, hu, heq⟩
    have hu2_norm : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
    have heq' : Set.EqOn p (Complex.caratheodoryExtremalTwo 0 (u ^ 2)) (Metric.ball 0 1) := by
      intro z hz
      rw [heq hz, Complex.caratheodoryExtremalTwo_apply]
      simp only [map_zero, zero_mul, add_zero, sub_zero, mul_pow]
    rw [Complex.taylorCoeffZero_congr_ball heq' 1, Complex.taylorCoeffZero_congr_ball heq' 2,
      Complex.taylorCoeffZero_one, Complex.taylorCoeffZero_two,
      Complex.deriv_caratheodoryExtremalTwo_zero,
      Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, norm_zero, sub_zero,
      Complex.ofReal_one, mul_one, sub_zero, norm_mul, Complex.norm_ofNat, hu2_norm]

end MaMindaFeketeSzego

end Papers.arxiv_2608_06667
