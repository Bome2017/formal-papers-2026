module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Hankel,
   Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of
   Biholomorphic Mappings on Complex Banach Spaces", arXiv:2607.12511,
   https://arxiv.org/abs/2607.12511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12511.BanachLemmas
public import Papers.arxiv_2607_12511.DiskBounds

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Main Determinant and Zalcman Functional Bounds on Complex Banach Spaces

This module formalizes Sections 3--6 of Sarkar and Das (`arXiv:2607.12511`): sharp upper and lower
bounds for the second Hankel determinant $H_2(2)(F)$, the third-order Toeplitz determinants
$T_3(1)(F)$ and $T_3(2)(F)$, the third-order Hermitian--Toeplitz determinant $T_{3,1}(F)$, and
the generalized Zalcman functional $J_{2,3}(F)$ for normalized locally biholomorphic mappings in
$\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ ($1/2 \le \lambda \le 1$) on a complex Banach space
$X$, together with all sharpness examples and a non-radial intended-domain witness on
$\mathbb{C}^2$.

## Main declarations

* `theorem_H1_hankel_scalar`, `theorem_H2_hankel_homog`, `example_3_1_sharpness`,
  `example_3_1_true_coefficients`: Theorems 3.1 and 3.2 and Example 3.1.
* `theorem_T1_toeplitz_scalar`, `theorem_T2_toeplitz_homog`, `example_4_1_sharpness`,
  `example_4_1_true_A4`: Theorems 4.1 and 4.2 and Example 4.1.
* `theorem_HT1_hermitian_toeplitz_scalar`, `theorem_HT2_hermitian_toeplitz_homog`,
  `example_5_1_upper_sharpness_case1`, `example_5_1_upper_sharpness_case2`,
  `example_5_2_lower_sharpness`: Theorems 5.1 and 5.2 and Examples 5.1 and 5.2.
* `theorem_J1_zalcman_scalar`, `theorem_J2_zalcman_homog`, `example_6_2_sharpness`,
  `example_6_2_true_coefficients`: Theorems 6.1 and 6.2 and Example 6.2.
* `exists_nonradial_ozakiTypeB_finTwo`: explicit non-radial mapping on
  `EuclideanSpace ℂ (Fin 2)` satisfying both `IsOzakiTypeB` and `HasHomogRadialTaylor`.

## Source correspondence

In `Ozaki_convex_like.tex` (Sections 3--6):
* Theorem 3.1, Example 3.1, Theorem 3.2:
  `theorem_H1_hankel_scalar`, `example_3_1_sharpness`, `theorem_H2_hankel_homog`.
* Theorem 4.1, Example 4.1, Theorem 4.2:
  `theorem_T1_toeplitz_scalar`, `example_4_1_sharpness`, `theorem_T2_toeplitz_homog`.
* Theorem 5.1, Examples 5.1--5.2, Theorem 5.2:
  `theorem_HT1_hermitian_toeplitz_scalar`, `example_5_1_upper_sharpness_case1`,
  `example_5_1_upper_sharpness_case2`, `example_5_2_lower_sharpness`,
  `theorem_HT2_hermitian_toeplitz_homog`.
* Theorem 6.1, Example 6.2, Theorem 6.2:
  `theorem_J1_zalcman_scalar`, `example_6_2_sharpness`, `theorem_J2_zalcman_homog`.

## Formalization Notes

* Example 3.1 (`Ozaki_convex_like.tex:830, 833, 839, 840`): displays $12(3 - 2\lambda)$ instead of
  $4(3 - 2\lambda)$ in $A_3$ and $108\lambda^2$ instead of $60\lambda^2$ in $A_4$; verified in
  `example_3_1_true_coefficients`.
* Example 4.1 (`Ozaki_convex_like.tex:956, 963`): omits the imaginary unit $i$ in $A_4$; verified
  in `example_4_1_true_A4`.
* Section 6 (`Ozaki_convex_like.tex:1233, 1241--1253`): includes an extraneous $\lambda$ in the
  denominator of $u_0$ on line 1233 and intermediate polynomial typos in $A_3$ and $A_4$; verified
  in `example_6_2_true_coefficients`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2607_12511

section MainBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-! ### Helper bridges from directional coefficients to 1D functionals -/

/-- Given any normalized Carathéodory function $p \in \mathcal{P}$ and $1/2 \le \lambda \le 1$,
constructs a function $f \in \mathcal{F}_O(\lambda)$ whose Taylor coefficients $a_2, a_3, a_4$
agree with the Ozaki coefficient formulas `\eqref{eq:coefficients}` evaluated at $p$. -/
private lemma exists_ozakiCloseToConvex_of_caratheodory {lam : ℝ}
    (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p) :
    ∃ f : ℂ → ℂ, IsOzakiCloseToConvex lam f ∧
      taylorCoeff f 2 = (1 / 4 : ℂ) * taylorCoeff p 1 * ((1 + 2 * lam : ℝ) : ℂ) ∧
      taylorCoeff f 3 = (1 / 12 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
        (taylorCoeff p 2 + (1 / 2 : ℂ) * taylorCoeff p 1 ^ 2 * ((1 + 2 * lam : ℝ) : ℂ)) ∧
      taylorCoeff f 4 = (1 / 24 : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
        (taylorCoeff p 3 + (3 / 4 : ℂ) * taylorCoeff p 1 * taylorCoeff p 2 *
            ((1 + 2 * lam : ℝ) : ℂ) +
          (1 / 8 : ℂ) * taylorCoeff p 1 ^ 3 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hp_cara, hp0⟩ := Complex.isNormalizedCaratheodory_iff.mp hp
  have hp_diff : DifferentiableOn ℂ p (Metric.ball (0 : ℂ) 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp hp_cara).1
  let h : ℂ → ℂ := fun z ↦ ((1 / 2 + lam : ℝ) : ℂ) * dslope p 0 z
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const _).mul
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hp_diff)
  obtain ⟨H₀, hH₀⟩ := DifferentiableOn.isExactOn_ball hh_diff
  let H : ℂ → ℂ := fun z ↦ H₀ z - H₀ 0
  have hH : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt H (h z) z := fun z hz ↦
    (hH₀ z hz).sub_const (H₀ 0)
  have hH0 : H 0 = 0 := sub_self (H₀ 0)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (H z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hH z hz).differentiableAt.cexp.differentiableWithinAt
  obtain ⟨F₀, hF₀⟩ := DifferentiableOn.isExactOn_ball hg_diff
  let f : ℂ → ℂ := fun z ↦ F₀ z - F₀ 0
  have hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (g z) z := fun z hz ↦
    (hF₀ z hz).sub_const (F₀ 0)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hf z hz).differentiableAt.differentiableWithinAt
  have hf0 : f 0 = 0 := sub_self (F₀ 0)
  have hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = g z := fun z hz ↦ (hf z hz).deriv
  have hf'0 : deriv f 0 = 1 := by simp [hf' 0 h0, g, hH0]
  have hf'_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦ by
    rw [hf' z hz]; exact Complex.exp_ne_zero _
  have hf'' : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z = g z * h z := fun z hz ↦ by
    have hev : deriv f =ᶠ[𝓝 z] g :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hf' w hw
    have hg_deriv : HasDerivAt g (g z * h z) z := by
      simpa [g, mul_comm] using (hH z hz).cexp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hg_deriv.deriv]
  have hcar_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * iteratedDeriv 2 f z / deriv f z =
        ((1 / 2 + lam : ℝ) : ℂ) * p z + ((1 / 2 - lam : ℝ) : ℂ) := fun z hz ↦ by
    rw [hf' z hz, hf'' z hz]
    have hg_ne : g z ≠ 0 := Complex.exp_ne_zero _
    have hzh : z * h z = ((1 / 2 + lam : ℝ) : ℂ) * (p z - 1) := by
      dsimp [h]
      have hzd : z * dslope p 0 z = p z - 1 := by
        by_cases hz0 : z = 0
        · subst hz0; simp [hp0]
        · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hp0, mul_div_cancel₀ _ hz0]
      calc z * (((1 / 2 + lam : ℝ) : ℂ) * dslope p 0 z)
          = ((1 / 2 + lam : ℝ) : ℂ) * (z * dslope p 0 z) := by ring
        _ = ((1 / 2 + lam : ℝ) : ℂ) * (p z - 1) := by rw [hzd]
    calc 1 + z * (g z * h z) / g z
        = 1 + z * h z := by
            rw [show z * (g z * h z) = g z * (z * h z) by ring, mul_div_cancel_left₀ _ hg_ne]
      _ = 1 + ((1 / 2 + lam : ℝ) : ℂ) * (p z - 1) := by rw [hzh]
      _ = ((1 / 2 + lam : ℝ) : ℂ) * p z + ((1 / 2 - lam : ℝ) : ℂ) := by push_cast; ring
  have hf_oz : IsOzakiCloseToConvex lam f :=
    isOzakiCloseToConvex_iff_exists_caratheodory.mpr
      ⟨hlam1, hlam2, hf_diff, hf0, hf'0, hf'_ne, p, hp, hcar_eq⟩
  -- Compute `taylorCoeff f 2, 3, 4` directly from `f' = g = exp H` and `H' = h = α * dslope p 0`.
  set α : ℂ := ((1 / 2 + lam : ℝ) : ℂ)
  have hp_an : AnalyticAt ℂ p 0 := (hp_diff.analyticOnNhd isOpen_ball) 0 h0
  have hd_an : AnalyticAt ℂ (dslope p 0) 0 :=
    (((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hp_diff).analyticOnNhd
      isOpen_ball) 0 h0
  have hh_an : AnalyticAt ℂ h 0 := analyticAt_const.mul hd_an
  have hg_an : AnalyticAt ℂ g 0 := (hg_diff.analyticOnNhd isOpen_ball) 0 h0
  have hg0 : g 0 = 1 := by simp [g, hH0]
  have h_deriv_ev : ∀ n : ℕ, iteratedDeriv n h 0 = α * iteratedDeriv n (dslope p 0) 0 := by
    have hconst : ∀ (m : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u 0 →
        iteratedDeriv m (fun w ↦ α * u w) 0 = α * iteratedDeriv m u 0 := by
      intro m
      induction m with
      | zero => intro u _; simp
      | succ m ihm =>
        intro u hu
        have hev : deriv (fun w ↦ α * u w) =ᶠ[𝓝 0] fun w ↦ α * deriv u w := by
          filter_upwards [AnalyticAt.eventually_analyticAt hu] with w hw
          exact ((AnalyticAt.differentiableAt hw).hasDerivAt.const_mul α).deriv
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ihm (deriv u) (AnalyticAt.deriv hu),
          ← iteratedDeriv_succ']
    exact fun n ↦ hconst n (dslope p 0) hd_an
  -- Relate `iteratedDeriv k (dslope p 0) 0` to `iteratedDeriv (k + 1) p 0` via
  -- `p w = 1 + w * dslope p 0 w`.
  have hp_eq_dslope : p = fun w ↦ 1 + w * dslope p 0 w := by
    ext w
    by_cases hw : w = 0
    · subst hw; simp [hp0]
    · rw [dslope_of_ne _ hw, slope_def_field, sub_zero, hp0, mul_div_cancel₀ _ hw, add_sub_cancel]
  have hd_mul_deriv : ∀ k : ℕ,
      iteratedDeriv (k + 1) (fun w ↦ w * dslope p 0 w) 0 =
        (k + 1 : ℂ) * iteratedDeriv k (dslope p 0) 0 := by
    have hgen : ∀ (m : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u 0 →
        iteratedDeriv (m + 1) (fun w ↦ w * u w) 0 = (m + 1 : ℂ) * iteratedDeriv m u 0 := by
      intro m
      induction m with
      | zero =>
        intro u hu
        rw [iteratedDeriv_one, iteratedDeriv_zero]
        have hd := ((hasDerivAt_id (0 : ℂ)).mul (AnalyticAt.differentiableAt hu).hasDerivAt).deriv
        change deriv (id * u) 0 = ((0 : ℕ) + 1 : ℂ) * u 0
        rw [hd]; simp
      | succ m ihm =>
        intro u hu
        have hev : deriv (fun w ↦ w * u w) =ᶠ[𝓝 0] fun w ↦ u w + w * deriv u w := by
          filter_upwards [AnalyticAt.eventually_analyticAt hu] with w hw
          have hd := ((hasDerivAt_id w).mul (AnalyticAt.differentiableAt hw).hasDerivAt).deriv
          change deriv (id * u) w = u w + w * deriv u w
          rw [hd]; simp
        have hdu : AnalyticAt ℂ (deriv u) 0 := AnalyticAt.deriv hu
        have hwu : AnalyticAt ℂ (fun w ↦ w * deriv u w) 0 := analyticAt_id.mul hdu
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
        change iteratedDeriv (m + 1) (u + fun w ↦ w * deriv u w) 0 =
          (↑(m + 1) + 1) * iteratedDeriv (m + 1) u 0
        rw [iteratedDeriv_add (AnalyticAt.contDiffAt hu) (AnalyticAt.contDiffAt hwu),
          ihm (deriv u) hdu, ← iteratedDeriv_succ']
        push_cast; ring
    exact fun k ↦ hgen k (dslope p 0) hd_an
  have hp_dslope_rel : ∀ k : ℕ,
      iteratedDeriv (k + 1) p 0 = (k + 1 : ℂ) * iteratedDeriv k (dslope p 0) 0 := by
    intro k
    have h1 : iteratedDeriv (k + 1) p 0 =
        iteratedDeriv (k + 1) ((fun _ : ℂ ↦ (1 : ℂ)) + fun w ↦ w * dslope p 0 w) 0 :=
      congrArg (fun u ↦ iteratedDeriv (k + 1) u 0) hp_eq_dslope
    have hadd := iteratedDeriv_add
      (f := fun _ : ℂ ↦ (1 : ℂ)) (g := fun w ↦ w * dslope p 0 w) (n := k + 1) (x := 0)
      contDiffAt_const (AnalyticAt.contDiffAt (analyticAt_id.mul hd_an))
    rw [h1, hadd, hd_mul_deriv k]
    simp [iteratedDeriv_succ']
  have hh0 : h 0 = α * iteratedDeriv 1 p 0 := by
    have h1 := hp_dslope_rel 0
    simp only [Nat.zero_add, iteratedDeriv_zero] at h1
    rw [← iteratedDeriv_zero (f := h), h_deriv_ev 0, iteratedDeriv_zero, h1]
    ring
  have hh1 : deriv h 0 = (α / 2) * iteratedDeriv 2 p 0 := by
    have h2 : iteratedDeriv 2 p 0 = 2 * iteratedDeriv 1 (dslope p 0) 0 := by
      convert hp_dslope_rel 1 using 2; norm_num
    rw [← iteratedDeriv_one, h_deriv_ev 1, h2]
    ring
  have hh2 : iteratedDeriv 2 h 0 = (α / 3) * iteratedDeriv 3 p 0 := by
    have h3 : iteratedDeriv 3 p 0 = 3 * iteratedDeriv 2 (dslope p 0) 0 := by
      convert hp_dslope_rel 2 using 2; norm_num
    rw [h_deriv_ev 2, h3]
    ring
  -- Differentiate `g' = g * h` twice more at `0`.
  have hg'_ev : deriv g =ᶠ[𝓝 0] fun z ↦ g z * h z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    simpa [g, mul_comm] using ((hH z hz).cexp).deriv
  have hg''_ev : iteratedDeriv 2 g =ᶠ[𝓝 0] fun z ↦ g z * (h z ^ 2 + deriv h z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    filter_upwards [hg'_ev.deriv, ball_mem_nhds (0 : ℂ) one_pos,
      AnalyticAt.eventually_analyticAt hh_an] with z hz hz_ball hhz
    have hd1 : HasDerivAt g (g z * h z) z := by
      simpa [g, mul_comm] using (hH z hz_ball).cexp
    have hd2 : HasDerivAt h (deriv h z) z := (AnalyticAt.differentiableAt hhz).hasDerivAt
    rw [hz]
    exact (hd1.mul hd2).deriv.trans (by ring)
  have hg'''_at0 : iteratedDeriv 3 g 0 =
      h 0 ^ 3 + 3 * h 0 * deriv h 0 + iteratedDeriv 2 h 0 := by
    rw [iteratedDeriv_succ, hg''_ev.deriv_eq]
    have hd_g : HasDerivAt g (g 0 * h 0) 0 := by
      simpa [g, mul_comm] using (hH 0 h0).cexp
    have hd_h : HasDerivAt h (deriv h 0) 0 := (AnalyticAt.differentiableAt hh_an).hasDerivAt
    have hd_dh : HasDerivAt (deriv h) (iteratedDeriv 2 h 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (AnalyticAt.differentiableAt (AnalyticAt.deriv hh_an)).hasDerivAt
    have hd_rhs : HasDerivAt (g * (fun z ↦ h z ^ 2 + deriv h z))
        ((g 0 * h 0) * (h 0 ^ 2 + deriv h 0) +
          g 0 * (2 * h 0 ^ 1 * deriv h 0 + iteratedDeriv 2 h 0)) 0 :=
      hd_g.mul ((hd_h.pow 2).add hd_dh)
    change deriv (g * (fun z ↦ h z ^ 2 + deriv h z)) 0 = _
    rw [hd_rhs.deriv, hg0]
    ring
  have hf_ev : deriv f =ᶠ[𝓝 0] g :=
    Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) one_pos) fun z hz ↦ hf' z hz
  have hf_d2 : iteratedDeriv 2 f 0 = h 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf_ev.deriv_eq, hg'_ev.self_of_nhds]
    dsimp only; rw [hg0, one_mul]
  have hf_d3 : iteratedDeriv 3 f 0 = h 0 ^ 2 + deriv h 0 := by
    rw [iteratedDeriv_succ', hf_ev.iteratedDeriv_eq, hg''_ev.self_of_nhds]
    dsimp only; rw [hg0, one_mul]
  have hf_d4 : iteratedDeriv 4 f 0 = h 0 ^ 3 + 3 * h 0 * deriv h 0 + iteratedDeriv 2 h 0 := by
    rw [iteratedDeriv_succ', hf_ev.iteratedDeriv_eq, hg'''_at0]
  have hc_eq : ((1 + 2 * lam : ℝ) : ℂ) = 2 * α := by dsimp [α]; push_cast; ring
  refine ⟨f, hf_oz, ?_, ?_, ?_⟩
  · simp only [taylorCoeff_def, Nat.factorial]
    rw [hf_d2, hh0, hc_eq]
    push_cast; ring
  · simp only [taylorCoeff_def, Nat.factorial]
    rw [hf_d3, hh0, hh1, hc_eq]
    push_cast; ring
  · simp only [taylorCoeff_def, Nat.factorial]
    rw [hf_d4, hh0, hh1, hh2, hc_eq]
    push_cast; ring

private lemma radialLift_map_functionals {f : ℂ → ℂ} {u : X} (hu : ‖u‖ = 1)
    {T_u : StrongDual ℂ X} (hT : T_u ∈ supportFunctionals u)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hf'0 : deriv f 0 = 1) :
    mapHankelDet (radialLift f T_u) T_u u 2 2 = funcHankelDet f 2 2 ∧
      mapToeplitzDet (radialLift f T_u) T_u u 3 1 = funcToeplitzDet f 3 1 ∧
      mapToeplitzDet (radialLift f T_u) T_u u 3 2 = funcToeplitzDet f 3 2 ∧
      mapHermitianToeplitzDet (radialLift f T_u) T_u u 3 1 = funcHermitianToeplitzDet f 3 1 ∧
      mapZalcman (radialLift f T_u) T_u u 2 3 = funcZalcman f 2 3 := by
  have hc2 : dirCoeff (radialLift f T_u) T_u u 2 = taylorCoeff f 2 :=
    dirCoeff_radialLift hu hT hf_diff hf0 hf'0 (by decide)
  have hc3 : dirCoeff (radialLift f T_u) T_u u 3 = taylorCoeff f 3 :=
    dirCoeff_radialLift hu hT hf_diff hf0 hf'0 (by decide)
  have hc4 : dirCoeff (radialLift f T_u) T_u u 4 = taylorCoeff f 4 :=
    dirCoeff_radialLift hu hT hf_diff hf0 hf'0 (by decide)
  have ha1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf'0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mapHankelDet_def, funcHankelDet_def,
      hankelDet_two_two_eq, hankelDet_two_two_eq, hc2, hc3, hc4]
  · rw [mapToeplitzDet_def, funcToeplitzDet_def,
      toeplitzDet_three_one_eq (dirCoeff_one _ _ _), toeplitzDet_three_one_eq ha1, hc2, hc3]
  · rw [mapToeplitzDet_def, funcToeplitzDet_def,
      toeplitzDet_three_two_eq, toeplitzDet_three_two_eq, hc2, hc3, hc4]
  · rw [mapHermitianToeplitzDet_def, funcHermitianToeplitzDet_def,
      hermitianToeplitzDet_three_one_eq (dirCoeff_one _ _ _),
      hermitianToeplitzDet_three_one_eq ha1, hc2, hc3]
  · rw [mapZalcman_def, funcZalcman_def,
      zalcmanFunctional_two_three_eq, zalcmanFunctional_two_three_eq, hc2, hc3, hc4]

/-! ### Section 3: Second Hankel determinant $H_2(2)(F)$ -/

/-- **Theorem 3.1.** Let $g \in H(\mathbb{B}, \mathbb{C})$ satisfy $g(0) = 1$, and
define $F(x) = g(x) x$. If $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$), then for every $x_0 \in X$ with $\|x_0\| = 1$ and $T_{x_0} \in T(x_0)$,
$\lvert H_2(2)(F) \rvert \le \frac{(1 + 2\lambda)^2 (17 - 10\lambda)}{192(3 - 2\lambda)}$. -/
theorem theorem_H1_hankel_scalar {lam : ℝ} {g : X → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1)) (hg0 : g 0 = 1)
    (hF : IsOzakiTypeB lam (fun x ↦ g x • x))
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ‖mapHankelDet (fun x ↦ g x • x) T_x₀ x₀ 2 2‖ ≤
      (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) := by
  obtain ⟨hf_oz, hcoeff⟩ := lemma_L2_slice_of_mem_ozakiTypeB hg hg0 hF hx₀
  have heq : mapHankelDet (fun x ↦ g x • x) T_x₀ x₀ 2 2 =
      funcHankelDet (fun ξ ↦ g (ξ • x₀) * ξ) 2 2 := by
    rw [mapHankelDet_def, funcHankelDet_def,
      hankelDet_two_two_eq, hankelDet_two_two_eq,
      hcoeff hT (by decide), hcoeff hT (by decide), hcoeff hT (by decide)]
  rw [heq]
  exact theoremA_hankel hf_oz

/-- **Example 3.1 (Sharpness of Theorems 3.1 and 3.2).** For any $1/2 \le \lambda \le 1$,
$x_0 \in \partial\mathbb{B}$, and $T_{x_0} \in T(x_0)$, the radial lift $F$ of
$f(z) = \int_0^z (1 - t_0 t + t^2)^{-(1/2+\lambda)}\,dt$ with $t_0 = \sqrt{2/(3 - 2\lambda)}$
belongs to $\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ and attains equality in Theorems 3.1
and 3.2. -/
theorem example_3_1_sharpness {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let t₀ : ℝ := Real.sqrt (2 / (3 - 2 * lam))
    let F : X → X := radialLift (ozakiQuadExtremal lam t₀) T_x₀
    IsOzakiTypeB lam F ∧
      ‖mapHankelDet F T_x₀ x₀ 2 2‖ =
        (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) := by
  intro t₀ F
  obtain ⟨_, hf_oz, hf_sch, hsharp⟩ := theoremA_hankel_sharp hlam1 hlam2
  have hF_oz := lemma_L1_radialLift_mem_ozakiTypeB hx₀ hT hf_sch hf_oz
  obtain ⟨hH, _, _, _, _⟩ := radialLift_map_functionals hx₀ hT hf_oz.2.2.1
    hf_oz.2.2.2.1 hf_oz.2.2.2.2.1
  exact ⟨hF_oz, by rw [hH, hsharp]⟩

/-- Verification of the exact directional coefficients $A_2, A_3, A_4$ in Example 3.1
(correcting the intermediate denominator $12(3-2\lambda) \to 4(3-2\lambda)$ in $A_3$ and
coefficient $108\lambda^2 \to 60\lambda^2$ in $A_4$ in `Ozaki_convex_like.tex:839--840`). -/
theorem example_3_1_true_coefficients {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let t₀ : ℝ := Real.sqrt (2 / (3 - 2 * lam))
    let F : X → X := radialLift (ozakiQuadExtremal lam t₀) T_x₀
    dirCoeff F T_x₀ x₀ 2 = ((1 + 2 * lam) * t₀ / 4 : ℝ) ∧
      dirCoeff F T_x₀ x₀ 3 = (((1 + 2 * lam) * (2 * lam - 1) / (4 * (3 - 2 * lam)) : ℝ) : ℂ) ∧
      dirCoeff F T_x₀ x₀ 4 =
        (((56 * lam ^ 3 + 60 * lam ^ 2 - 62 * lam - 39) * t₀ /
          (96 * (3 - 2 * lam)) : ℝ) : ℂ) := by
  intro t₀ F
  have ht₀_le : |t₀| ≤ 2 := (theoremA_hankel_sharp hlam1 hlam2).1
  have hf_oz := ozakiQuadExtremal_isOzakiCloseToConvex hlam1 hlam2 ht₀_le
  have h3m2_pos : 0 < 3 - 2 * lam := by linarith
  have ht₀_sq : t₀ ^ 2 = 2 / (3 - 2 * lam) := Real.sq_sqrt (by positivity)
  have h3m2 : (3 - 2 * lam : ℝ) ≠ 0 := h3m2_pos.ne'
  obtain ⟨ha2, ha3, ha4⟩ := ozakiQuadExtremal_taylorCoeff lam ht₀_le
  have hc2 : dirCoeff F T_x₀ x₀ 2 = taylorCoeff (ozakiQuadExtremal lam t₀) 2 :=
    dirCoeff_radialLift hx₀ hT hf_oz.2.2.1 hf_oz.2.2.2.1 hf_oz.2.2.2.2.1 (by decide)
  have hc3 : dirCoeff F T_x₀ x₀ 3 = taylorCoeff (ozakiQuadExtremal lam t₀) 3 :=
    dirCoeff_radialLift hx₀ hT hf_oz.2.2.1 hf_oz.2.2.2.1 hf_oz.2.2.2.2.1 (by decide)
  have hc4 : dirCoeff F T_x₀ x₀ 4 = taylorCoeff (ozakiQuadExtremal lam t₀) 4 :=
    dirCoeff_radialLift hx₀ hT hf_oz.2.2.1 hf_oz.2.2.2.1 hf_oz.2.2.2.2.1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc2, ha2]; push_cast; ring
  · rw [hc3, ha3]
    norm_cast
    rw [ht₀_sq]
    field_simp [h3m2]
    ring
  · rw [hc4, ha4]
    norm_cast
    rw [ht₀_sq]
    field_simp [h3m2]
    ring

/-- **Theorem 3.2.** Let $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$) satisfy the homogeneous radial Taylor condition `\eqref{cc1}`
(`HasHomogRadialTaylor F`). Then for every $x_0 \in X$ with $\|x_0\| = 1$ and
$T_{x_0} \in T(x_0)$,
$\lvert H_2(2)(F) \rvert \le \frac{(1 + 2\lambda)^2 (17 - 10\lambda)}{192(3 - 2\lambda)}$. -/
theorem theorem_H2_hankel_homog {lam : ℝ} {F : X → X}
    (hF : IsOzakiTypeB lam F) (hcc : HasHomogRadialTaylor F)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ‖mapHankelDet F T_x₀ x₀ 2 2‖ ≤
      (1 + 2 * lam) ^ 2 * (17 - 10 * lam) / (192 * (3 - 2 * lam)) := by
  obtain ⟨p, hp, hA2, hA3, hA4⟩ := lemma_L4_dirCoeff_of_homogRadialTaylor hF hcc hx₀ hT
  obtain ⟨f, hf_oz, ha2, ha3, ha4⟩ := exists_ozakiCloseToConvex_of_caratheodory hF.1 hF.2.1 hp
  have heq : mapHankelDet F T_x₀ x₀ 2 2 = funcHankelDet f 2 2 := by
    rw [mapHankelDet_def, funcHankelDet_def,
      hankelDet_two_two_eq, hankelDet_two_two_eq, hA2, hA3, hA4, ha2, ha3, ha4]
  rw [heq]
  exact theoremA_hankel hf_oz

/-! ### Section 4: Toeplitz determinants $T_3(1)(F)$ and $T_3(2)(F)$ -/

/-- **Theorem 4.1.** Let $g \in H(\mathbb{B}, \mathbb{C})$ satisfy $g(0) = 1$, and
define $F(x) = g(x) x$. If $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$), then for every $x_0 \in X$ with $\|x_0\| = 1$ and $T_{x_0} \in T(x_0)$,
$\lvert T_3(1)(F) \rvert \le \frac{(4 + 3\lambda + 2\lambda^2)(7 + 6\lambda + 8\lambda^2)}{18}$ and
$\lvert T_3(2)(F) \rvert \le \frac{(1 + 2\lambda)^3 (9 + 5\lambda + 2\lambda^2)
(25 + 17\lambda + 10\lambda^2)}{864}$. -/
theorem theorem_T1_toeplitz_scalar {lam : ℝ} {g : X → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1)) (hg0 : g 0 = 1)
    (hF : IsOzakiTypeB lam (fun x ↦ g x • x))
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ‖mapToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 1‖ ≤
        (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 ∧
      ‖mapToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 2‖ ≤
        (1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) *
          (25 + 17 * lam + 10 * lam ^ 2) / 864 := by
  obtain ⟨hf_oz, hcoeff⟩ := lemma_L2_slice_of_mem_ozakiTypeB hg hg0 hF hx₀
  have ha1 : taylorCoeff (fun ξ ↦ g (ξ • x₀) * ξ) 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  have heq1 : mapToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 1 =
      funcToeplitzDet (fun ξ ↦ g (ξ • x₀) * ξ) 3 1 := by
    rw [mapToeplitzDet_def, funcToeplitzDet_def,
      toeplitzDet_three_one_eq (dirCoeff_one _ _ _), toeplitzDet_three_one_eq ha1,
      hcoeff hT (by decide), hcoeff hT (by decide)]
  have heq2 : mapToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 2 =
      funcToeplitzDet (fun ξ ↦ g (ξ • x₀) * ξ) 3 2 := by
    rw [mapToeplitzDet_def, funcToeplitzDet_def,
      toeplitzDet_three_two_eq, toeplitzDet_three_two_eq,
      hcoeff hT (by decide), hcoeff hT (by decide), hcoeff hT (by decide)]
  rw [heq1, heq2]
  exact ⟨theoremB_toeplitz_one hf_oz, theoremC_toeplitz_two hf_oz⟩

/-- **Example 4.1 (Sharpness of Theorems 4.1 and 4.2).** For any $1/2 \le \lambda \le 1$,
$x_0 \in \partial\mathbb{B}$, and $T_{x_0} \in T(x_0)$, the radial lift $F$ of
$f(z) = \frac{1}{2 i \lambda}\bigl((1 - i z)^{-2\lambda} - 1\bigr)$ belongs to
$\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ and attains equality in both bounds of
Theorems 4.1 and 4.2. -/
theorem example_4_1_sharpness {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let F : X → X := radialLift (ozakiLinearExtremal lam Complex.I) T_x₀
    IsOzakiTypeB lam F ∧
      ‖mapToeplitzDet F T_x₀ x₀ 3 1‖ =
        (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 ∧
      ‖mapToeplitzDet F T_x₀ x₀ 3 2‖ =
        (1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) *
          (25 + 17 * lam + 10 * lam ^ 2) / 864 := by
  intro F
  obtain ⟨hf_oz, hf_sch, hsharp1⟩ := theoremB_toeplitz_one_sharp hlam1 hlam2
  obtain ⟨_, _, hsharp2⟩ := theoremC_toeplitz_two_sharp hlam1 hlam2
  have hF_oz := lemma_L1_radialLift_mem_ozakiTypeB hx₀ hT hf_sch hf_oz
  obtain ⟨_, hT1, hT2, _, _⟩ := radialLift_map_functionals hx₀ hT hf_oz.2.2.1
    hf_oz.2.2.2.1 hf_oz.2.2.2.2.1
  exact ⟨hF_oz, by rw [hT1, hsharp1], by rw [hT2, hsharp2]⟩

/-- Verification of the fourth-order directional coefficient
$A_4 = -\frac{i}{12}(1 + \lambda)(1 + 2\lambda)(3 + 2\lambda)$ in Example 4.1
(restoring the imaginary unit $i$ omitted in `Ozaki_convex_like.tex:956, 963`). -/
theorem example_4_1_true_A4 {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let F : X → X := radialLift (ozakiLinearExtremal lam Complex.I) T_x₀
    dirCoeff F T_x₀ x₀ 4 =
      -(Complex.I / 12) * ((1 + lam : ℝ) : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
        ((3 + 2 * lam : ℝ) : ℂ) := by
  intro F
  have hi : ‖Complex.I‖ ≤ 1 := by simp
  have hf_oz := ozakiLinearExtremal_isOzakiCloseToConvex hlam1 hlam2 hi
  obtain ⟨_, _, ha4⟩ := ozakiLinearExtremal_taylorCoeff lam hi
  have hc4 : dirCoeff F T_x₀ x₀ 4 = taylorCoeff (ozakiLinearExtremal lam Complex.I) 4 :=
    dirCoeff_radialLift hx₀ hT hf_oz.2.2.1 hf_oz.2.2.2.1 hf_oz.2.2.2.2.1 (by decide)
  rw [hc4, ha4]
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
    ring
  rw [hi3]
  ring

/-- **Theorem 4.2.** Let $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$) satisfy `HasHomogRadialTaylor F`. Then for every $x_0 \in X$ with
$\|x_0\| = 1$ and $T_{x_0} \in T(x_0)$,
$\lvert T_3(1)(F) \rvert \le \frac{(4 + 3\lambda + 2\lambda^2)(7 + 6\lambda + 8\lambda^2)}{18}$ and
$\lvert T_3(2)(F) \rvert \le \frac{(1 + 2\lambda)^3 (9 + 5\lambda + 2\lambda^2)
(25 + 17\lambda + 10\lambda^2)}{864}$. -/
theorem theorem_T2_toeplitz_homog {lam : ℝ} {F : X → X}
    (hF : IsOzakiTypeB lam F) (hcc : HasHomogRadialTaylor F)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ‖mapToeplitzDet F T_x₀ x₀ 3 1‖ ≤
        (4 + 3 * lam + 2 * lam ^ 2) * (7 + 6 * lam + 8 * lam ^ 2) / 18 ∧
      ‖mapToeplitzDet F T_x₀ x₀ 3 2‖ ≤
        (1 + 2 * lam) ^ 3 * (9 + 5 * lam + 2 * lam ^ 2) *
          (25 + 17 * lam + 10 * lam ^ 2) / 864 := by
  obtain ⟨p, hp, hA2, hA3, hA4⟩ := lemma_L4_dirCoeff_of_homogRadialTaylor hF hcc hx₀ hT
  obtain ⟨f, hf_oz, ha2, ha3, ha4⟩ := exists_ozakiCloseToConvex_of_caratheodory hF.1 hF.2.1 hp
  have ha1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  have heq1 : mapToeplitzDet F T_x₀ x₀ 3 1 = funcToeplitzDet f 3 1 := by
    rw [mapToeplitzDet_def, funcToeplitzDet_def,
      toeplitzDet_three_one_eq (dirCoeff_one _ _ _), toeplitzDet_three_one_eq ha1,
      hA2, hA3, ha2, ha3]
  have heq2 : mapToeplitzDet F T_x₀ x₀ 3 2 = funcToeplitzDet f 3 2 := by
    rw [mapToeplitzDet_def, funcToeplitzDet_def,
      toeplitzDet_three_two_eq, toeplitzDet_three_two_eq, hA2, hA3, hA4, ha2, ha3, ha4]
  rw [heq1, heq2]
  exact ⟨theoremB_toeplitz_one hf_oz, theoremC_toeplitz_two hf_oz⟩

/-! ### Section 5: Hermitian--Toeplitz determinant $T_{3,1}(F)$ -/

/-- **Theorem 5.1.** Let $g \in H(\mathbb{B}, \mathbb{C})$ satisfy $g(0) = 1$, and
define $F(x) = g(x) x$. If $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$), then for every $x_0 \in X$ with $\|x_0\| = 1$ and $T_{x_0} \in T(x_0)$,
$T_{3,1}(F)$ is real and satisfies
$-\frac{(2\lambda - 1)^2 (2\lambda + 5)^2}{64\lambda(2\lambda + 3)} \le \mathrm{Re}\, T_{3,1}(F)
\le \begin{cases} 1, & \lambda \in [1/2, (\sqrt{153} - 5)/8], \\
1 + \frac{(1 + 2\lambda)^2 (4\lambda^2 + 5\lambda - 8)}{18}, &
\lambda \in ((\sqrt{153} - 5)/8, 1]. \end{cases}$ -/
theorem theorem_HT1_hermitian_toeplitz_scalar {lam : ℝ} {g : X → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1)) (hg0 : g 0 = 1)
    (hF : IsOzakiTypeB lam (fun x ↦ g x • x))
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    (mapHermitianToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 1).im = 0 ∧
      -(2 * lam - 1) ^ 2 * (2 * lam + 5) ^ 2 / (64 * lam * (2 * lam + 3)) ≤
        (mapHermitianToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 1).re ∧
      (mapHermitianToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 1).re ≤
        if lam ≤ (Real.sqrt 153 - 5) / 8 then 1
        else 1 + (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by
  obtain ⟨hf_oz, hcoeff⟩ := lemma_L2_slice_of_mem_ozakiTypeB hg hg0 hF hx₀
  have ha1 : taylorCoeff (fun ξ ↦ g (ξ • x₀) * ξ) 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  have heq : mapHermitianToeplitzDet (fun x ↦ g x • x) T_x₀ x₀ 3 1 =
      funcHermitianToeplitzDet (fun ξ ↦ g (ξ • x₀) * ξ) 3 1 := by
    rw [mapHermitianToeplitzDet_def, funcHermitianToeplitzDet_def,
      hermitianToeplitzDet_three_one_eq (dirCoeff_one _ _ _),
      hermitianToeplitzDet_three_one_eq ha1, hcoeff hT (by decide), hcoeff hT (by decide)]
  rw [heq]
  exact ⟨theoremD_hermitian_toeplitz_im hf_oz, theoremD_hermitian_toeplitz hf_oz⟩

/-- **Example 5.1, Case I (Upper sharpness of Theorems 5.1 and 5.2 for
$1/2 \le \lambda \le (\sqrt{153} - 5)/8$).** -/
theorem example_5_1_upper_sharpness_case1 {lam : ℝ}
    (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ (Real.sqrt 153 - 5) / 8)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let F : X → X := radialLift (ozakiLinearExtremal lam 0) T_x₀
    IsOzakiTypeB lam F ∧ (mapHermitianToeplitzDet F T_x₀ x₀ 3 1).re = 1 := by
  intro F
  obtain ⟨hf_oz, hf_sch, hsharp⟩ := theoremD_hermitian_toeplitz_upper_sharp_case1 hlam1 hlam2
  have hF_oz := lemma_L1_radialLift_mem_ozakiTypeB hx₀ hT hf_sch hf_oz
  obtain ⟨_, _, _, hHT, _⟩ := radialLift_map_functionals hx₀ hT hf_oz.2.2.1
    hf_oz.2.2.2.1 hf_oz.2.2.2.2.1
  exact ⟨hF_oz, by rw [hHT, hsharp]⟩

/-- **Example 5.1, Case II (Upper sharpness of Theorems 5.1 and 5.2 for
$(\sqrt{153} - 5)/8 < \lambda \le 1$).** -/
theorem example_5_1_upper_sharpness_case2 {lam : ℝ}
    (hlam1 : (Real.sqrt 153 - 5) / 8 < lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let F : X → X := radialLift (ozakiLinearExtremal lam 1) T_x₀
    IsOzakiTypeB lam F ∧
      (mapHermitianToeplitzDet F T_x₀ x₀ 3 1).re =
        1 + (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by
  intro F
  obtain ⟨hf_oz, hf_sch, hsharp⟩ := theoremD_hermitian_toeplitz_upper_sharp_case2 hlam1 hlam2
  have hF_oz := lemma_L1_radialLift_mem_ozakiTypeB hx₀ hT hf_sch hf_oz
  obtain ⟨_, _, _, hHT, _⟩ := radialLift_map_functionals hx₀ hT hf_oz.2.2.1
    hf_oz.2.2.2.1 hf_oz.2.2.2.2.1
  exact ⟨hF_oz, by rw [hHT, hsharp]⟩

/-- **Example 5.2 (Lower sharpness of Theorems 5.1 and 5.2 for $1/2 \le \lambda \le 1$).** -/
theorem example_5_2_lower_sharpness {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let a : ℝ := 2 * Real.sqrt ((2 * lam + 15) / (8 * lam * (2 * lam + 3)))
    let F : X → X := radialLift (ozakiQuadExtremal lam a) T_x₀
    IsOzakiTypeB lam F ∧
      (mapHermitianToeplitzDet F T_x₀ x₀ 3 1).re =
        -(2 * lam - 1) ^ 2 * (2 * lam + 5) ^ 2 / (64 * lam * (2 * lam + 3)) := by
  intro a F
  obtain ⟨_, hf_oz, hf_sch, hsharp⟩ := theoremD_hermitian_toeplitz_lower_sharp hlam1 hlam2
  have hF_oz := lemma_L1_radialLift_mem_ozakiTypeB hx₀ hT hf_sch hf_oz
  obtain ⟨_, _, _, hHT, _⟩ := radialLift_map_functionals hx₀ hT hf_oz.2.2.1
    hf_oz.2.2.2.1 hf_oz.2.2.2.2.1
  exact ⟨hF_oz, by rw [hHT, hsharp]⟩

/-- **Theorem 5.2.** Let $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$) satisfy `HasHomogRadialTaylor F`. Then for every $x_0 \in X$ with
$\|x_0\| = 1$ and $T_{x_0} \in T(x_0)$, $T_{3,1}(F)$ is real and satisfies the same sharp lower
and upper bounds as in Theorem 5.1. -/
theorem theorem_HT2_hermitian_toeplitz_homog {lam : ℝ} {F : X → X}
    (hF : IsOzakiTypeB lam F) (hcc : HasHomogRadialTaylor F)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    (mapHermitianToeplitzDet F T_x₀ x₀ 3 1).im = 0 ∧
      -(2 * lam - 1) ^ 2 * (2 * lam + 5) ^ 2 / (64 * lam * (2 * lam + 3)) ≤
        (mapHermitianToeplitzDet F T_x₀ x₀ 3 1).re ∧
      (mapHermitianToeplitzDet F T_x₀ x₀ 3 1).re ≤
        if lam ≤ (Real.sqrt 153 - 5) / 8 then 1
        else 1 + (1 + 2 * lam) ^ 2 * (4 * lam ^ 2 + 5 * lam - 8) / 18 := by
  obtain ⟨p, hp, hA2, hA3, _⟩ := lemma_L4_dirCoeff_of_homogRadialTaylor hF hcc hx₀ hT
  obtain ⟨f, hf_oz, ha2, ha3, _⟩ := exists_ozakiCloseToConvex_of_caratheodory hF.1 hF.2.1 hp
  have ha1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact hf_oz.2.2.2.2.1
  have heq : mapHermitianToeplitzDet F T_x₀ x₀ 3 1 = funcHermitianToeplitzDet f 3 1 := by
    rw [mapHermitianToeplitzDet_def, funcHermitianToeplitzDet_def,
      hermitianToeplitzDet_three_one_eq (dirCoeff_one _ _ _),
      hermitianToeplitzDet_three_one_eq ha1, hA2, hA3, ha2, ha3]
  rw [heq]
  exact ⟨theoremD_hermitian_toeplitz_im hf_oz, theoremD_hermitian_toeplitz hf_oz⟩

/-! ### Section 6: Generalized Zalcman functional $J_{2,3}(F)$ -/

/-- **Theorem 6.1.** Let $g \in H(\mathbb{B}, \mathbb{C})$ satisfy $g(0) = 1$, and
define $F(x) = g(x) x$. If $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$), then for every $x_0 \in X$ with $\|x_0\| = 1$ and $T_{x_0} \in T(x_0)$,
$\lvert J_{2,3}(F) \rvert \le
\frac{(1 + 2\lambda)(7 + 2\lambda)^{3/2}}{36\sqrt{3(9 - 4\lambda^2)}}$. -/
theorem theorem_J1_zalcman_scalar {lam : ℝ} {g : X → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : X) 1)) (hg0 : g 0 = 1)
    (hF : IsOzakiTypeB lam (fun x ↦ g x • x))
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ‖mapZalcman (fun x ↦ g x • x) T_x₀ x₀ 2 3‖ ≤
      (1 + 2 * lam) * (7 + 2 * lam) * Real.sqrt (7 + 2 * lam) /
        (36 * Real.sqrt (3 * (9 - 4 * lam ^ 2))) := by
  obtain ⟨hf_oz, hcoeff⟩ := lemma_L2_slice_of_mem_ozakiTypeB hg hg0 hF hx₀
  have heq : mapZalcman (fun x ↦ g x • x) T_x₀ x₀ 2 3 =
      funcZalcman (fun ξ ↦ g (ξ • x₀) * ξ) 2 3 := by
    rw [mapZalcman_def, funcZalcman_def,
      zalcmanFunctional_two_three_eq, zalcmanFunctional_two_three_eq,
      hcoeff hT (by decide), hcoeff hT (by decide), hcoeff hT (by decide)]
  rw [heq]
  exact theoremE_zalcman hf_oz

/-- **Example 6.2 (Sharpness of Theorems 6.1 and 6.2).** For any $1/2 \le \lambda \le 1$,
$x_0 \in \partial\mathbb{B}$, and $T_{x_0} \in T(x_0)$, the radial lift $F$ of
$f(z) = \int_0^z (1 - u_0 t + t^2)^{-(1/2+\lambda)}\,dt$ with
$u_0 = 2\sqrt{\frac{2\lambda + 7}{3(9 - 4\lambda^2)}}$ belongs to
$\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ and attains equality in Theorems 6.1 and 6.2. -/
theorem example_6_2_sharpness {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let u₀ : ℝ := 2 * Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)))
    let F : X → X := radialLift (ozakiQuadExtremal lam u₀) T_x₀
    IsOzakiTypeB lam F ∧
      ‖mapZalcman F T_x₀ x₀ 2 3‖ =
        (1 + 2 * lam) * (7 + 2 * lam) * Real.sqrt (7 + 2 * lam) /
          (36 * Real.sqrt (3 * (9 - 4 * lam ^ 2))) := by
  intro u₀ F
  obtain ⟨_, hf_oz, hf_sch, hsharp⟩ := theoremE_zalcman_sharp hlam1 hlam2
  have hF_oz := lemma_L1_radialLift_mem_ozakiTypeB hx₀ hT hf_sch hf_oz
  obtain ⟨_, _, _, _, hJ⟩ := radialLift_map_functionals hx₀ hT hf_oz.2.2.1
    hf_oz.2.2.2.1 hf_oz.2.2.2.2.1
  exact ⟨hF_oz, by rw [hJ, hsharp]⟩

/-- Verification of the exact directional coefficients $A_2, A_3, A_4$ in Example 6.2
(with $u_0 = 2\sqrt{(2\lambda + 7)/(3(9 - 4\lambda^2))}$ and corrected polynomials in $A_3, A_4$
for `Ozaki_convex_like.tex:1233, 1247--1249`). -/
theorem example_6_2_true_coefficients {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    let u₀ : ℝ := 2 * Real.sqrt ((2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)))
    let F : X → X := radialLift (ozakiQuadExtremal lam u₀) T_x₀
    dirCoeff F T_x₀ x₀ 2 = (((1 + 2 * lam) / 4 * u₀ : ℝ) : ℂ) ∧
      dirCoeff F T_x₀ x₀ 3 =
        (((1 + 2 * lam) * (16 * lam ^ 2 + 20 * lam - 6) /
          (18 * (9 - 4 * lam ^ 2)) : ℝ) : ℂ) ∧
      dirCoeff F T_x₀ x₀ 4 =
        (((1 + 2 * lam) * (20 * lam ^ 2 + 12 * lam - 23) /
          (72 * (3 - 2 * lam)) * u₀ : ℝ) : ℂ) := by
  intro u₀ F
  have hu₀_le : |u₀| ≤ 2 := (theoremE_zalcman_sharp hlam1 hlam2).1
  have hf_oz := ozakiQuadExtremal_isOzakiCloseToConvex hlam1 hlam2 hu₀_le
  have h9m4_pos : 0 < 9 - 4 * lam ^ 2 := by nlinarith
  have hu₀_sq : u₀ ^ 2 = 4 * (2 * lam + 7) / (3 * (9 - 4 * lam ^ 2)) := by
    dsimp [u₀]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h9m4 : (9 - 4 * lam ^ 2 : ℝ) ≠ 0 := h9m4_pos.ne'
  have h9m4' : (9 - lam ^ 2 * 4 : ℝ) ≠ 0 := by nlinarith
  have h3m2 : (3 - 2 * lam : ℝ) ≠ 0 := by linarith
  have h3m2' : (3 - lam * 2 : ℝ) ≠ 0 := by linarith
  obtain ⟨ha2, ha3, ha4⟩ := ozakiQuadExtremal_taylorCoeff lam hu₀_le
  have hc2 : dirCoeff F T_x₀ x₀ 2 = taylorCoeff (ozakiQuadExtremal lam u₀) 2 :=
    dirCoeff_radialLift hx₀ hT hf_oz.2.2.1 hf_oz.2.2.2.1 hf_oz.2.2.2.2.1 (by decide)
  have hc3 : dirCoeff F T_x₀ x₀ 3 = taylorCoeff (ozakiQuadExtremal lam u₀) 3 :=
    dirCoeff_radialLift hx₀ hT hf_oz.2.2.1 hf_oz.2.2.2.1 hf_oz.2.2.2.2.1 (by decide)
  have hc4 : dirCoeff F T_x₀ x₀ 4 = taylorCoeff (ozakiQuadExtremal lam u₀) 4 :=
    dirCoeff_radialLift hx₀ hT hf_oz.2.2.1 hf_oz.2.2.2.1 hf_oz.2.2.2.2.1 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc2, ha2]; push_cast; ring
  · rw [hc3, ha3]
    norm_cast
    rw [hu₀_sq]
    field_simp [h9m4, h9m4']
    ring
  · rw [hc4, ha4]
    norm_cast
    rw [hu₀_sq]
    field_simp [h9m4, h9m4', h3m2, h3m2']
    ring

/-- **Theorem 6.2.** Let $F \in \widehat{\mathcal{F}}_\lambda(\mathbb{B})$
($1/2 \le \lambda \le 1$) satisfy `HasHomogRadialTaylor F`. Then for every $x_0 \in X$ with
$\|x_0\| = 1$ and $T_{x_0} \in T(x_0)$,
$\lvert J_{2,3}(F) \rvert \le
\frac{(1 + 2\lambda)(7 + 2\lambda)^{3/2}}{36\sqrt{3(9 - 4\lambda^2)}}$. -/
theorem theorem_J2_zalcman_homog {lam : ℝ} {F : X → X}
    (hF : IsOzakiTypeB lam F) (hcc : HasHomogRadialTaylor F)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) {T_x₀ : StrongDual ℂ X} (hT : T_x₀ ∈ supportFunctionals x₀) :
    ‖mapZalcman F T_x₀ x₀ 2 3‖ ≤
      (1 + 2 * lam) * (7 + 2 * lam) * Real.sqrt (7 + 2 * lam) /
        (36 * Real.sqrt (3 * (9 - 4 * lam ^ 2))) := by
  obtain ⟨p, hp, hA2, hA3, hA4⟩ := lemma_L4_dirCoeff_of_homogRadialTaylor hF hcc hx₀ hT
  obtain ⟨f, hf_oz, ha2, ha3, ha4⟩ := exists_ozakiCloseToConvex_of_caratheodory hF.1 hF.2.1 hp
  have heq : mapZalcman F T_x₀ x₀ 2 3 = funcZalcman f 2 3 := by
    rw [mapZalcman_def, funcZalcman_def,
      zalcmanFunctional_two_three_eq, zalcmanFunctional_two_three_eq,
      hA2, hA3, hA4, ha2, ha3, ha4]
  rw [heq]
  exact theoremE_zalcman hf_oz

end MainBounds

/-! ### Non-radial intended-domain witness on $\mathbb{C}^2$ -/

section NonRadialWitness

/-- Explicit non-radial polynomial biholomorphic mapping
$F(z_0, z_1) = (z_0 + \frac{1}{32} z_0^5, z_1)$ on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def finTwoQuinticMap (z : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z 0 + (1 / 32 : ℂ) * z 0 ^ 5, z 1]

/-- Coordinate evaluation of `finTwoQuinticMap` at index `0`. -/
@[simp]
theorem finTwoQuinticMap_zero (z : EuclideanSpace ℂ (Fin 2)) :
    finTwoQuinticMap z 0 = z 0 + (1 / 32 : ℂ) * z 0 ^ 5 :=
  rfl

/-- Coordinate evaluation of `finTwoQuinticMap` at index `1`. -/
@[simp]
theorem finTwoQuinticMap_one (z : EuclideanSpace ℂ (Fin 2)) :
    finTwoQuinticMap z 1 = z 1 :=
  rfl

/-- **Non-trivial intended-domain witness on $\mathbb{C}^2$:** `finTwoQuinticMap` belongs to
$\widehat{\mathcal{F}}_\lambda(\mathbb{B})$ for every $1/2 \le \lambda \le 1$, satisfies the
homogeneous radial Taylor condition `\eqref{cc1}` (`HasHomogRadialTaylor`), and is genuinely
non-radial (not of the scalar-multiple form $g(z) z$). -/
theorem exists_nonradial_ozakiTypeB_finTwo :
    ∃ F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      (∀ lam : ℝ, 1 / 2 ≤ lam → lam ≤ 1 → IsOzakiTypeB lam F) ∧
      HasHomogRadialTaylor F ∧
      ¬ ∃ g : EuclideanSpace ℂ (Fin 2) → ℂ, ∀ z : EuclideanSpace ℂ (Fin 2), F z = g z • z := by
  refine ⟨finTwoQuinticMap, ?_, ?_, ?_⟩
  · intro lam hlam1 hlam2
    let p₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (0 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toContinuousLinearMap
    let p₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (1 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toContinuousLinearMap
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have hF_eq : finTwoQuinticMap =
        fun z ↦ (p₀ z + (1 / 32 : ℂ) * (p₀ z) ^ 5) • e₀ + (p₁ z) • e₁ := by
      ext z i
      fin_cases i <;> simp [finTwoQuinticMap, p₀, p₁, e₀, e₁]
    have hF_diff : Differentiable ℂ finTwoQuinticMap := by
      rw [hF_eq]
      exact ((p₀.differentiable.add ((p₀.differentiable.pow 5).const_mul _)).smul_const e₀).add
        (p₁.differentiable.smul_const e₁)
    have hDF : ∀ z : EuclideanSpace ℂ (Fin 2),
        HasFDerivAt finTwoQuinticMap
          (((1 + (5 / 32 : ℂ) * z 0 ^ 4) • p₀).smulRight e₀ + p₁.smulRight e₁) z := by
      intro z
      rw [hF_eq]
      have hd0 : HasFDerivAt (fun w ↦ p₀ w + (1 / 32 : ℂ) * (p₀ w) ^ 5)
          ((1 + (5 / 32 : ℂ) * z 0 ^ 4) • p₀) z := by
        have hpow : HasFDerivAt (fun w ↦ (p₀ w) ^ 5) (((5 : ℂ) * (p₀ z) ^ 4) • p₀) z := by
          simpa using (p₀.hasFDerivAt (x := z)).pow 5
        convert (p₀.hasFDerivAt (x := z)).add (hpow.const_mul (1 / 32 : ℂ)) using 1
        ext v
        simp [p₀, add_smul, mul_smul]
        ring
      exact (hd0.smul_const e₀).add ((p₁.hasFDerivAt (x := z)).smul_const e₁)
    have hF0 : finTwoQuinticMap 0 = 0 := by
      ext i; fin_cases i <;> simp [finTwoQuinticMap]
    have hDF0 : fderiv ℂ finTwoQuinticMap 0 = ContinuousLinearMap.id ℂ _ := by
      rw [(hDF 0).fderiv]
      ext v i
      fin_cases i <;> simp [p₀, p₁, e₀, e₁]
    have hloc : IsLocallyBiholomorphicOnBall finTwoQuinticMap := by
      refine ⟨hF_diff.differentiableOn, fun z hz ↦ ?_⟩
      have hz0_lt : ‖z 0‖ < 1 :=
        lt_of_le_of_lt (PiLp.norm_apply_le z 0) (mem_ball_zero_iff.mp hz)
      have hc_ne : 1 + (5 / 32 : ℂ) * z 0 ^ 4 ≠ 0 := by
        intro h0
        have hnorm : ‖(1 : ℂ)‖ = ‖-((5 / 32 : ℂ) * z 0 ^ 4)‖ := by
          rw [eq_neg_of_add_eq_zero_left h0]
        have h5 : ‖(5 / 32 : ℂ)‖ = 5 / 32 := by norm_num
        rw [norm_one, norm_neg, norm_mul, norm_pow, h5] at hnorm
        have hz4 : ‖z 0‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz0_lt.le
        linarith
      let fwd : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        ((1 + (5 / 32 : ℂ) * z 0 ^ 4) • p₀).smulRight e₀ + p₁.smulRight e₁
      let inv : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        (((1 + (5 / 32 : ℂ) * z 0 ^ 4)⁻¹) • p₀).smulRight e₀ + p₁.smulRight e₁
      refine ⟨{ fwd with
        invFun := inv
        left_inv := fun v ↦ by
          ext i; fin_cases i <;> simp [fwd, inv, p₀, p₁, e₀, e₁, inv_mul_cancel_left₀ hc_ne]
        right_inv := fun v ↦ by
          ext i; fin_cases i <;> simp [fwd, inv, p₀, p₁, e₀, e₁, mul_inv_cancel_left₀ hc_ne]
        continuous_toFun := fwd.continuous
        continuous_invFun := inv.continuous }, hDF z⟩
    have hD2 : ∀ z : EuclideanSpace ℂ (Fin 2),
        iteratedFDeriv ℂ 2 finTwoQuinticMap z ![z, z] =
          ((5 / 8 : ℂ) * z 0 ^ 5) • e₀ := by
      intro z
      have hderiv_fun : fderiv ℂ finTwoQuinticMap =
          fun w ↦ ((1 + (5 / 32 : ℂ) * (p₀ w) ^ 4) • p₀).smulRight e₀ + p₁.smulRight e₁ :=
        funext fun w ↦ (hDF w).fderiv
      have hd_df : HasFDerivAt (fderiv ℂ finTwoQuinticMap)
          ((((20 / 32 : ℂ) * (p₀ z) ^ 3) • p₀).smulRight (p₀.smulRight e₀)) z := by
        rw [hderiv_fun]
        have hpow4 : HasFDerivAt (fun w ↦ (p₀ w) ^ 4) (((4 : ℂ) * (p₀ z) ^ 3) • p₀) z := by
          simpa using (p₀.hasFDerivAt (x := z)).pow 4
        have hsc : HasFDerivAt (fun w ↦ 1 + (5 / 32 : ℂ) * (p₀ w) ^ 4)
            (((20 / 32 : ℂ) * (p₀ z) ^ 3) • p₀) z := by
          convert (hasFDerivAt_const (1 : ℂ) z).add (hpow4.const_mul (5 / 32 : ℂ)) using 1
          ext v; simp; ring
        have hsmulR :
            (fun w ↦ ((1 + (5 / 32 : ℂ) * (p₀ w) ^ 4) • p₀).smulRight e₀ + p₁.smulRight e₁) =
            fun w ↦ (1 + (5 / 32 : ℂ) * (p₀ w) ^ 4) • p₀.smulRight e₀ + p₁.smulRight e₁ := by
          ext w v i; simp [mul_assoc]
        rw [hsmulR]
        simpa using (hsc.smul_const (p₀.smulRight e₀)).add_const (p₁.smulRight e₁)
      rw [iteratedFDeriv_two_apply, hd_df.fderiv]
      ext i
      fin_cases i <;> simp [p₀, e₀]; ring
    refine ⟨hlam1, hlam2, ⟨hF0, hDF0⟩, hloc, fun z hz hz0 T hT ↦ ?_⟩
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz0_le : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
    have hz0_lt : ‖z 0‖ < 1 := lt_of_le_of_lt hz0_le hz_norm
    set c : ℂ := 1 + (5 / 32 : ℂ) * z 0 ^ 4
    have hc_lower : 27 / 32 ≤ ‖c‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖(5 / 32 : ℂ) * z 0 ^ 4‖ ≤ ‖c‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-((5 / 32 : ℂ) * z 0 ^ 4))
        rw [sub_neg_eq_add, norm_neg] at htri
        exact htri
      have h5 : ‖(5 / 32 : ℂ)‖ = 5 / 32 := by norm_num
      rw [norm_one, norm_mul, norm_pow, h5] at h1
      have hz4 : ‖z 0‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz0_lt.le
      linarith
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hinv_d2 : fderivInv finTwoQuinticMap z (iteratedFDeriv ℂ 2 finTwoQuinticMap z ![z, z]) =
        ((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀ := by
      have hmul : fderiv ℂ finTwoQuinticMap z (((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀) =
          iteratedFDeriv ℂ 2 finTwoQuinticMap z ![z, z] := by
        rw [(hDF z).fderiv, hD2 z]
        ext i
        fin_cases i
        · simp only [c, p₀, p₁, e₀, e₁, add_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
            LinearMap.coe_toContinuousLinearMap', WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul]
          have he0_0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 = 1 := by simp
          have he0_1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1 = 0 := by simp
          have he1_0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0 = 0 := by simp
          change ((1 + 5 / 32 * z 0 ^ 4) * ((5 / 8 * z 0 ^ 5 / (1 + 5 / 32 * z 0 ^ 4)) *
            (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0)) *
            (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 +
            ((5 / 8 * z 0 ^ 5 / (1 + 5 / 32 * z 0 ^ 4)) *
            (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1) *
            (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0 =
            (5 / 8 * z 0 ^ 5) * (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0
          rw [he0_0, he0_1, he1_0]
          have hden : (1 + (5 / 32 : ℂ) * z 0 ^ 4) ≠ 0 := hc_ne
          rw [mul_one, mul_one, mul_zero, mul_one, add_zero, mul_div_cancel₀ _ hden]
        · simp [p₀, p₁, e₀, e₁]
      calc fderivInv finTwoQuinticMap z (iteratedFDeriv ℂ 2 finTwoQuinticMap z ![z, z])
          = fderivInv finTwoQuinticMap z
              (fderiv ℂ finTwoQuinticMap z (((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀)) := by rw [hmul]
        _ = ((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀ := fderivInv_apply_fderiv hloc hz _
    rw [ozakiAuxMap_eq_add_self hloc hz, map_add, hT.1, add_div,
      div_self (Complex.ofReal_ne_zero.mpr hz_pos.ne'), Complex.add_re, Complex.one_re]
    have hrem_norm : ‖T (fderivInv finTwoQuinticMap z
        (iteratedFDeriv ℂ 2 finTwoQuinticMap z ![z, z])) / (‖z‖ : ℂ)‖ ≤ 20 / 27 := by
      rw [hinv_d2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      have hT_le : ‖T (((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀)‖ ≤
          ‖((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀‖ := by
        have h := T.le_opNorm (((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀)
        rwa [hT.2, one_mul] at h
      have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
      have hvec_norm : ‖((5 / 8 : ℂ) * z 0 ^ 5 / c) • e₀‖ =
          (5 / 8) * ‖z 0‖ ^ 5 / ‖c‖ := by
        have h5 : ‖(5 / 8 : ℂ)‖ = 5 / 8 := by norm_num
        rw [norm_smul, he0_norm, mul_one, norm_div, norm_mul, norm_pow, h5]
      have hnum_le : (5 / 8) * ‖z 0‖ ^ 5 / ‖c‖ ≤ (20 / 27) * ‖z‖ := by
        have hz5 : ‖z 0‖ ^ 5 ≤ ‖z‖ := by
          have hz4 : ‖z 0‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz0_lt.le
          calc ‖z 0‖ ^ 5 = ‖z 0‖ ^ 4 * ‖z 0‖ := by ring
            _ ≤ 1 * ‖z‖ := mul_le_mul hz4 hz0_le (norm_nonneg _) zero_le_one
            _ = ‖z‖ := one_mul _
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg z]
      exact (div_le_div_of_nonneg_right (hT_le.trans_eq hvec_norm) hz_pos.le).trans
        ((div_le_iff₀ hz_pos).mpr hnum_le)
    have hre_ge : -(20 / 27 : ℝ) ≤
        (T (fderivInv finTwoQuinticMap z
          (iteratedFDeriv ℂ 2 finTwoQuinticMap z ![z, z])) / (‖z‖ : ℂ)).re := by
      have h1 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hrem_norm)
      linarith
    linarith
  · intro k hk
    refine ⟨fun _ ↦ 0, fun _ _ ↦ by simp, fun x ↦ ?_⟩
    simp only [zero_smul]
    have hzero_deriv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
        iteratedFDeriv ℂ m finTwoQuinticMap 0 (fun _ ↦ x) = 0 := by
      intro m hm2 hm4
      let L₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (0 : Fin 2)).comp
          (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).toContinuousLinearMap
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      let R : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
        fun w ↦ ((1 / 32 : ℂ) • (L₀ w) ^ 5) • e₀
      have hdecomp : finTwoQuinticMap =
          (ContinuousLinearMap.id ℂ _ :
            EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) + R := by
        ext w i; fin_cases i <;> simp [finTwoQuinticMap, R, L₀, e₀]
      have hR_cd : ContDiff ℂ ⊤ R :=
        ((L₀.contDiff.pow 5).const_smul (1 / 32 : ℂ)).smul_const e₀
      rw [hdecomp, iteratedFDeriv_add (ContinuousLinearMap.id ℂ _).contDiff (hR_cd.of_le le_top),
        Pi.add_apply, add_apply]
      have hid_zero : iteratedFDeriv ℂ m
          (ContinuousLinearMap.id ℂ _ :
            EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm2
        have h_id_eq :
            (⇑(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :
              EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) = id := rfl
        rw [h_id_eq, show 2 + d = (d + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right]
        simp only [fderiv_id, iteratedFDeriv_succ_const, Function.comp_apply, Pi.zero_apply,
          map_zero]
      rw [hid_zero, zero_apply, zero_add]
      have hslice : iteratedFDeriv ℂ m R 0 (fun _ ↦ x) =
          iteratedDeriv m (fun t : ℂ ↦ ((1 / 32 : ℂ) • (t * L₀ x) ^ 5) • e₀) 0 := by
        let γ : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) := ContinuousLinearMap.toSpanSingleton ℂ x
        have hcomp := γ.iteratedFDeriv_comp_right hR_cd (0 : ℂ) (i := m) (le_top)
        have h1 : iteratedDeriv m (fun t : ℂ ↦ ((1 / 32 : ℂ) • (t * L₀ x) ^ 5) • e₀) 0 =
            iteratedFDeriv ℂ m (R ∘ γ) 0 (fun _ ↦ (1 : ℂ)) := by
          rw [iteratedFDeriv_eq_equiv_comp]
          simp [ContinuousMultilinearMap.piFieldEquiv, R, γ, Function.comp_def]
        rw [h1, hcomp]
        simp [γ]
      rw [hslice]
      let c₀ : EuclideanSpace ℂ (Fin 2) := ((1 / 32 : ℂ) • (L₀ x) ^ 5) • e₀
      have hpoly : (fun t : ℂ ↦ ((1 / 32 : ℂ) • (t * L₀ x) ^ 5) • e₀) =
          fun t : ℂ ↦ t ^ 5 • c₀ := by
        ext t i
        simp [c₀, mul_pow, mul_comm (t ^ 5), mul_assoc]
      rw [hpoly]
      have hd1 : deriv (fun t : ℂ ↦ t ^ 5 • c₀) = fun t : ℂ ↦ ((5 : ℂ) * t ^ 4) • c₀ :=
        funext fun t ↦ by simpa using ((hasDerivAt_pow 5 t).smul_const c₀).deriv
      have hd2 : deriv (fun t : ℂ ↦ ((5 : ℂ) * t ^ 4) • c₀) =
          fun t : ℂ ↦ ((20 : ℂ) * t ^ 3) • c₀ :=
        funext fun t ↦ by
          have h := (((hasDerivAt_pow 4 t).const_mul (5 : ℂ)).smul_const c₀).deriv
          rw [h]
          ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hd3 : deriv (fun t : ℂ ↦ ((20 : ℂ) * t ^ 3) • c₀) =
          fun t : ℂ ↦ ((60 : ℂ) * t ^ 2) • c₀ :=
        funext fun t ↦ by
          have h := (((hasDerivAt_pow 3 t).const_mul (20 : ℂ)).smul_const c₀).deriv
          rw [h]
          ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hd4 : deriv (fun t : ℂ ↦ ((60 : ℂ) * t ^ 2) • c₀) =
          fun t : ℂ ↦ ((120 : ℂ) * t) • c₀ :=
        funext fun t ↦ by
          have h := (((hasDerivAt_pow 2 t).const_mul (60 : ℂ)).smul_const c₀).deriv
          rw [h]
          ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hm5 : m < 5 := by omega
      interval_cases m <;> simp [iteratedDeriv_succ, hd1, hd2, hd3, hd4]
    have hdeg : 2 ≤ k + 1 ∧ k + 1 ≤ 4 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hk
      rcases hk with rfl | rfl | rfl <;> omega
    rw [hzero_deriv (k + 1) hdeg.1 hdeg.2, smul_zero]
  · rintro ⟨g, hg⟩
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hw0 := congrFun (congrArg WithLp.ofLp (hg w)) 0
    have hw1 := congrFun (congrArg WithLp.ofLp (hg w)) 1
    simp only [finTwoQuinticMap_zero, finTwoQuinticMap_one, PiLp.smul_apply,
      smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at hw0 hw1
    have hg_one : g w = 1 := by
      have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
      exact mul_right_cancel₀ hhalf (by linear_combination -hw1)
    rw [hg_one, one_mul] at hw0
    norm_num at hw0

end NonRadialWitness

end Papers.arxiv_2607_12511
