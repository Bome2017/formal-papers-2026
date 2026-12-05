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

public import Papers.arxiv_2608_06667.CaratheodoryLemmas
public import Papers.arxiv_2608_06667.Defs

import Mathlib.Analysis.Complex.TaylorSeries
import Papers.arxiv_2608_06667.ChoiKimSugawa
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Sharp Higher-Order Schippers Bounds for Lune-Starlike and Lune-Convex Functions

This module formalizes under standard Lean axioms Sections 3.1 and 3.2 of H. M. Srivastava,
P. Das, and F. Parveen (`arXiv:2608.06667`), establishing sharp bounds and explicit extremal
realizations for the third- and fourth-order Schippers functionals $\sigma_3(f)(0)$ and
$\sigma_4(f)(0)$ over the lune-starlike class $\mathcal{S}_{\leftmoon}^*$ (`IsLuneStarlike`) and
the lune-convex class $\mathcal{C}_{\leftmoon}$ (`IsLuneConvex`) on `Metric.ball (0 : ℂ) 1`:

1. **Lune-starlike coefficient parameterizations and sharp Schippers bounds**: Schwarz and
   normalized Carathéodory representations of $a_2, a_3, a_4$ for $f \in \mathcal{S}_{\leftmoon}^*$,
   the coefficient estimate $\|a_2\| \le 1$, the sharp third-order bound $\|\sigma_3(f)(0)\| \le 3$
   with two-fold odd-symmetric extremal $f_1$ (`luneStarlikeExtremalThree`), the sharp fourth-order
   bound $\|\sigma_4(f)(0)\| \le 16 \sqrt{2 / 7}$ with asymmetric Blaschke-driven extremal $f_2$
   (`luneStarlikeExtremalFour` associated to `luneStarlikeSchwarzFour`), and an explicit
   lune-starlike witness (`luneStarlikeCaseAWitness`) demonstrating that the interior-maximum
   regime on $(0, 1 / 2)$ exceeds $24 x - 28 x^3$ at $x = 1 / 4$ while remaining strictly below
   $16 \sqrt{2 / 7}$.
2. **Lune-convex coefficient parameterizations, Carathéodory cubic bounds, and sharp Schippers
   bounds**: Schwarz and Carathéodory representations of $a_2, a_3, a_4$ for
   $f \in \mathcal{C}_{\leftmoon}$ via Alexander duality, the bound $\|a_2\| \le 1 / 2$, the
   reusable Carathéodory cubic inequalities
   $\|c_3 - \frac{5}{4} c_1 c_2 + \frac{5}{16} c_1^3\| \le 2$ and
   $\|c_3 - \frac{3}{4} c_1 c_2 + \frac{1}{16} c_1^3\| \le 2$, the sharp third-order bound
   $\|\sigma_3(f)(0)\| \le 1$ with odd-symmetric convex extremal $f_3$ (`luneConvexExtremalThree`),
   and the sharp fourth-order bound $\|\sigma_4(f)(0)\| \le 2$ with three-fold rotationally
   covariant convex extremal $f_4$ (`luneConvexExtremalFour`).

## Main declarations

- `Papers.arxiv_2608_06667.exists_caratheodory_coeff_of_isLuneStarlike`,
  `Papers.arxiv_2608_06667.exists_caratheodory_coeff_of_luneStarlikeRealize`,
  `Papers.arxiv_2608_06667.IsLuneStarlike.norm_taylorCoeffZero_two_le`
- `Papers.arxiv_2608_06667.IsLuneStarlike.norm_schippersDeriv_three_zero_le`,
  `Papers.arxiv_2608_06667.luneStarlikeExtremalThree`,
  `Papers.arxiv_2608_06667.IsLuneStarlike.norm_schippersDeriv_four_zero_le`,
  `Papers.arxiv_2608_06667.luneStarlikeCaseAWitness`,
  `Papers.arxiv_2608_06667.luneStarlikeSchwarzFour`,
  `Papers.arxiv_2608_06667.luneStarlikeExtremalFour`,
  `Papers.arxiv_2608_06667.luneStarlike_schippersDeriv_sharp_bounds`
- `Papers.arxiv_2608_06667.exists_schwarz_coeff_of_isLuneConvex`,
  `Papers.arxiv_2608_06667.exists_caratheodory_coeff_of_isLuneConvex`,
  `Papers.arxiv_2608_06667.IsLuneConvex.norm_taylorCoeffZero_two_le`
- `Papers.arxiv_2608_06667.norm_caratheodory_cubic_five_fourths_five_sixteenths_le`,
  `Papers.arxiv_2608_06667.norm_caratheodory_cubic_three_fourths_one_sixteenth_le`
- `Papers.arxiv_2608_06667.IsLuneConvex.norm_schippersDeriv_three_zero_le`,
  `Papers.arxiv_2608_06667.luneConvexExtremalThree`,
  `Papers.arxiv_2608_06667.IsLuneConvex.norm_schippersDeriv_four_zero_le`,
  `Papers.arxiv_2608_06667.luneConvexExtremalFour`,
  `Papers.arxiv_2608_06667.luneConvex_schippersDeriv_sharp_bounds`

## Source correspondence

In `FD_PD.tex` (`arXiv:2608.06667`, Sections 3.1–3.2,
lines 284–768):

- Section 3.1, Carathéodory coefficient relations (`\label{pfaeq1}`, lines 302–309):
  `exists_schwarz_coeff_of_isLuneStarlike`, `exists_caratheodory_coeff_of_isLuneStarlike`,
  `exists_caratheodory_coeff_of_luneStarlikeRealize`,
  `IsLuneStarlike.norm_taylorCoeffZero_two_le`.
- Section 3.1, Theorem 3.1 (`\label{thm1}`, lines 288–543):
  `IsLuneStarlike.norm_schippersDeriv_three_zero_le`, `luneStarlikeExtremalThree`,
  `luneStarlikeExtremalThree_def`, `isLuneStarlike_luneStarlikeExtremalThree`,
  `taylorCoeffZero_luneStarlikeExtremalThree_two`,
  `taylorCoeffZero_luneStarlikeExtremalThree_three`,
  `schippersDeriv_three_luneStarlikeExtremalThree_zero`,
  `norm_schippersDeriv_three_luneStarlikeExtremalThree_zero`, `luneStarlikeExtremalThree_neg`,
  `IsLuneStarlike.norm_schippersDeriv_four_zero_le`, `luneStarlikeSchwarzFour`,
  `luneStarlikeSchwarzFour_def`, `luneStarlikeSchwarzFour_apply`,
  `isSchwarzMap_luneStarlikeSchwarzFour`, `taylorCoeffZero_luneStarlikeSchwarzFour_one`,
  `taylorCoeffZero_luneStarlikeSchwarzFour_two`, `taylorCoeffZero_luneStarlikeSchwarzFour_three`,
  `luneStarlikeExtremalFour`, `luneStarlikeExtremalFour_def`,
  `isLuneStarlike_luneStarlikeExtremalFour`, `taylorCoeffZero_luneStarlikeExtremalFour_two`,
  `taylorCoeffZero_luneStarlikeExtremalFour_three`,
  `taylorCoeffZero_luneStarlikeExtremalFour_four`,
  `schippersDeriv_four_luneStarlikeExtremalFour_zero`,
  `norm_schippersDeriv_four_luneStarlikeExtremalFour_zero`, `not_odd_luneStarlikeExtremalFour`,
  `luneStarlike_schippersDeriv_sharp_bounds`.
- Section 3.2, Schwarz and Carathéodory coefficient relations (`\label{conv_a2_final}`, lines
  559–589):
  `exists_schwarz_coeff_of_isLuneConvex`, `exists_caratheodory_coeff_of_isLuneConvex`,
  `IsLuneConvex.norm_taylorCoeffZero_two_le`.
- Section 3.2, Theorem 3.2 (`\label{thm2}`,
  lines 549–768): `norm_caratheodory_cubic_five_fourths_five_sixteenths_le`,
  `norm_caratheodory_cubic_three_fourths_one_sixteenth_le`,
  `IsLuneConvex.norm_schippersDeriv_three_zero_le`, `luneConvexExtremalThree`,
  `luneConvexExtremalThree_def`, `isLuneConvex_luneConvexExtremalThree`,
  `convex_image_luneConvexExtremalThree`, `taylorCoeffZero_luneConvexExtremalThree_two`,
  `taylorCoeffZero_luneConvexExtremalThree_three`,
  `schippersDeriv_three_luneConvexExtremalThree_zero`,
  `norm_schippersDeriv_three_luneConvexExtremalThree_zero`, `luneConvexExtremalThree_neg`,
  `IsLuneConvex.norm_schippersDeriv_four_zero_le`, `luneConvexExtremalFour`,
  `luneConvexExtremalFour_def`, `isLuneConvex_luneConvexExtremalFour`,
  `convex_image_luneConvexExtremalFour`, `taylorCoeffZero_luneConvexExtremalFour_two`,
  `taylorCoeffZero_luneConvexExtremalFour_three`, `taylorCoeffZero_luneConvexExtremalFour_four`,
  `schippersDeriv_four_luneConvexExtremalFour_zero`,
  `norm_schippersDeriv_four_luneConvexExtremalFour_zero`,
  `luneConvexExtremalFour_mul_of_cube_eq_one`, `luneConvex_schippersDeriv_sharp_bounds`.

## Formalization Notes

In `FD_PD.tex` (`arXiv:2608.06667`), Case (a) of the proof of Theorem 3.1(ii) (lines 404–408)
applies the unit-circle boundary branch `24 x - 28 x^3` across all `x ∈ (0, √(2/5)]`. On the
subinterval `x ∈ (0, 1/2)`, however, the interior condition `|B| < 2 (1 - |C|)` and
`-4 A C (C⁻² - 1) = 2 x^2 ≤ 4 x^2 = B^2` holds, so the disk maximum is `8 + 4 x^3` rather than
`24 x - 28 x^3`. At `x = 1 / 4`, `luneStarlikeCaseAWitness` (corresponding to
`(τ₁, τ₂, τ₃) = (1 / 4, 1 / 3, -1)`) belongs to `IsLuneStarlike`, satisfies `a₂ = 1 / 4`, and
attains `‖σ₄(0)‖ = 129 / 16 > 89 / 16 = 24 (1 / 4) - 28 (1 / 4)^3`
(`norm_schippersDeriv_four_luneStarlikeCaseAWitness_zero` and
`luneStarlikeCaseAWitness_gt_caseA_poly`). Because `8 + 4 x^3 < 17 / 2 < 16 √(2/7)` on
`(0, 1/2)`, the theorem's final sharp bound `16 √(2/7)` is unaffected
(`IsLuneStarlike.norm_schippersDeriv_four_zero_le`). See `README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2608_06667

/-! ### Private Taylor-series, Schwarz, and rotational equivariance helpers -/

section PrivateHelpers

private lemma iteratedDeriv_eq_factorial_mul_taylorCoeffZero (g : ℂ → ℂ) (k : ℕ) :
    iteratedDeriv k g 0 = (k.factorial : ℂ) * Complex.taylorCoeffZero g k := by
  rw [Complex.taylorCoeffZero_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

private lemma taylorCoeffZero_mul {A B : ℂ → ℂ}
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1))
    (hB : DifferentiableOn ℂ B (Metric.ball 0 1)) (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ A z * B z) n =
      ∑ i ∈ Finset.range (n + 1),
        Complex.taylorCoeffZero A i * Complex.taylorCoeffZero B (n - i) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hA_cd : ContDiffAt ℂ n A 0 :=
    ((hA.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have hB_cd : ContDiffAt ℂ n B 0 :=
    ((hB.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have hmul := iteratedDeriv_fun_mul (x := (0 : ℂ)) hA_cd hB_cd
  have hsum : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i A 0 * iteratedDeriv (n - i) B 0) =
      (n.factorial : ℂ) * ∑ i ∈ Finset.range (n + 1),
        Complex.taylorCoeffZero A i * Complex.taylorCoeffZero B (n - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
    have hfac : ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    rw [iteratedDeriv_eq_factorial_mul_taylorCoeffZero A i,
      iteratedDeriv_eq_factorial_mul_taylorCoeffZero B (n - i)]
    linear_combination Complex.taylorCoeffZero A i * Complex.taylorCoeffZero B (n - i) * hfac
  rw [Complex.taylorCoeffZero_def, hmul, hsum,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma taylorCoeffZero_mul_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * deriv f z) k =
      (k : ℂ) * Complex.taylorCoeffZero f k := by
  cases k with
  | zero => simp [Complex.taylorCoeffZero_zero]
  | succ m =>
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hf_cd : ContDiffAt ℂ (m + 1) (deriv f) 0 :=
      (((hf.deriv isOpen_ball).analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
    have hmul := iteratedDeriv_fun_mul (n := m + 1) (f := fun z : ℂ ↦ z) (g := deriv f)
      (contDiffAt_id (x := (0 : ℂ))) hf_cd
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hmul
    have hzero : ∀ i ∈ Finset.range m,
        ((m + 1).choose (i + 2) : ℂ) * iteratedDeriv (i + 2) (fun z : ℂ ↦ z) 0 *
          iteratedDeriv (m + 1 - (i + 2)) (deriv f) 0 = 0 := fun i _ ↦ by
      rw [iteratedDeriv_fun_id_zero]
      simp
    rw [Finset.sum_eq_zero hzero, zero_add, Nat.choose_zero_right, Nat.choose_one_right] at hmul
    simp only [iteratedDeriv_fun_id_zero, Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_mul,
      add_zero, mul_one, zero_add, Nat.add_sub_cancel] at hmul
    have hit : iteratedDeriv (m + 1) (fun z ↦ z * deriv f z) 0 =
        ((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) f 0 := by
      rw [hmul, ← iteratedDeriv_succ']
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hit, mul_div_assoc]

private lemma exists_isNormalizedCaratheodory_cayleySchwarzMap_eqOn {ω : ℂ → ℂ}
    (hω : Complex.IsSchwarzMap ω) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      Set.EqOn ω (Complex.cayleySchwarzMap p) (Metric.ball 0 1) := by
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : Complex.IsNormalizedCaratheodory p :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  refine ⟨p, hp, fun z hz ↦ ?_⟩
  have h1ω : 1 - ω z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  obtain ⟨_, hcay⟩ := cayleySchwarzMap_eq_sub_one_div_add_one hp hz
  rw [hcay]
  dsimp only [p]
  have hnum : (1 + ω z) / (1 - ω z) - 1 = 2 * ω z / (1 - ω z) := by
    field_simp [h1ω]; ring
  have hden : (1 + ω z) / (1 - ω z) + 1 = 2 / (1 - ω z) := by
    field_simp [h1ω]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1ω]
  field_simp

private lemma taylorCoeffZero_luneDomFun_comp {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    Complex.taylorCoeffZero (luneDomFun ∘ ω) 0 = 1 ∧
      Complex.taylorCoeffZero (luneDomFun ∘ ω) 1 = Complex.taylorCoeffZero ω 1 ∧
      Complex.taylorCoeffZero (luneDomFun ∘ ω) 2 =
        Complex.taylorCoeffZero ω 2 + Complex.taylorCoeffZero ω 1 ^ 2 / 2 ∧
      Complex.taylorCoeffZero (luneDomFun ∘ ω) 3 =
        Complex.taylorCoeffZero ω 3 +
          Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 := by
  obtain ⟨hc0, hc1, hc2⟩ := Complex.taylorCoeffZero_comp_zero_one_two differentiableOn_luneDomFun hω
  have hc3 := taylorCoeffZero_comp_three differentiableOn_luneDomFun hω
  rw [hc0, hc1, hc2, hc3, luneDomFun_zero, taylorCoeffZero_luneDomFun_one,
    taylorCoeffZero_luneDomFun_two, taylorCoeffZero_luneDomFun_three]
  exact ⟨rfl, by ring, by ring, by ring⟩

private lemma taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun {f ω : ℂ → ℂ}
    (hf : Complex.IsSchlicht f) (hω : Complex.IsSchwarzMap ω)
    (hsub : Set.EqOn (Complex.logDerivNormalized f) (luneDomFun ∘ ω) (Metric.ball 0 1)) :
    Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero ω 2 / 2 + (3 / 4 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 2 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero ω 3 / 3 +
          (5 / 6 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          (5 / 12 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
  have hf_norm : Complex.IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  let Q : ℂ → ℂ := luneDomFun ∘ ω
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    differentiableOn_luneDomFun.comp hω.differentiableOn hω.mapsTo
  have heq_ball : Set.EqOn (fun z ↦ z * deriv f z) (fun z ↦ Q z * f z) (Metric.ball 0 1) := by
    intro z hz
    have hd : dslope f 0 z ≠ 0 := hf.dslope_ne_zero hz
    have hld := hf.logDerivNormalized_eq_deriv_div_dslope hz
    have hderiv : deriv f z = Q z * dslope f 0 z := by
      rw [← div_mul_cancel₀ (deriv f z) hd, ← hld, hsub hz]
    calc z * deriv f z = z * (Q z * dslope f 0 z) := by rw [hderiv]
      _ = Q z * (z * dslope f 0 z) := by ring
      _ = Q z * f z := by rw [← hf_norm.eq_mul_dslope z]
  obtain ⟨hQ0, hQ1, hQ2, hQ3⟩ := taylorCoeffZero_luneDomFun_comp hω
  have hf0 : Complex.taylorCoeffZero f 0 = 0 := hf_norm.taylorCoeffZero_eq_zero
  have hf1 : Complex.taylorCoeffZero f 1 = 1 := hf_norm.taylorCoeffZero_eq_one
  have heq2 : ((2 : ℕ) : ℂ) * Complex.taylorCoeffZero f 2 =
      Complex.taylorCoeffZero (fun z ↦ Q z * f z) 2 := by
    rw [← taylorCoeffZero_mul_deriv hf_norm.differentiableOn 2]
    exact Complex.taylorCoeffZero_congr_ball heq_ball 2
  rw [taylorCoeffZero_mul hQ_diff hf_norm.differentiableOn 2] at heq2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at heq2
  rw [hQ0, hQ1, hf0, hf1] at heq2
  have ha2 : Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 := by
    push_cast at heq2; linear_combination heq2
  have heq3 : ((3 : ℕ) : ℂ) * Complex.taylorCoeffZero f 3 =
      Complex.taylorCoeffZero (fun z ↦ Q z * f z) 3 := by
    rw [← taylorCoeffZero_mul_deriv hf_norm.differentiableOn 3]
    exact Complex.taylorCoeffZero_congr_ball heq_ball 3
  rw [taylorCoeffZero_mul hQ_diff hf_norm.differentiableOn 3] at heq3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at heq3
  rw [hQ0, hQ1, hQ2, hf0, hf1, ha2] at heq3
  have ha3 : Complex.taylorCoeffZero f 3 =
      Complex.taylorCoeffZero ω 2 / 2 + (3 / 4 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 2 := by
    push_cast at heq3; linear_combination heq3 / 2
  have heq4 : ((4 : ℕ) : ℂ) * Complex.taylorCoeffZero f 4 =
      Complex.taylorCoeffZero (fun z ↦ Q z * f z) 4 := by
    rw [← taylorCoeffZero_mul_deriv hf_norm.differentiableOn 4]
    exact Complex.taylorCoeffZero_congr_ball heq_ball 4
  rw [taylorCoeffZero_mul hQ_diff hf_norm.differentiableOn 4] at heq4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at heq4
  rw [hQ0, hQ1, hQ2, hQ3, hf0, hf1, ha2, ha3] at heq4
  have ha4 : Complex.taylorCoeffZero f 4 =
      Complex.taylorCoeffZero ω 3 / 3 +
        (5 / 6 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
        (5 / 12 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
    push_cast at heq4; linear_combination heq4 / 3
  exact ⟨ha2, ha3, ha4⟩

private lemma isSchwarzMap_pow {k : ℕ} (hk : 1 ≤ k) :
    Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ k) := by
  have hk0 : k ≠ 0 := by omega
  refine Complex.isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow k, fun z hz ↦ ?_, zero_pow hk0⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg z) hz.le hk0).trans_lt hz

private lemma taylorCoeffZero_cubic_poly (c₀ c₁ c₂ c₃ : ℂ) :
    let P : ℂ → ℂ := fun z ↦ c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3
    Complex.taylorCoeffZero P 0 = c₀ ∧
      Complex.taylorCoeffZero P 1 = c₁ ∧
      Complex.taylorCoeffZero P 2 = c₂ ∧
      Complex.taylorCoeffZero P 3 = c₃ := by
  intro P
  have hd1 : deriv P = fun z ↦ c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2 := by
    ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w) c₁ z := by
      simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
    have h2 : HasDerivAt (fun w : ℂ ↦ c₂ * w ^ 2) (2 * c₂ * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 z).const_mul c₂
    have h3 : HasDerivAt (fun w : ℂ ↦ c₃ * w ^ 3) (3 * c₃ * z ^ 2) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 3 z).const_mul c₃
    exact ((h1.add h2).add h3).deriv
  have hd2 : deriv (deriv P) = fun z ↦ 2 * c₂ + 6 * c₃ * z := by
    rw [hd1]; ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ c₁ + 2 * c₂ * w) (2 * c₂) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * c₂)).const_add c₁
    have h2 : HasDerivAt (fun w : ℂ ↦ 3 * c₃ * w ^ 2) (6 * c₃ * z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_pow 2 z).const_mul (3 * c₃)).congr_deriv (by ring)
    exact (h1.add h2).deriv
  have hd3 : deriv (deriv (deriv P)) = fun _ ↦ 6 * c₃ := by
    rw [hd2]; ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ 2 * c₂ + 6 * c₃ * w) (6 * c₃) z := by
      simpa using ((hasDerivAt_id z).const_mul (6 * c₃)).const_add (2 * c₂)
    exact h1.deriv
  refine ⟨by simp [P, Complex.taylorCoeffZero_zero], ?_, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_one, hd1]; simp
  · rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hd2]; simp
  · rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one, hd3]; ring

private lemma taylorCoeffZero_sq :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 1 = 0 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 2 = 1 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 3 = 0 := by
  have h := taylorCoeffZero_cubic_poly 0 0 1 0
  have heq : (fun z : ℂ ↦ z ^ 2) = fun z ↦ 0 + 0 * z + 1 * z ^ 2 + 0 * z ^ 3 := by ext z; ring
  rw [heq]; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

private lemma taylorCoeffZero_cube :
    Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 1 = 0 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 2 = 0 ∧
      Complex.taylorCoeffZero (fun z : ℂ ↦ z ^ 3) 3 = 1 := by
  have h := taylorCoeffZero_cubic_poly 0 0 0 1
  have heq : (fun z : ℂ ↦ z ^ 3) = fun z ↦ 0 + 0 * z + 0 * z ^ 2 + 1 * z ^ 3 := by ext z; ring
  rw [heq]; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

private lemma diskIntegralZero_dslope_lune_comp_mul {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    {u : ℂ} (hu : ‖u‖ = 1) (hinv : ∀ w ∈ Metric.ball (0 : ℂ) 1, ω (u * w) = ω w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) (u * z) =
      diskIntegralZero (dslope (fun t ↦ luneDomFun (ω t) - 1) 0) z := by
  let v : ℂ → ℂ := fun t ↦ luneDomFun (ω t) - 1
  let ψ : ℂ → ℂ := dslope v 0
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hv0 : v 0 = 0 := by simp [v, hω.map_zero]
  have hv_diff : DifferentiableOn ℂ v (Metric.ball 0 1) :=
    (differentiableOn_luneDomFun.comp hω.differentiableOn hω.mapsTo).sub (differentiableOn_const 1)
  have hψ_rot : ∀ w ∈ Metric.ball (0 : ℂ) 1, u * ψ (u * w) = ψ w := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      rw [mul_zero]
      have hev : (fun t ↦ v (u * t)) =ᶠ[𝓝 (0 : ℂ)] v := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with t ht
        exact congrArg (fun ξ ↦ luneDomFun ξ - 1) (hinv t ht)
      have hd_comp : HasDerivAt (fun t ↦ v (u * t)) (deriv v 0 * u) 0 := by
        have hvd : HasDerivAt v (deriv v 0) (u * 0) := by
          rw [mul_zero]
          exact (hv_diff.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
        exact hvd.comp 0 (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u)
      dsimp only [ψ]
      rw [dslope_same, mul_comm, ← hd_comp.deriv, hev.deriv_eq]
    · dsimp only [ψ]
      rw [dslope_of_ne _ (mul_ne_zero hu_ne hw0), dslope_of_ne _ hw0, slope_def_field,
        slope_def_field, hv0, sub_zero, sub_zero]
      have hvw : v (u * w) = v w := congrArg (fun ξ ↦ luneDomFun ξ - 1) (hinv w hw)
      rw [hvw]
      field_simp [hu_ne, hw0]; ring
  rw [diskIntegralZero_def, diskIntegralZero_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hmem : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
  have hcomm : (s : ℂ) * (u * z) = u * ((s : ℂ) * z) := by ring
  change (u * z) * ψ ((s : ℂ) * (u * z)) = z * ψ ((s : ℂ) * z)
  rw [hcomm, ← hψ_rot ((s : ℂ) * z) hmem]
  ring

private lemma luneStarlikeRealize_mul_of_invariant {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    {u : ℂ} (hu : ‖u‖ = 1) (hinv : ∀ w ∈ Metric.ball (0 : ℂ) 1, ω (u * w) = ω w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneStarlikeRealize ω (u * z) = u * luneStarlikeRealize ω z := by
  rw [luneStarlikeRealize_def, luneStarlikeRealize_def,
    diskIntegralZero_dslope_lune_comp_mul hω hu hinv hz, mul_assoc]

private lemma luneConvexRealize_mul_of_invariant {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    {u : ℂ} (hu : ‖u‖ = 1) (hinv : ∀ w ∈ Metric.ball (0 : ℂ) 1, ω (u * w) = ω w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneConvexRealize ω (u * z) = u * luneConvexRealize ω z := by
  rw [luneConvexRealize_def, diskIntegralZero_def, diskIntegralZero_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hmem : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
  have hcomm : (s : ℂ) * (u * z) = u * ((s : ℂ) * z) := by ring
  rw [hcomm, diskIntegralZero_dslope_lune_comp_mul hω hu hinv hmem, mul_assoc]

private lemma exists_real_tau_caratheodory_cubic {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) (α β γ : ℂ) :
    ∃ (x : ℝ) (τ₂ τ₃ : ℂ), x ∈ Set.Icc (0 : ℝ) 1 ∧ ‖τ₂‖ ≤ 1 ∧ ‖τ₃‖ ≤ 1 ∧
      ‖α * Complex.taylorCoeffZero p 3 +
          β * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
          γ * Complex.taylorCoeffZero p 1 ^ 3‖ =
        ‖α * (2 * (x : ℂ) ^ 3 + 4 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
              2 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
              2 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) +
          β * (2 * (x : ℂ)) * (2 * (x : ℂ) ^ 2 + 2 * ((1 - x ^ 2 : ℝ) : ℂ) * τ₂) +
          γ * (2 * (x : ℂ)) ^ 3‖ := by
  let c₁ : ℂ := Complex.taylorCoeffZero p 1
  have hrot : ∃ u : ℂ, ‖u‖ = 1 ∧ u * c₁ = (‖c₁‖ : ℂ) := by
    by_cases hc0 : c₁ = 0
    · exact ⟨1, norm_one, by simp [hc0]⟩
    · refine ⟨starRingEnd ℂ c₁ / (‖c₁‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c₁),
          div_self (norm_ne_zero_iff.mpr hc0)]
      · have hne : (‖c₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
  obtain ⟨u, hu, huc₁⟩ := hrot
  let q : ℂ → ℂ := fun z ↦ p (u * z)
  have hq : Complex.IsNormalizedCaratheodory q := hp.comp_mul hu.le
  have hq1 : Complex.taylorCoeffZero q 1 = (‖c₁‖ : ℂ) := by
    rw [taylorCoeffZero_comp_mul_one hp u, pow_one]; exact huc₁
  have hcubic_norm :
      ‖α * Complex.taylorCoeffZero p 3 +
          β * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
          γ * Complex.taylorCoeffZero p 1 ^ 3‖ =
        ‖α * Complex.taylorCoeffZero q 3 +
          β * Complex.taylorCoeffZero q 1 * Complex.taylorCoeffZero q 2 +
          γ * Complex.taylorCoeffZero q 1 ^ 3‖ := by
    have hfac : α * Complex.taylorCoeffZero q 3 +
        β * Complex.taylorCoeffZero q 1 * Complex.taylorCoeffZero q 2 +
        γ * Complex.taylorCoeffZero q 1 ^ 3 =
      u ^ 3 * (α * Complex.taylorCoeffZero p 3 +
        β * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        γ * Complex.taylorCoeffZero p 1 ^ 3) := by
      dsimp only [q]
      rw [taylorCoeffZero_comp_mul_one hp u, taylorCoeffZero_comp_mul_two hp u,
        taylorCoeffZero_comp_mul_three hp u]
      ring
    rw [hfac, norm_mul, norm_pow, hu, one_pow, one_mul]
  obtain ⟨τ₁, τ₂, τ₃, _, hτ₂, hτ₃, h1, h2, h3⟩ := exists_caratheodory_coeff_one_two_three hq
  let x : ℝ := ‖c₁‖ / 2
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 := by
    have hc_le : ‖c₁‖ ≤ 2 :=
      norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp (by omega)
    dsimp only [x]; linarith
  have hτ₁_eq : τ₁ = (x : ℂ) := by
    rw [hq1] at h1
    dsimp only [x]
    push_cast
    linear_combination -h1 / 2
  subst hτ₁_eq
  have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx_nonneg]
  have hx_conj : starRingEnd ℂ (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  refine ⟨x, τ₂, τ₃, ⟨hx_nonneg, hx_le⟩, hτ₂, hτ₃, ?_⟩
  rw [hcubic_norm, h1, h2, h3, hx_norm, hx_conj]

end PrivateHelpers

/-! ### Section 3.1: Lune-starlike class $\mathcal{S}_{\leftmoon}^*$ and sharp Schippers bounds -/

section LuneStarlikeBounds

/-- Schwarz-coefficient parameterization of $a_2, a_3, a_4$ for every lune-starlike function
$f \in \mathcal{S}_{\leftmoon}^*$. -/
theorem exists_schwarz_coeff_of_isLuneStarlike {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero ω 2 / 2 + (3 / 4 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 2 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero ω 3 / 3 +
          (5 / 6 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          (5 / 12 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hf.isSubordinate
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun hf.isSchlicht hω
    hsub
  exact ⟨ω, hω, ha2, ha3, ha4⟩

/-- Carathéodory-coefficient parameterization of $a_2, a_3, a_4$ for every lune-starlike function
$f \in \mathcal{S}_{\leftmoon}^*$: there exists $p \in \mathcal{P}$ such that
$a_2 = c_1 / 2$, $a_3 = c_2 / 4 + c_1^2 / 16$, and
$a_4 = c_3 / 6 + c_1 c_2 / 24 - c_1^3 / 96$. -/
theorem exists_caratheodory_coeff_of_isLuneStarlike {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero p 1 / 2 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero p 2 / 4 + Complex.taylorCoeffZero p 1 ^ 2 / 16 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero p 3 / 6 +
          Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 / 24 -
          Complex.taylorCoeffZero p 1 ^ 3 / 96 := by
  obtain ⟨ω, hω, ha2, ha3, ha4⟩ := exists_schwarz_coeff_of_isLuneStarlike hf
  obtain ⟨p, hp, heq⟩ := exists_isNormalizedCaratheodory_cayleySchwarzMap_eqOn hω
  have hω1 : Complex.taylorCoeffZero ω 1 = Complex.taylorCoeffZero p 1 / 2 :=
    (Complex.taylorCoeffZero_congr_ball heq 1).trans (taylorCoeffZero_cayleySchwarzMap_one hp)
  have hω2 : Complex.taylorCoeffZero ω 2 =
      (Complex.taylorCoeffZero p 2 - Complex.taylorCoeffZero p 1 ^ 2 / 2) / 2 :=
    (Complex.taylorCoeffZero_congr_ball heq 2).trans (taylorCoeffZero_cayleySchwarzMap_two hp)
  have hω3 : Complex.taylorCoeffZero ω 3 =
      (Complex.taylorCoeffZero p 3 -
        Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        Complex.taylorCoeffZero p 1 ^ 3 / 4) / 2 :=
    (Complex.taylorCoeffZero_congr_ball heq 3).trans (taylorCoeffZero_cayleySchwarzMap_three hp)
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · rw [ha2, hω1]
  · rw [ha3, hω1, hω2]; ring
  · rw [ha4, hω1, hω2, hω3]; ring

/-- Direct Carathéodory-coefficient evaluation for
`luneStarlikeRealize (Complex.cayleySchwarzMap p)` whenever $p \in \mathcal{P}$. -/
theorem exists_caratheodory_coeff_of_luneStarlikeRealize {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    Complex.taylorCoeffZero (luneStarlikeRealize (Complex.cayleySchwarzMap p)) 2 =
        Complex.taylorCoeffZero p 1 / 2 ∧
      Complex.taylorCoeffZero (luneStarlikeRealize (Complex.cayleySchwarzMap p)) 3 =
        Complex.taylorCoeffZero p 2 / 4 + Complex.taylorCoeffZero p 1 ^ 2 / 16 ∧
      Complex.taylorCoeffZero (luneStarlikeRealize (Complex.cayleySchwarzMap p)) 4 =
        Complex.taylorCoeffZero p 3 / 6 +
          Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 / 24 -
          Complex.taylorCoeffZero p 1 ^ 3 / 96 := by
  have hω : Complex.IsSchwarzMap (Complex.cayleySchwarzMap p) := isSchwarzMap_cayleySchwarzMap hp
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun
    (isLuneStarlike_luneStarlikeRealize hω).isSchlicht hω
    (fun _ hz ↦ logDerivNormalized_luneStarlikeRealize hω hz)
  rw [ha2, ha3, ha4, taylorCoeffZero_cayleySchwarzMap_one hp,
    taylorCoeffZero_cayleySchwarzMap_two hp, taylorCoeffZero_cayleySchwarzMap_three hp]
  exact ⟨rfl, by ring, by ring⟩

/-- Second-coefficient bound for lune-starlike functions: every $f \in \mathcal{S}_{\leftmoon}^*$
satisfies $\|a_2\| \le 1$. -/
theorem IsLuneStarlike.norm_taylorCoeffZero_two_le {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ 1 := by
  obtain ⟨p, hp, ha2, _, _⟩ := exists_caratheodory_coeff_of_isLuneStarlike hf
  have hc1 : ‖Complex.taylorCoeffZero p 1‖ ≤ 2 :=
    norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp (by omega)
  rw [ha2, norm_div, Complex.norm_ofNat]
  linarith

/-- Sharp upper bound on the third-order Schippers functional over $\mathcal{S}_{\leftmoon}^*$:
every $f \in \mathcal{S}_{\leftmoon}^*$ satisfies $\|\sigma_3(f)(0)\| \le 3$. -/
theorem IsLuneStarlike.norm_schippersDeriv_three_zero_le {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ‖schippersDeriv 3 f 0‖ ≤ 3 := by
  obtain ⟨p, hp, ha2, ha3, _⟩ := exists_caratheodory_coeff_of_isLuneStarlike hf
  have hsig : schippersDeriv 3 f 0 =
      (3 / 2 : ℂ) * (Complex.taylorCoeffZero p 2 -
        ((3 / 4 : ℝ) : ℂ) * Complex.taylorCoeffZero p 1 ^ 2) := by
    rw [schippersDeriv_three_zero hf.isNormalizedAnalytic, ha2, ha3]
    push_cast; ring
  have hfs := norm_caratheodory_feketeSzego_real_le hp (3 / 4)
  rw [maMindaFeketeBound_of_mem_Icc (by norm_num)] at hfs
  rw [hsig, norm_mul]
  have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  rw [h32]
  linarith

/-- Extremal lune-starlike function $f_1$ attaining $\|\sigma_3(f_1)(0)\| = 3$ ($\omega(z) = z^2$).
-/
noncomputable def luneStarlikeExtremalThree : ℂ → ℂ := luneStarlikeRealize (fun z ↦ z ^ 2)
/-- Definitional formula for `luneStarlikeExtremalThree`. -/
theorem luneStarlikeExtremalThree_def :
    luneStarlikeExtremalThree = luneStarlikeRealize (fun z ↦ z ^ 2) := by rfl
/-- `luneStarlikeExtremalThree` belongs to the lune-starlike class $\mathcal{S}_{\leftmoon}^*$. -/
theorem isLuneStarlike_luneStarlikeExtremalThree : IsLuneStarlike luneStarlikeExtremalThree := by
  rw [luneStarlikeExtremalThree_def]
  exact isLuneStarlike_luneStarlikeRealize (isSchwarzMap_pow (by omega))
/-- Second Maclaurin coefficient of `luneStarlikeExtremalThree`: $a_2(f_1) = 0$. -/
theorem taylorCoeffZero_luneStarlikeExtremalThree_two :
    Complex.taylorCoeffZero luneStarlikeExtremalThree 2 = 0 := by
  have hω := isSchwarzMap_pow (k := 2) (by omega)
  obtain ⟨ha2, _, _⟩ := taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun
    isLuneStarlike_luneStarlikeExtremalThree.isSchlicht hω (fun _ hz ↦ by
      rw [luneStarlikeExtremalThree_def]; exact logDerivNormalized_luneStarlikeRealize hω hz)
  rw [ha2, taylorCoeffZero_sq.1]
/-- Third Maclaurin coefficient of `luneStarlikeExtremalThree`: $a_3(f_1) = 1 / 2$. -/
theorem taylorCoeffZero_luneStarlikeExtremalThree_three :
    Complex.taylorCoeffZero luneStarlikeExtremalThree 3 = 1 / 2 := by
  have hω := isSchwarzMap_pow (k := 2) (by omega)
  obtain ⟨_, ha3, _⟩ := taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun
    isLuneStarlike_luneStarlikeExtremalThree.isSchlicht hω (fun _ hz ↦ by
      rw [luneStarlikeExtremalThree_def]; exact logDerivNormalized_luneStarlikeRealize hω hz)
  rw [ha3, taylorCoeffZero_sq.1, taylorCoeffZero_sq.2.1]; ring
/-- Exact value of $\sigma_3(f_1)(0)$ for `luneStarlikeExtremalThree`: equals `3`. -/
theorem schippersDeriv_three_luneStarlikeExtremalThree_zero :
    schippersDeriv 3 luneStarlikeExtremalThree 0 = 3 := by
  rw [schippersDeriv_three_zero isLuneStarlike_luneStarlikeExtremalThree.isNormalizedAnalytic,
    taylorCoeffZero_luneStarlikeExtremalThree_two, taylorCoeffZero_luneStarlikeExtremalThree_three]
  ring
/-- Sharpness witness for $\sigma_3$ on $\mathcal{S}_{\leftmoon}^*$: $\|\sigma_3(f_1)(0)\| = 3$. -/
theorem norm_schippersDeriv_three_luneStarlikeExtremalThree_zero :
    ‖schippersDeriv 3 luneStarlikeExtremalThree 0‖ = 3 := by
  rw [schippersDeriv_three_luneStarlikeExtremalThree_zero]; norm_num
/-- Two-fold odd symmetry of `luneStarlikeExtremalThree` on `Metric.ball (0 : ℂ) 1`. -/
theorem luneStarlikeExtremalThree_neg {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneStarlikeExtremalThree (-z) = -luneStarlikeExtremalThree z := by
  have h := luneStarlikeRealize_mul_of_invariant (isSchwarzMap_pow (k := 2) (by omega))
    (u := -1) (by norm_num) (fun w _ ↦ by ring) hz
  rw [luneStarlikeExtremalThree_def]; simpa using h

private lemma eight_mul_one_sub_sq_choiKimSugawaMax_lune_le {x : ℝ}
    (hx_pos : 0 < x) (hx_lt : x < 1) :
    8 * (1 - x ^ 2) *
      choiKimSugawaMax (x ^ 3 / (2 * (1 - x ^ 2))) (-2 * x) (-x) ≤ 16 * Real.sqrt (2 / 7) := by
  have hs_pos : 0 < Real.sqrt (2 / 7) := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt (2 / 7) ^ 2 = 2 / 7 := Real.sq_sqrt (by norm_num)
  have hrhs_pos : 0 < 16 * Real.sqrt (2 / 7) := by positivity
  have hrhs_sq : (16 * Real.sqrt (2 / 7)) ^ 2 = 512 / 7 := by rw [mul_pow, hs_sq]; norm_num
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have h1x : 0 < 1 - x := by linarith
  let A : ℝ := x ^ 3 / (2 * (1 - x ^ 2))
  let B : ℝ := -2 * x
  let C : ℝ := -x
  have hA_pos : 0 < A := by positivity
  have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA_pos (by dsimp [C]; linarith)
  have habsA : |A| = A := abs_of_pos hA_pos
  have habsB : |B| = 2 * x := by dsimp [B]; rw [abs_of_neg (by linarith)]; ring
  have habsC : |C| = x := by dsimp [C]; rw [abs_neg, abs_of_pos hx_pos]
  have hdel_eq : -4 * A * C * (C⁻¹ ^ 2 - 1) = 2 * x ^ 2 := by
    dsimp [A, C]; field_simp [hx_pos.ne', h1x2.ne']; ring
  have hB_sq : B ^ 2 = 4 * x ^ 2 := by dsimp [B]; ring
  by_cases hx_half : x < 1 / 2
  · have hcks := choiKimSugawaMax_eq_first_of_mul_neg hAC
      (by rw [hdel_eq, hB_sq]; nlinarith) (by rw [habsB, habsC]; linarith)
    have hval : 8 * (1 - x ^ 2) * choiKimSugawaMax A B C = 8 + 4 * x ^ 3 := by
      rw [hcks, habsA, hB_sq, habsC]; dsimp [A]
      have h1x2_fac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      field_simp [h1x2.ne', h1x.ne']; ring
    have h17_lt : (17 / 2 : ℝ) < 16 * Real.sqrt (2 / 7) := by
      have hsq : (17 / 2 : ℝ) ^ 2 < (16 * Real.sqrt (2 / 7)) ^ 2 := by rw [hrhs_sq]; norm_num
      nlinarith
    have hx3 : x ^ 3 < 1 / 8 := by nlinarith
    dsimp only [A, B, C] at hval; linarith
  · have hnot1 : ¬ (-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
      rintro ⟨_, hlt⟩; rw [habsB, habsC] at hlt; linarith
    have hnot2 : ¬ (B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1))) := by
      intro hlt; have hlt' := (lt_min_iff.mp hlt).2; rw [hdel_eq, hB_sq] at hlt'; nlinarith
    have hcks := choiKimSugawaMax_eq_boundary_of_mul_neg hAC hnot1 hnot2
    by_cases hx_rt : x ≤ Real.sqrt (2 / 5)
    · have hx2_le : x ^ 2 ≤ 2 / 5 := by
        have h1 : x ^ 2 ≤ Real.sqrt (2 / 5) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_rt 2
        rwa [Real.sq_sqrt (by norm_num)] at h1
      have hbnd_cond : |A * B| ≤ |C| * (|B| - 4 * |A|) := by
        rw [abs_mul, habsA, habsB, habsC]; dsimp [A]
        have hlhs : x ^ 3 / (2 * (1 - x ^ 2)) * (2 * x) = x ^ 4 / (1 - x ^ 2) := by
          field_simp [h1x2.ne']
        have hrhs : x * (2 * x - 4 * (x ^ 3 / (2 * (1 - x ^ 2)))) =
            x ^ 2 * (2 - 4 * x ^ 2) / (1 - x ^ 2) := by field_simp [h1x2.ne']; ring
        rw [hlhs, hrhs]; exact div_le_div_of_nonneg_right (by nlinarith) h1x2.le
      have hbnd := choiKimSugawaBoundary_eq_second_of_mul_neg hAC hbnd_cond
      have hval : 8 * (1 - x ^ 2) * choiKimSugawaMax A B C = 24 * x - 28 * x ^ 3 := by
        rw [hcks, hbnd, habsA, habsB, habsC]; dsimp [A]; field_simp [h1x2.ne']; ring
      have hsos : 16 * Real.sqrt (2 / 7) - (24 * x - 28 * x ^ 3) =
          28 * (x - Real.sqrt (2 / 7)) ^ 2 * (x + 2 * Real.sqrt (2 / 7)) := by
        have h7 : 7 * Real.sqrt (2 / 7) ^ 2 = 2 := by rw [hs_sq]; norm_num
        linear_combination (12 * x - 8 * Real.sqrt (2 / 7)) * h7
      have hpos_sos : 0 ≤ 28 * (x - Real.sqrt (2 / 7)) ^ 2 *
          (x + 2 * Real.sqrt (2 / 7)) := by positivity
      dsimp only [A, B, C] at hval; linarith
    · push Not at hx_rt
      have hx2_gt : 2 / 5 < x ^ 2 := by
        have h1 : Real.sqrt (2 / 5) ^ 2 < x ^ 2 :=
          pow_lt_pow_left₀ hx_rt (by positivity) two_ne_zero
        rwa [Real.sq_sqrt (by norm_num)] at h1
      have hbnd_le := choiKimSugawaBoundary_le_unconstrained (B := B) hAC
      have hrad : 1 - B ^ 2 / (4 * A * C) = (2 - x ^ 2) / x ^ 2 := by
        dsimp [A, B, C]; field_simp [hx_pos.ne', h1x2.ne']; ring
      have h2x2_pos : 0 < 2 - x ^ 2 := by nlinarith
      have hsumCA : |C| + |A| = x * (2 - x ^ 2) / (2 * (1 - x ^ 2)) := by
        rw [habsC, habsA]; dsimp [A]; field_simp [h1x2.ne']; ring
      have hsqrt_eq : Real.sqrt (1 - B ^ 2 / (4 * A * C)) = Real.sqrt (2 - x ^ 2) / x := by
        rw [hrad, Real.sqrt_div h2x2_pos.le, Real.sqrt_sq hx_pos.le]
      have hrat : ∀ s : ℝ,
          8 * (1 - x ^ 2) * (x * (2 - x ^ 2) / (2 * (1 - x ^ 2)) * (s / x)) =
            4 * (2 - x ^ 2) * s := fun s ↦ by field_simp [hx_pos.ne', h1x2.ne']; ring
      have hle_unc : 8 * (1 - x ^ 2) * choiKimSugawaMax A B C ≤
          4 * (2 - x ^ 2) * Real.sqrt (2 - x ^ 2) := by
        rw [hcks, ← hrat (Real.sqrt (2 - x ^ 2)), ← hsumCA, ← hsqrt_eq]
        exact mul_le_mul_of_nonneg_left hbnd_le (by positivity)
      have hsq_lt : (4 * (2 - x ^ 2) * Real.sqrt (2 - x ^ 2)) ^ 2 <
          (16 * Real.sqrt (2 / 7)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h2x2_pos.le, hrhs_sq]
        have h2x2_lt : 2 - x ^ 2 < 8 / 5 := by linarith
        have hpow3 : (2 - x ^ 2) ^ 3 < (8 / 5 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h2x2_lt h2x2_pos.le (by omega)
        nlinarith
      have hunc_lt : 4 * (2 - x ^ 2) * Real.sqrt (2 - x ^ 2) < 16 * Real.sqrt (2 / 7) := by
        nlinarith [Real.sqrt_pos.mpr h2x2_pos]
      dsimp only [A, B, C] at hle_unc; linarith

private lemma norm_luneStarlike_cubic_le_of_isNormalizedCaratheodory {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ‖4 * Complex.taylorCoeffZero p 3 -
        8 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (7 / 2 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3‖ ≤
      16 * Real.sqrt (2 / 7) := by
  have hs_pos : 0 < Real.sqrt (2 / 7) := Real.sqrt_pos.mpr (by norm_num)
  have hrhs_sq : (16 * Real.sqrt (2 / 7)) ^ 2 = 512 / 7 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h8_lt : (8 : ℝ) < 16 * Real.sqrt (2 / 7) := by
    have hsq : (8 : ℝ) ^ 2 < (16 * Real.sqrt (2 / 7)) ^ 2 := by rw [hrhs_sq]; norm_num
    nlinarith
  have hsub : 4 * Complex.taylorCoeffZero p 3 -
      8 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
      (7 / 2 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 =
    4 * Complex.taylorCoeffZero p 3 +
      (-8 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
      (7 / 2 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 := by ring
  rw [hsub]
  obtain ⟨x, τ₂, τ₃, ⟨hx0, hx1⟩, hτ₂, hτ₃, hnorm_eq⟩ :=
    exists_real_tau_caratheodory_cubic hp 4 (-8) (7 / 2)
  rw [hnorm_eq]
  have halg :
      4 * (2 * (x : ℂ) ^ 3 + 4 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
            2 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
            2 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) +
        (-8 : ℂ) * (2 * (x : ℂ)) * (2 * (x : ℂ) ^ 2 + 2 * ((1 - x ^ 2 : ℝ) : ℂ) * τ₂) +
        (7 / 2 : ℂ) * (2 * (x : ℂ)) ^ 3 =
      4 * (x : ℂ) ^ 3 + 8 * ((1 - x ^ 2 : ℝ) : ℂ) *
        (-2 * (x : ℂ) * τ₂ - (x : ℂ) * τ₂ ^ 2 + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by ring
  rw [halg]
  rcases hx0.eq_or_lt with rfl | hx_pos
  · have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
    have h0_simp : 4 * ((0 : ℝ) : ℂ) ^ 3 + 8 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) *
        (-2 * ((0 : ℝ) : ℂ) * τ₂ - ((0 : ℝ) : ℂ) * τ₂ ^ 2 +
          ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) =
        8 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by push_cast; ring
    rw [h0_simp, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg h1τ₂]
    have hm : (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := mul_le_of_le_one_right h1τ₂ hτ₃
    nlinarith [sq_nonneg ‖τ₂‖]
  · rcases hx1.eq_or_lt with rfl | hx_lt
    · have h1_simp : 4 * ((1 : ℝ) : ℂ) ^ 3 + 8 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) *
          (-2 * ((1 : ℝ) : ℂ) * τ₂ - ((1 : ℝ) : ℂ) * τ₂ ^ 2 +
            ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) = 4 := by push_cast; ring
      rw [h1_simp]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]; linarith
    · have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
      let A : ℝ := x ^ 3 / (2 * (1 - x ^ 2))
      let B : ℝ := -2 * x
      let C : ℝ := -x
      have hinside : 4 * (x : ℂ) ^ 3 + 8 * ((1 - x ^ 2 : ℝ) : ℂ) *
          (-2 * (x : ℂ) * τ₂ - (x : ℂ) * τ₂ ^ 2 + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) =
          ((8 * (1 - x ^ 2) : ℝ) : ℂ) *
            (((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
              ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
        have hr : 8 * (1 - x ^ 2) * A = 4 * x ^ 3 := by
          dsimp [A]; field_simp [h1x2.ne']; ring
        have hc := congrArg Complex.ofReal hr
        push_cast at hc
        dsimp only [B, C]; push_cast; linear_combination -hc
      rw [hinside, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have ht1 := norm_add_le ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2)
        (((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1τ₂] at ht1
      have ht2 : (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := mul_le_of_le_one_right h1τ₂ hτ₃
      have hobj := choiKimSugawaObj_le_choiKimSugawaMax (A := A) (B := B) (C := C) hτ₂
      rw [choiKimSugawaObj_apply] at hobj
      have hmul_le : 8 * (1 - x ^ 2) *
          ‖((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤
          8 * (1 - x ^ 2) * choiKimSugawaMax A B C :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hmul_le.trans (eight_mul_one_sub_sq_choiKimSugawaMax_lune_le hx_pos hx_lt)

/-- Sharp upper bound on the fourth-order Schippers functional over $\mathcal{S}_{\leftmoon}^*$:
every $f \in \mathcal{S}_{\leftmoon}^*$ satisfies
$\|\sigma_4(f)(0)\| \le 16 \sqrt{2 / 7}$. -/
theorem IsLuneStarlike.norm_schippersDeriv_four_zero_le {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ‖schippersDeriv 4 f 0‖ ≤ 16 * Real.sqrt (2 / 7) := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_isLuneStarlike hf
  have hsig : schippersDeriv 4 f 0 =
      4 * Complex.taylorCoeffZero p 3 -
        8 * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (7 / 2 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 := by
    rw [schippersDeriv_four_zero hf.isNormalizedAnalytic, ha2, ha3, ha4]; ring
  rw [hsig]
  exact norm_luneStarlike_cubic_le_of_isNormalizedCaratheodory hp

/-- Explicit lune-starlike witness at $(\tau_1, \tau_2, \tau_3) = (1 / 4, 1 / 3, -1)$ realizing
the interior Choi–Kim–Sugawa maximum $8 + 4 x^3 = 129 / 16$ at $x = 1 / 4 \in (0, 1 / 2)$. -/
noncomputable def luneStarlikeCaseAWitness : ℂ → ℂ :=
  luneStarlikeRealize
    (Complex.cayleySchwarzMap (caratheodoryExtremalThree (1 / 4) (1 / 3) (-1)))

/-- Definitional formula for `luneStarlikeCaseAWitness`. -/
theorem luneStarlikeCaseAWitness_def :
    luneStarlikeCaseAWitness =
      luneStarlikeRealize
        (Complex.cayleySchwarzMap (caratheodoryExtremalThree (1 / 4) (1 / 3) (-1))) := by rfl

private lemma isNormalizedCaratheodory_caseAWitness_caratheodory :
    Complex.IsNormalizedCaratheodory (caratheodoryExtremalThree (1 / 4) (1 / 3) (-1)) :=
  isNormalizedCaratheodory_caratheodoryExtremalThree
    (by norm_num) (by norm_num) (by norm_num)

/-- `luneStarlikeCaseAWitness` belongs to $\mathcal{S}_{\leftmoon}^*$. -/
theorem isLuneStarlike_luneStarlikeCaseAWitness : IsLuneStarlike luneStarlikeCaseAWitness := by
  rw [luneStarlikeCaseAWitness_def]
  exact isLuneStarlike_luneStarlikeRealize
    (isSchwarzMap_cayleySchwarzMap isNormalizedCaratheodory_caseAWitness_caratheodory)

/-- Second Maclaurin coefficient of `luneStarlikeCaseAWitness`: $a_2 = 1 / 4$
(corresponding to $x = |\tau_1| = 1 / 4 \in (0, \sqrt{2 / 5}]$). -/
theorem taylorCoeffZero_luneStarlikeCaseAWitness_two :
    Complex.taylorCoeffZero luneStarlikeCaseAWitness 2 = 1 / 4 := by
  obtain ⟨ha2, _, _⟩ := exists_caratheodory_coeff_of_luneStarlikeRealize
    isNormalizedCaratheodory_caseAWitness_caratheodory
  rw [luneStarlikeCaseAWitness_def, ha2, taylorCoeffZero_caratheodoryExtremalThree_one]
  norm_num

/-- Exact fourth-order Schippers modulus of `luneStarlikeCaseAWitness` at the origin:
$\|\sigma_4(f)(0)\| = 129 / 16$. -/
theorem norm_schippersDeriv_four_luneStarlikeCaseAWitness_zero :
    ‖schippersDeriv 4 luneStarlikeCaseAWitness 0‖ = 129 / 16 := by
  let p₀ : ℂ → ℂ := caratheodoryExtremalThree (1 / 4) (1 / 3) (-1)
  obtain ⟨ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_luneStarlikeRealize
    isNormalizedCaratheodory_caseAWitness_caratheodory
  have hc1 : Complex.taylorCoeffZero p₀ 1 = 1 / 2 := by
    dsimp [p₀]; rw [taylorCoeffZero_caratheodoryExtremalThree_one]; norm_num
  have hn1 : ‖(1 / 4 : ℂ)‖ ^ 2 = 1 / 16 := by norm_num
  have hn2 : ‖(1 / 3 : ℂ)‖ ^ 2 = 1 / 9 := by norm_num
  have hc2 : Complex.taylorCoeffZero p₀ 2 = 3 / 4 := by
    dsimp [p₀]; rw [taylorCoeffZero_caratheodoryExtremalThree_two, hn1]; push_cast; norm_num
  have hc3 : Complex.taylorCoeffZero p₀ 3 = -11 / 8 := by
    dsimp [p₀]
    rw [taylorCoeffZero_caratheodoryExtremalThree_three, hn1, hn2]
    have hconj : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
      simpa using Complex.conj_ofReal (1 / 4 : ℝ)
    rw [hconj]; push_cast; norm_num
  have hsig : schippersDeriv 4 luneStarlikeCaseAWitness 0 = -129 / 16 := by
    rw [schippersDeriv_four_zero isLuneStarlike_luneStarlikeCaseAWitness.isNormalizedAnalytic,
      luneStarlikeCaseAWitness_def, ha2, ha3, ha4, hc1, hc2, hc3]
    norm_num
  rw [hsig]; norm_num

/-- At $x = 1 / 4 \in (0, \sqrt{2 / 5}]$, `luneStarlikeCaseAWitness` strictly exceeds the
unit-circle boundary cubic $24 x - 28 x^3 = 89 / 16$. -/
theorem luneStarlikeCaseAWitness_gt_caseA_poly :
    24 * (1 / 4 : ℝ) - 28 * (1 / 4 : ℝ) ^ 3 <
      ‖schippersDeriv 4 luneStarlikeCaseAWitness 0‖ := by
  rw [norm_schippersDeriv_four_luneStarlikeCaseAWitness_zero]
  norm_num

/-- Two-factor Blaschke Schwarz map
$\omega_*(z) = z \frac{\sqrt{2 / 7} + z}{1 + \sqrt{2 / 7}\, z}$ generating the extremal
lune-starlike function for $\sigma_4$. -/
noncomputable def luneStarlikeSchwarzFour (z : ℂ) : ℂ :=
  z * ((((Real.sqrt (2 / 7) : ℝ) : ℂ) + z) / (1 + ((Real.sqrt (2 / 7) : ℝ) : ℂ) * z))

/-- Function-level unfolding of `luneStarlikeSchwarzFour`. -/
theorem luneStarlikeSchwarzFour_def :
    luneStarlikeSchwarzFour = fun z ↦
      z * ((((Real.sqrt (2 / 7) : ℝ) : ℂ) + z) / (1 + ((Real.sqrt (2 / 7) : ℝ) : ℂ) * z)) := by
  rfl

/-- Pointwise evaluation formula for `luneStarlikeSchwarzFour`. -/
@[simp, grind =]
theorem luneStarlikeSchwarzFour_apply (z : ℂ) :
    luneStarlikeSchwarzFour z =
      z * ((((Real.sqrt (2 / 7) : ℝ) : ℂ) + z) / (1 + ((Real.sqrt (2 / 7) : ℝ) : ℂ) * z)) := by
  rfl

/-- `luneStarlikeSchwarzFour` belongs to the Schwarz class `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_luneStarlikeSchwarzFour : Complex.IsSchwarzMap luneStarlikeSchwarzFour := by
  let t : ℂ := -((Real.sqrt (2 / 7) : ℝ) : ℂ)
  have hs_nn : 0 ≤ Real.sqrt (2 / 7) := Real.sqrt_nonneg _
  have hs_lt : Real.sqrt (2 / 7) < 1 := by
    have hsq : Real.sqrt (2 / 7) ^ 2 < 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have ht_lt : ‖t‖ < 1 := by
    dsimp [t]; rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_nn]; exact hs_lt
  have hφ_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht_lt
  have hφ_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht_lt
  have heq : luneStarlikeSchwarzFour =
      fun z ↦ z * ((z - t) / (1 - starRingEnd ℂ t * z)) := by
    ext z
    dsimp [t]
    rw [luneStarlikeSchwarzFour_apply, map_neg, Complex.conj_ofReal]
    ring_nf
  rw [heq]
  refine Complex.isSchwarzMap_iff.mpr ⟨differentiableOn_id.mul hφ_diff, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, norm_mul]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφ1 : ‖(z - t) / (1 - starRingEnd ℂ t * z)‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz)
  nlinarith [norm_nonneg z, norm_nonneg ((z - t) / (1 - starRingEnd ℂ t * z))]

private lemma luneStarlikeSchwarzFour_taylor_one_two_three :
    Complex.taylorCoeffZero luneStarlikeSchwarzFour 1 = ((Real.sqrt (2 / 7) : ℝ) : ℂ) ∧
      Complex.taylorCoeffZero luneStarlikeSchwarzFour 2 = 5 / 7 ∧
      Complex.taylorCoeffZero luneStarlikeSchwarzFour 3 =
        -(5 / 7 : ℂ) * ((Real.sqrt (2 / 7) : ℝ) : ℂ) := by
  let t : ℂ := ((Real.sqrt (2 / 7) : ℝ) : ℂ)
  have ht_sq : t ^ 2 = 2 / 7 := by
    dsimp [t]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ht_lt : ‖t‖ < 1 := by
    dsimp [t]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (2 / 7) ^ 2 < 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (2 / 7 : ℝ)]
  let D : ℂ → ℂ := fun z ↦ 1 + t * z + 0 * z ^ 2 + 0 * z ^ 3
  let N : ℂ → ℂ := fun z ↦ 0 + t * z + 1 * z ^ 2 + 0 * z ^ 3
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) := by
    have heq : D = fun z ↦ 1 + t * z := by ext z; dsimp [D]; ring
    rw [heq]
    exact (differentiableOn_const 1).add ((differentiableOn_const t).mul differentiableOn_id)
  have heq_ball : Set.EqOn (fun z ↦ luneStarlikeSchwarzFour z * D z) N (Metric.ball 0 1) := by
    intro z hz
    have htz_lt : ‖-(t * z)‖ < 1 := by
      rw [norm_neg, norm_mul]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg t, norm_nonneg z]
    have hD_ne : 1 + t * z ≠ 0 := by
      have hne := (isUnit_one_sub_of_norm_lt_one htz_lt).ne_zero
      simpa [sub_neg_eq_add] using hne
    dsimp only [D, N]
    rw [luneStarlikeSchwarzFour_apply]
    have hD_simp : 1 + t * z + 0 * z ^ 2 + 0 * z ^ 3 = 1 + t * z := by ring
    change z * ((t + z) / (1 + t * z)) * (1 + t * z + 0 * z ^ 2 + 0 * z ^ 3) = _
    rw [hD_simp, mul_assoc, div_mul_cancel₀ _ hD_ne]; ring
  have hω0 : Complex.taylorCoeffZero luneStarlikeSchwarzFour 0 = 0 :=
    isSchwarzMap_luneStarlikeSchwarzFour.taylorCoeffZero_zero
  obtain ⟨hD0, hD1, hD2, hD3⟩ := taylorCoeffZero_cubic_poly 1 t 0 0
  obtain ⟨_, hN1, hN2, hN3⟩ := taylorCoeffZero_cubic_poly 0 t 1 0
  have hm1 := (Complex.taylorCoeffZero_congr_ball heq_ball 1).symm.trans
    (taylorCoeffZero_mul isSchwarzMap_luneStarlikeSchwarzFour.differentiableOn hD_diff 1)
  have hm2 := (Complex.taylorCoeffZero_congr_ball heq_ball 2).symm.trans
    (taylorCoeffZero_mul isSchwarzMap_luneStarlikeSchwarzFour.differentiableOn hD_diff 2)
  have hm3 := (Complex.taylorCoeffZero_congr_ball heq_ball 3).symm.trans
    (taylorCoeffZero_mul isSchwarzMap_luneStarlikeSchwarzFour.differentiableOn hD_diff 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hm1 hm2 hm3
  rw [hω0, hD0, hD1, hN1] at hm1
  have hω1 : Complex.taylorCoeffZero luneStarlikeSchwarzFour 1 = t := by linear_combination -hm1
  rw [hω0, hω1, hD0, hD1, hD2, hN2, ← sq t, ht_sq] at hm2
  have hω2 : Complex.taylorCoeffZero luneStarlikeSchwarzFour 2 = 5 / 7 := by
    linear_combination -hm2
  rw [hω0, hω1, hω2, hD0, hD1, hD2, hD3, hN3] at hm3
  have hω3 : Complex.taylorCoeffZero luneStarlikeSchwarzFour 3 = -(5 / 7 : ℂ) * t := by
    linear_combination -hm3
  exact ⟨hω1, hω2, hω3⟩

/-- First Maclaurin coefficient of `luneStarlikeSchwarzFour`: $\omega_1 = \sqrt{2 / 7}$. -/
theorem taylorCoeffZero_luneStarlikeSchwarzFour_one :
    Complex.taylorCoeffZero luneStarlikeSchwarzFour 1 = ((Real.sqrt (2 / 7) : ℝ) : ℂ) :=
  luneStarlikeSchwarzFour_taylor_one_two_three.1

/-- Second Maclaurin coefficient of `luneStarlikeSchwarzFour`: $\omega_2 = 5 / 7$. -/
theorem taylorCoeffZero_luneStarlikeSchwarzFour_two :
    Complex.taylorCoeffZero luneStarlikeSchwarzFour 2 = 5 / 7 :=
  luneStarlikeSchwarzFour_taylor_one_two_three.2.1

/-- Third Maclaurin coefficient of `luneStarlikeSchwarzFour`:
$\omega_3 = -(5 / 7) \sqrt{2 / 7}$. -/
theorem taylorCoeffZero_luneStarlikeSchwarzFour_three :
    Complex.taylorCoeffZero luneStarlikeSchwarzFour 3 =
      -(5 / 7 : ℂ) * ((Real.sqrt (2 / 7) : ℝ) : ℂ) :=
  luneStarlikeSchwarzFour_taylor_one_two_three.2.2

/-- Extremal lune-starlike function $f_2$ corresponding to `luneStarlikeSchwarzFour`, attaining
$\|\sigma_4(f_2)(0)\| = 16 \sqrt{2 / 7}$. -/
noncomputable def luneStarlikeExtremalFour : ℂ → ℂ :=
  luneStarlikeRealize luneStarlikeSchwarzFour

/-- Definitional formula for `luneStarlikeExtremalFour`. -/
theorem luneStarlikeExtremalFour_def :
    luneStarlikeExtremalFour = luneStarlikeRealize luneStarlikeSchwarzFour := by rfl

/-- `luneStarlikeExtremalFour` belongs to the lune-starlike class $\mathcal{S}_{\leftmoon}^*$. -/
theorem isLuneStarlike_luneStarlikeExtremalFour : IsLuneStarlike luneStarlikeExtremalFour := by
  rw [luneStarlikeExtremalFour_def]
  exact isLuneStarlike_luneStarlikeRealize isSchwarzMap_luneStarlikeSchwarzFour

private lemma luneStarlikeExtremalFour_taylor_two_three_four :
    Complex.taylorCoeffZero luneStarlikeExtremalFour 2 = ((Real.sqrt (2 / 7) : ℝ) : ℂ) ∧
      Complex.taylorCoeffZero luneStarlikeExtremalFour 3 = 4 / 7 ∧
      Complex.taylorCoeffZero luneStarlikeExtremalFour 4 =
        (10 / 21 : ℂ) * ((Real.sqrt (2 / 7) : ℝ) : ℂ) := by
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun
    isLuneStarlike_luneStarlikeExtremalFour.isSchlicht isSchwarzMap_luneStarlikeSchwarzFour
    (fun _ hz ↦ by
      rw [luneStarlikeExtremalFour_def]
      exact logDerivNormalized_luneStarlikeRealize isSchwarzMap_luneStarlikeSchwarzFour hz)
  let t : ℂ := ((Real.sqrt (2 / 7) : ℝ) : ℂ)
  have ht_sq : t ^ 2 = 2 / 7 := by
    dsimp [t]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ht_cube : t ^ 3 = (2 / 7 : ℂ) * t := by rw [pow_succ, ht_sq]
  rw [ha2, ha3, ha4, taylorCoeffZero_luneStarlikeSchwarzFour_one,
    taylorCoeffZero_luneStarlikeSchwarzFour_two, taylorCoeffZero_luneStarlikeSchwarzFour_three]
  refine ⟨rfl, ?_, ?_⟩
  · change (5 / 7 : ℂ) / 2 + (3 / 4 : ℂ) * t ^ 2 = 4 / 7
    rw [ht_sq]; norm_num
  · change (-(5 / 7 : ℂ) * t) / 3 + (5 / 6 : ℂ) * t * (5 / 7) + (5 / 12 : ℂ) * t ^ 3 =
      (10 / 21 : ℂ) * t
    rw [ht_cube]; ring

/-- Second Maclaurin coefficient of `luneStarlikeExtremalFour`: $a_2(f_2) = \sqrt{2 / 7}$. -/
theorem taylorCoeffZero_luneStarlikeExtremalFour_two :
    Complex.taylorCoeffZero luneStarlikeExtremalFour 2 = ((Real.sqrt (2 / 7) : ℝ) : ℂ) :=
  luneStarlikeExtremalFour_taylor_two_three_four.1

/-- Third Maclaurin coefficient of `luneStarlikeExtremalFour`: $a_3(f_2) = 4 / 7$. -/
theorem taylorCoeffZero_luneStarlikeExtremalFour_three :
    Complex.taylorCoeffZero luneStarlikeExtremalFour 3 = 4 / 7 :=
  luneStarlikeExtremalFour_taylor_two_three_four.2.1

/-- Fourth Maclaurin coefficient of `luneStarlikeExtremalFour`:
$a_4(f_2) = \frac{10}{21} \sqrt{2 / 7}$. -/
theorem taylorCoeffZero_luneStarlikeExtremalFour_four :
    Complex.taylorCoeffZero luneStarlikeExtremalFour 4 =
      (10 / 21 : ℂ) * ((Real.sqrt (2 / 7) : ℝ) : ℂ) :=
  luneStarlikeExtremalFour_taylor_two_three_four.2.2

/-- Exact value of $\sigma_4(f_2)(0)$ for `luneStarlikeExtremalFour`:
equals $-16 \sqrt{2 / 7}$. -/
theorem schippersDeriv_four_luneStarlikeExtremalFour_zero :
    schippersDeriv 4 luneStarlikeExtremalFour 0 = -((16 * Real.sqrt (2 / 7) : ℝ) : ℂ) := by
  let t : ℂ := ((Real.sqrt (2 / 7) : ℝ) : ℂ)
  have ht_cube : t ^ 3 = (2 / 7 : ℂ) * t := by
    have ht_sq : t ^ 2 = 2 / 7 := by
      dsimp [t]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [pow_succ, ht_sq]
  rw [schippersDeriv_four_zero isLuneStarlike_luneStarlikeExtremalFour.isNormalizedAnalytic,
    taylorCoeffZero_luneStarlikeExtremalFour_two,
    taylorCoeffZero_luneStarlikeExtremalFour_three,
    taylorCoeffZero_luneStarlikeExtremalFour_four]
  change 24 * ((10 / 21 : ℂ) * t - 3 * t * (4 / 7) + 2 * t ^ 3) = _
  rw [ht_cube, Complex.ofReal_mul, Complex.ofReal_ofNat]
  dsimp [t]; ring

/-- Sharpness witness for $\sigma_4$ on $\mathcal{S}_{\leftmoon}^*$:
$\|\sigma_4(f_2)(0)\| = 16 \sqrt{2 / 7}$. -/
theorem norm_schippersDeriv_four_luneStarlikeExtremalFour_zero :
    ‖schippersDeriv 4 luneStarlikeExtremalFour 0‖ = 16 * Real.sqrt (2 / 7) := by
  rw [schippersDeriv_four_luneStarlikeExtremalFour_zero, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Absence of two-fold odd rotational symmetry for `luneStarlikeExtremalFour` on
`Metric.ball (0 : ℂ) 1` (since $a_2(f_2) = \sqrt{2 / 7} \neq 0$). -/
theorem not_odd_luneStarlikeExtremalFour :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        luneStarlikeExtremalFour (-z) = -luneStarlikeExtremalFour z := by
  intro hodd
  have heq : Set.EqOn (fun z ↦ (-1 : ℂ)⁻¹ * luneStarlikeExtremalFour ((-1 : ℂ) * z))
      luneStarlikeExtremalFour (Metric.ball 0 1) := by
    intro z hz
    dsimp only
    have h1 := hodd z hz
    have hneg : (-1 : ℂ) * z = -z := by ring
    rw [hneg, h1]; ring
  have hrot := taylorCoeffZero_comp_rot luneStarlikeExtremalFour (u := -1) (by norm_num)
    (n := 2) (by omega)
  rw [Complex.taylorCoeffZero_congr_ball heq 2] at hrot
  have ha2_zero : Complex.taylorCoeffZero luneStarlikeExtremalFour 2 = 0 := by
    linear_combination hrot / 2
  rw [taylorCoeffZero_luneStarlikeExtremalFour_two] at ha2_zero
  have hs_zero : Real.sqrt (2 / 7) = 0 := Complex.ofReal_eq_zero.mp ha2_zero
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 7)]

/-- Sharp bounds and extremal attainment for the third- and fourth-order Schippers functionals over
the lune-starlike class $\mathcal{S}_{\leftmoon}^*$. -/
theorem luneStarlike_schippersDeriv_sharp_bounds :
    (∀ f : ℂ → ℂ, IsLuneStarlike f →
      ‖schippersDeriv 3 f 0‖ ≤ 3 ∧ ‖schippersDeriv 4 f 0‖ ≤ 16 * Real.sqrt (2 / 7)) ∧
      (∃ f₁ : ℂ → ℂ, IsLuneStarlike f₁ ∧ ‖schippersDeriv 3 f₁ 0‖ = 3) ∧
      (∃ f₂ : ℂ → ℂ, IsLuneStarlike f₂ ∧ ‖schippersDeriv 4 f₂ 0‖ = 16 * Real.sqrt (2 / 7)) :=
  ⟨fun _ hf ↦ ⟨hf.norm_schippersDeriv_three_zero_le, hf.norm_schippersDeriv_four_zero_le⟩,
    ⟨luneStarlikeExtremalThree, isLuneStarlike_luneStarlikeExtremalThree,
      norm_schippersDeriv_three_luneStarlikeExtremalThree_zero⟩,
    ⟨luneStarlikeExtremalFour, isLuneStarlike_luneStarlikeExtremalFour,
      norm_schippersDeriv_four_luneStarlikeExtremalFour_zero⟩⟩

end LuneStarlikeBounds

/-! ### Section 3.2: Lune-convex class $\mathcal{C}_{\leftmoon}$ and sharp Schippers bounds -/

section LuneConvexBounds

private lemma taylorCoeffZero_luneConvex_of_schwarz {f ω : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {g : ℂ → ℂ} (hg_eq : g = fun z ↦ z * deriv f z)
    (hg : Complex.IsSchlicht g) (hω : Complex.IsSchwarzMap ω)
    (hsub : Set.EqOn (Complex.logDerivNormalized g) (luneDomFun ∘ ω) (Metric.ball 0 1)) :
    Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 / 2 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero ω 2 / 6 + Complex.taylorCoeffZero ω 1 ^ 2 / 4 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero ω 3 / 12 +
          (5 / 24 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          (5 / 48 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
  obtain ⟨hg2, hg3, hg4⟩ := taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun hg hω hsub
  rw [hg_eq, taylorCoeffZero_mul_deriv hf.differentiableOn 2] at hg2
  rw [hg_eq, taylorCoeffZero_mul_deriv hf.differentiableOn 3] at hg3
  rw [hg_eq, taylorCoeffZero_mul_deriv hf.differentiableOn 4] at hg4
  refine ⟨?_, ?_, ?_⟩
  · push_cast at hg2; linear_combination hg2 / 2
  · push_cast at hg3; linear_combination hg3 / 3
  · push_cast at hg4; linear_combination hg4 / 4

/-- Schwarz-coefficient parameterization of $a_2, a_3, a_4$ for every lune-convex function
$f \in \mathcal{C}_{\leftmoon}$: there exists $\omega \in \Omega$ such that
$a_2 = \omega_1 / 2$, $a_3 = \omega_2 / 6 + \omega_1^2 / 4$, and
$a_4 = \omega_3 / 12 + \frac{5}{24} \omega_1 \omega_2 + \frac{5}{48} \omega_1^3$. -/
theorem exists_schwarz_coeff_of_isLuneConvex {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero ω 1 / 2 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero ω 2 / 6 + Complex.taylorCoeffZero ω 1 ^ 2 / 4 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero ω 3 / 12 +
          (5 / 24 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          (5 / 48 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
  obtain ⟨hf_norm, hg⟩ := isLuneConvex_iff_isLuneStarlike_mul_deriv.mp hf
  obtain ⟨ω, hω, hsub⟩ := Complex.isSubordinate_iff.mp hg.isSubordinate
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_luneConvex_of_schwarz hf_norm rfl hg.isSchlicht hω hsub
  exact ⟨ω, hω, ha2, ha3, ha4⟩

/-- Carathéodory-coefficient parameterization of $a_2, a_3, a_4$ for every lune-convex function
$f \in \mathcal{C}_{\leftmoon}$: there exists $p \in \mathcal{P}$ such that
$a_2 = c_1 / 4$, $a_3 = c_2 / 12 + c_1^2 / 48$, and
$a_4 = c_3 / 24 + c_1 c_2 / 96 - c_1^3 / 384$. -/
theorem exists_caratheodory_coeff_of_isLuneConvex {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      Complex.taylorCoeffZero f 2 = Complex.taylorCoeffZero p 1 / 4 ∧
      Complex.taylorCoeffZero f 3 =
        Complex.taylorCoeffZero p 2 / 12 + Complex.taylorCoeffZero p 1 ^ 2 / 48 ∧
      Complex.taylorCoeffZero f 4 =
        Complex.taylorCoeffZero p 3 / 24 +
          Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 / 96 -
          Complex.taylorCoeffZero p 1 ^ 3 / 384 := by
  obtain ⟨hf_norm, hg⟩ := isLuneConvex_iff_isLuneStarlike_mul_deriv.mp hf
  obtain ⟨p, hp, hg2, hg3, hg4⟩ := exists_caratheodory_coeff_of_isLuneStarlike hg
  rw [taylorCoeffZero_mul_deriv hf_norm.differentiableOn 2] at hg2
  rw [taylorCoeffZero_mul_deriv hf_norm.differentiableOn 3] at hg3
  rw [taylorCoeffZero_mul_deriv hf_norm.differentiableOn 4] at hg4
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · push_cast at hg2; linear_combination hg2 / 2
  · push_cast at hg3; linear_combination hg3 / 3
  · push_cast at hg4; linear_combination hg4 / 4

/-- Second-coefficient bound for lune-convex functions: every $f \in \mathcal{C}_{\leftmoon}$
satisfies $\|a_2\| \le 1 / 2$. -/
theorem IsLuneConvex.norm_taylorCoeffZero_two_le {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ 1 / 2 := by
  obtain ⟨p, hp, ha2, _, _⟩ := exists_caratheodory_coeff_of_isLuneConvex hf
  have hc1 : ‖Complex.taylorCoeffZero p 1‖ ≤ 2 :=
    norm_taylorCoeffZero_le_two_of_isNormalizedCaratheodory hp (by omega)
  rw [ha2, norm_div, Complex.norm_ofNat]
  linarith

private lemma two_mul_one_sub_sq_choiKimSugawaMax_le_two {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) {s : ℝ} (hs : |s| = 1) :
    2 * (1 - x ^ 2) *
      choiKimSugawaMax (-x ^ 3 / (4 * (1 - x ^ 2))) (s * (x / 2)) (-x) ≤ 2 := by
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have h1x : 0 < 1 - x := by linarith
  let A : ℝ := -x ^ 3 / (4 * (1 - x ^ 2))
  let B : ℝ := s * (x / 2)
  let C : ℝ := -x
  have hA_neg : A < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hx0 3)) (by positivity)
  have hAC : 0 ≤ A * C := mul_nonneg_of_nonpos_of_nonpos hA_neg.le (by dsimp [C]; linarith)
  have habsA : |A| = x ^ 3 / (4 * (1 - x ^ 2)) := by
    rw [abs_of_neg hA_neg]; dsimp [A]; ring
  have habsB : |B| = x / 2 := by
    dsimp [B]; rw [abs_mul, hs, one_mul, abs_of_pos (by linarith)]
  have habsC : |C| = x := by dsimp [C]; rw [abs_neg, abs_of_pos hx0]
  have hB_sq : B ^ 2 = x ^ 2 / 4 := by
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
    dsimp [B]; rw [mul_pow, hs2]; ring
  by_cases hx45 : x < 4 / 5
  · have hcks := choiKimSugawaMax_eq_of_mul_nonneg_of_lt hAC
      (by rw [habsB, habsC]; linarith)
    have hval : 2 * (1 - x ^ 2) * choiKimSugawaMax A B C =
        2 - (15 / 8 : ℝ) * x ^ 2 + (5 / 8 : ℝ) * x ^ 3 := by
      rw [hcks, habsA, hB_sq, habsC]
      have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      field_simp [h1x2.ne', h1x.ne']; ring
    have hdec : 0 ≤ (15 / 8 : ℝ) * x ^ 2 - (5 / 8 : ℝ) * x ^ 3 := by
      have hrew : (15 / 8 : ℝ) * x ^ 2 - (5 / 8 : ℝ) * x ^ 3 =
          (5 / 8 : ℝ) * x ^ 2 * (3 - x) := by ring
      rw [hrew]; exact mul_nonneg (by positivity) (by linarith)
    dsimp only [A, B, C] at hval; linarith
  · have hcks := choiKimSugawaMax_eq_of_mul_nonneg_of_le hAC
      (by rw [habsB, habsC]; linarith)
    have hval : 2 * (1 - x ^ 2) * choiKimSugawaMax A B C =
        3 * x - (5 / 2 : ℝ) * x ^ 3 := by
      rw [hcks, habsA, habsB, habsC]
      field_simp [h1x2.ne']; ring
    have hx2_ge : 16 / 25 ≤ x ^ 2 := by nlinarith
    have hle2 : 3 * x - (5 / 2 : ℝ) * x ^ 3 ≤ 2 := by
      have hrew : 3 * x - (5 / 2 : ℝ) * x ^ 3 = x * (3 - (5 / 2 : ℝ) * x ^ 2) := by ring
      have hbr : 3 - (5 / 2 : ℝ) * x ^ 2 ≤ 7 / 5 := by linarith
      nlinarith
    dsimp only [A, B, C] at hval; linarith

private lemma norm_caratheodory_cubic_of_sign_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {s : ℝ} (hs : |s| = 1) :
    ‖1 * Complex.taylorCoeffZero p 3 +
        (-1 + (s : ℂ) / 4) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        ((3 - 2 * (s : ℂ)) / 16) * Complex.taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  obtain ⟨x, τ₂, τ₃, ⟨hx0, hx1⟩, hτ₂, hτ₃, hnorm_eq⟩ :=
    exists_real_tau_caratheodory_cubic hp 1 (-1 + (s : ℂ) / 4) ((3 - 2 * (s : ℂ)) / 16)
  rw [hnorm_eq]
  have halg :
      1 * (2 * (x : ℂ) ^ 3 + 4 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ -
            2 * ((1 - x ^ 2 : ℝ) : ℂ) * (x : ℂ) * τ₂ ^ 2 +
            2 * ((1 - x ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) +
        (-1 + (s : ℂ) / 4) * (2 * (x : ℂ)) *
          (2 * (x : ℂ) ^ 2 + 2 * ((1 - x ^ 2 : ℝ) : ℂ) * τ₂) +
        ((3 - 2 * (s : ℂ)) / 16) * (2 * (x : ℂ)) ^ 3 =
      -(1 / 2 : ℂ) * (x : ℂ) ^ 3 + 2 * ((1 - x ^ 2 : ℝ) : ℂ) *
        ((s : ℂ) * ((x : ℂ) / 2) * τ₂ - (x : ℂ) * τ₂ ^ 2 + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
    ring
  rw [halg]
  rcases hx0.eq_or_lt with rfl | hx_pos
  · have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
    have h0_simp : -(1 / 2 : ℂ) * ((0 : ℝ) : ℂ) ^ 3 + 2 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) *
        ((s : ℂ) * (((0 : ℝ) : ℂ) / 2) * τ₂ - ((0 : ℝ) : ℂ) * τ₂ ^ 2 +
          ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) =
        2 * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by push_cast; ring
    rw [h0_simp, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg h1τ₂]
    have hm : (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := mul_le_of_le_one_right h1τ₂ hτ₃
    nlinarith [sq_nonneg ‖τ₂‖]
  · rcases hx1.eq_or_lt with rfl | hx_lt
    · have h1_simp : -(1 / 2 : ℂ) * ((1 : ℝ) : ℂ) ^ 3 + 2 * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) *
          ((s : ℂ) * (((1 : ℝ) : ℂ) / 2) * τ₂ - ((1 : ℝ) : ℂ) * τ₂ ^ 2 +
            ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) = -(1 / 2 : ℂ) := by push_cast; ring
      rw [h1_simp]; norm_num
    · have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by nlinarith [norm_nonneg τ₂]
      let A : ℝ := -x ^ 3 / (4 * (1 - x ^ 2))
      let B : ℝ := s * (x / 2)
      let C : ℝ := -x
      have hinside : -(1 / 2 : ℂ) * (x : ℂ) ^ 3 + 2 * ((1 - x ^ 2 : ℝ) : ℂ) *
          ((s : ℂ) * ((x : ℂ) / 2) * τ₂ - (x : ℂ) * τ₂ ^ 2 + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) =
          ((2 * (1 - x ^ 2) : ℝ) : ℂ) *
            (((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) +
              ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
        have hr : 2 * (1 - x ^ 2) * A = -(1 / 2 : ℝ) * x ^ 3 := by
          dsimp [A]; field_simp [h1x2.ne']; ring
        have hc := congrArg Complex.ofReal hr
        push_cast at hc
        dsimp only [B, C]; push_cast; linear_combination -hc
      rw [hinside, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have ht1 := norm_add_le ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2)
        (((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1τ₂] at ht1
      have ht2 : (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ ≤ 1 - ‖τ₂‖ ^ 2 := mul_le_of_le_one_right h1τ₂ hτ₃
      have hobj := choiKimSugawaObj_le_choiKimSugawaMax (A := A) (B := B) (C := C) hτ₂
      rw [choiKimSugawaObj_apply] at hobj
      have hmul_le : 2 * (1 - x ^ 2) *
          ‖((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) + ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃‖ ≤
          2 * (1 - x ^ 2) * choiKimSugawaMax A B C :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hmul_le.trans (two_mul_one_sub_sq_choiKimSugawaMax_le_two hx_pos hx_lt hs)

/-- Sharp Carathéodory cubic bound
$\|c_3 - \frac{5}{4} c_1 c_2 + \frac{5}{16} c_1^3\| \le 2$ for every normalized Carathéodory
function $p \in \mathcal{P}$. -/
theorem norm_caratheodory_cubic_five_fourths_five_sixteenths_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ‖Complex.taylorCoeffZero p 3 -
        (5 / 4 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (5 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  have h := norm_caratheodory_cubic_of_sign_le hp (s := -1) (by norm_num)
  have heq : Complex.taylorCoeffZero p 3 -
      (5 / 4 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
      (5 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 =
    1 * Complex.taylorCoeffZero p 3 +
      (-1 + ((-1 : ℝ) : ℂ) / 4) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
      ((3 - 2 * ((-1 : ℝ) : ℂ)) / 16) * Complex.taylorCoeffZero p 1 ^ 3 := by push_cast; ring
  rwa [heq]

/-- Sharp Carathéodory cubic bound
$\|c_3 - \frac{3}{4} c_1 c_2 + \frac{1}{16} c_1^3\| \le 2$ for every normalized Carathéodory
function $p \in \mathcal{P}$. -/
theorem norm_caratheodory_cubic_three_fourths_one_sixteenth_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ‖Complex.taylorCoeffZero p 3 -
        (3 / 4 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (1 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3‖ ≤ 2 := by
  have h := norm_caratheodory_cubic_of_sign_le hp (s := 1) (by norm_num)
  have heq : Complex.taylorCoeffZero p 3 -
      (3 / 4 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
      (1 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 =
    1 * Complex.taylorCoeffZero p 3 +
      (-1 + ((1 : ℝ) : ℂ) / 4) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
      ((3 - 2 * ((1 : ℝ) : ℂ)) / 16) * Complex.taylorCoeffZero p 1 ^ 3 := by push_cast; ring
  rwa [heq]

private lemma taylorCoeffZero_luneConvexRealize {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    Complex.taylorCoeffZero (luneConvexRealize ω) 2 = Complex.taylorCoeffZero ω 1 / 2 ∧
      Complex.taylorCoeffZero (luneConvexRealize ω) 3 =
        Complex.taylorCoeffZero ω 2 / 6 + Complex.taylorCoeffZero ω 1 ^ 2 / 4 ∧
      Complex.taylorCoeffZero (luneConvexRealize ω) 4 =
        Complex.taylorCoeffZero ω 3 / 12 +
          (5 / 24 : ℂ) * Complex.taylorCoeffZero ω 1 * Complex.taylorCoeffZero ω 2 +
          (5 / 48 : ℂ) * Complex.taylorCoeffZero ω 1 ^ 3 := by
  have hf : IsLuneConvex (luneConvexRealize ω) := isLuneConvex_luneConvexRealize hω
  have heq_mul : Set.EqOn (fun z ↦ z * deriv (luneConvexRealize ω) z)
      (luneStarlikeRealize ω) (Metric.ball 0 1) := by
    intro z hz
    dsimp only
    rw [luneStarlikeRealize_def, deriv_luneConvexRealize hω hz]
  obtain ⟨hg2, hg3, hg4⟩ := taylorCoeffZero_of_logDerivNormalized_eq_luneDomFun
    (isLuneStarlike_luneStarlikeRealize hω).isSchlicht hω
    (fun _ hz ↦ logDerivNormalized_luneStarlikeRealize hω hz)
  rw [← Complex.taylorCoeffZero_congr_ball heq_mul 2,
    taylorCoeffZero_mul_deriv hf.isNormalizedAnalytic.differentiableOn 2] at hg2
  rw [← Complex.taylorCoeffZero_congr_ball heq_mul 3,
    taylorCoeffZero_mul_deriv hf.isNormalizedAnalytic.differentiableOn 3] at hg3
  rw [← Complex.taylorCoeffZero_congr_ball heq_mul 4,
    taylorCoeffZero_mul_deriv hf.isNormalizedAnalytic.differentiableOn 4] at hg4
  refine ⟨?_, ?_, ?_⟩
  · push_cast at hg2; linear_combination hg2 / 2
  · push_cast at hg3; linear_combination hg3 / 3
  · push_cast at hg4; linear_combination hg4 / 4

/-- Sharp upper bound on the third-order Schippers functional over $\mathcal{C}_{\leftmoon}$:
every $f \in \mathcal{C}_{\leftmoon}$ satisfies $\|\sigma_3(f)(0)\| \le 1$. -/
theorem IsLuneConvex.norm_schippersDeriv_three_zero_le {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ‖schippersDeriv 3 f 0‖ ≤ 1 := by
  obtain ⟨p, hp, ha2, ha3, _⟩ := exists_caratheodory_coeff_of_isLuneConvex hf
  have hsig : schippersDeriv 3 f 0 =
      (1 / 2 : ℂ) * (Complex.taylorCoeffZero p 2 -
        ((1 / 2 : ℝ) : ℂ) * Complex.taylorCoeffZero p 1 ^ 2) := by
    rw [schippersDeriv_three_zero hf.isNormalizedAnalytic, ha2, ha3]
    push_cast; ring
  have hfs := norm_caratheodory_feketeSzego_real_le hp (1 / 2)
  rw [maMindaFeketeBound_of_mem_Icc (by norm_num)] at hfs
  rw [hsig, norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]; linarith

/-- Extremal lune-convex function $f_3$ ($\omega(z) = z^2$), attaining $\|\sigma_3(f_3)(0)\| = 1$.
-/
noncomputable def luneConvexExtremalThree : ℂ → ℂ := luneConvexRealize (fun z ↦ z ^ 2)
/-- Definitional formula for `luneConvexExtremalThree`. -/
theorem luneConvexExtremalThree_def :
    luneConvexExtremalThree = luneConvexRealize (fun z ↦ z ^ 2) := by rfl
/-- `luneConvexExtremalThree` belongs to the lune-convex class $\mathcal{C}_{\leftmoon}$. -/
theorem isLuneConvex_luneConvexExtremalThree : IsLuneConvex luneConvexExtremalThree := by
  rw [luneConvexExtremalThree_def]
  exact isLuneConvex_luneConvexRealize (isSchwarzMap_pow (by omega))
/-- `luneConvexExtremalThree` maps `Metric.ball (0 : ℂ) 1` onto a real-convex domain. -/
theorem convex_image_luneConvexExtremalThree :
    Convex ℝ (luneConvexExtremalThree '' Metric.ball 0 1) :=
  isLuneConvex_luneConvexExtremalThree.convex_image_ball
/-- Second Maclaurin coefficient of `luneConvexExtremalThree`: $a_2(f_3) = 0$. -/
theorem taylorCoeffZero_luneConvexExtremalThree_two :
    Complex.taylorCoeffZero luneConvexExtremalThree 2 = 0 := by
  obtain ⟨ha2, _, _⟩ := taylorCoeffZero_luneConvexRealize (isSchwarzMap_pow (k := 2) (by omega))
  rw [luneConvexExtremalThree_def, ha2, taylorCoeffZero_sq.1]; norm_num
/-- Third Maclaurin coefficient of `luneConvexExtremalThree`: $a_3(f_3) = 1 / 6$. -/
theorem taylorCoeffZero_luneConvexExtremalThree_three :
    Complex.taylorCoeffZero luneConvexExtremalThree 3 = 1 / 6 := by
  obtain ⟨_, ha3, _⟩ := taylorCoeffZero_luneConvexRealize (isSchwarzMap_pow (k := 2) (by omega))
  rw [luneConvexExtremalThree_def, ha3, taylorCoeffZero_sq.1, taylorCoeffZero_sq.2.1]; ring
/-- Exact value of $\sigma_3(f_3)(0)$ for `luneConvexExtremalThree`: equals `1`. -/
theorem schippersDeriv_three_luneConvexExtremalThree_zero :
    schippersDeriv 3 luneConvexExtremalThree 0 = 1 := by
  rw [schippersDeriv_three_zero isLuneConvex_luneConvexExtremalThree.isNormalizedAnalytic,
    taylorCoeffZero_luneConvexExtremalThree_two, taylorCoeffZero_luneConvexExtremalThree_three]
  ring
/-- Sharpness witness for $\sigma_3$ on $\mathcal{C}_{\leftmoon}$: $\|\sigma_3(f_3)(0)\| = 1$. -/
theorem norm_schippersDeriv_three_luneConvexExtremalThree_zero :
    ‖schippersDeriv 3 luneConvexExtremalThree 0‖ = 1 := by
  rw [schippersDeriv_three_luneConvexExtremalThree_zero]; norm_num
/-- Two-fold odd symmetry of `luneConvexExtremalThree` on `Metric.ball (0 : ℂ) 1`. -/
theorem luneConvexExtremalThree_neg {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneConvexExtremalThree (-z) = -luneConvexExtremalThree z := by
  have h := luneConvexRealize_mul_of_invariant (isSchwarzMap_pow (k := 2) (by omega))
    (u := -1) (by norm_num) (fun w _ ↦ by ring) hz
  rw [luneConvexExtremalThree_def]; simpa using h

/-- Sharp upper bound on the fourth-order Schippers functional over $\mathcal{C}_{\leftmoon}$:
every $f \in \mathcal{C}_{\leftmoon}$ satisfies $\|\sigma_4(f)(0)\| \le 2$. -/
theorem IsLuneConvex.norm_schippersDeriv_four_zero_le {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ‖schippersDeriv 4 f 0‖ ≤ 2 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_isLuneConvex hf
  have hsig : schippersDeriv 4 f 0 =
      Complex.taylorCoeffZero p 3 -
        (5 / 4 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (5 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3 := by
    rw [schippersDeriv_four_zero hf.isNormalizedAnalytic, ha2, ha3, ha4]; ring
  rw [hsig]; exact norm_caratheodory_cubic_five_fourths_five_sixteenths_le hp

/-- Extremal lune-convex function $f_4$ ($\omega(z) = z^3$), attaining $\|\sigma_4(f_4)(0)\| = 2$.
-/
noncomputable def luneConvexExtremalFour : ℂ → ℂ := luneConvexRealize (fun z ↦ z ^ 3)
/-- Definitional formula for `luneConvexExtremalFour`. -/
theorem luneConvexExtremalFour_def :
    luneConvexExtremalFour = luneConvexRealize (fun z ↦ z ^ 3) := by rfl
/-- `luneConvexExtremalFour` belongs to the lune-convex class $\mathcal{C}_{\leftmoon}$. -/
theorem isLuneConvex_luneConvexExtremalFour : IsLuneConvex luneConvexExtremalFour := by
  rw [luneConvexExtremalFour_def]
  exact isLuneConvex_luneConvexRealize (isSchwarzMap_pow (by omega))
/-- `luneConvexExtremalFour` maps `Metric.ball (0 : ℂ) 1` onto a real-convex domain. -/
theorem convex_image_luneConvexExtremalFour :
    Convex ℝ (luneConvexExtremalFour '' Metric.ball 0 1) :=
  isLuneConvex_luneConvexExtremalFour.convex_image_ball
/-- Second Maclaurin coefficient of `luneConvexExtremalFour`: $a_2(f_4) = 0$. -/
theorem taylorCoeffZero_luneConvexExtremalFour_two :
    Complex.taylorCoeffZero luneConvexExtremalFour 2 = 0 := by
  obtain ⟨ha2, _, _⟩ := taylorCoeffZero_luneConvexRealize (isSchwarzMap_pow (k := 3) (by omega))
  rw [luneConvexExtremalFour_def, ha2, taylorCoeffZero_cube.1]; norm_num
/-- Third Maclaurin coefficient of `luneConvexExtremalFour`: $a_3(f_4) = 0$. -/
theorem taylorCoeffZero_luneConvexExtremalFour_three :
    Complex.taylorCoeffZero luneConvexExtremalFour 3 = 0 := by
  obtain ⟨_, ha3, _⟩ := taylorCoeffZero_luneConvexRealize (isSchwarzMap_pow (k := 3) (by omega))
  rw [luneConvexExtremalFour_def, ha3, taylorCoeffZero_cube.1, taylorCoeffZero_cube.2.1]; norm_num
/-- Fourth Maclaurin coefficient of `luneConvexExtremalFour`: $a_4(f_4) = 1 / 12$. -/
theorem taylorCoeffZero_luneConvexExtremalFour_four :
    Complex.taylorCoeffZero luneConvexExtremalFour 4 = 1 / 12 := by
  obtain ⟨_, _, ha4⟩ := taylorCoeffZero_luneConvexRealize (isSchwarzMap_pow (k := 3) (by omega))
  rw [luneConvexExtremalFour_def, ha4, taylorCoeffZero_cube.1, taylorCoeffZero_cube.2.1,
    taylorCoeffZero_cube.2.2]; ring
/-- Exact value of $\sigma_4(f_4)(0)$ for `luneConvexExtremalFour`: equals `2`. -/
theorem schippersDeriv_four_luneConvexExtremalFour_zero :
    schippersDeriv 4 luneConvexExtremalFour 0 = 2 := by
  rw [schippersDeriv_four_zero isLuneConvex_luneConvexExtremalFour.isNormalizedAnalytic,
    taylorCoeffZero_luneConvexExtremalFour_two, taylorCoeffZero_luneConvexExtremalFour_three,
    taylorCoeffZero_luneConvexExtremalFour_four]
  ring
/-- Sharpness witness for $\sigma_4$ on $\mathcal{C}_{\leftmoon}$: $\|\sigma_4(f_4)(0)\| = 2$. -/
theorem norm_schippersDeriv_four_luneConvexExtremalFour_zero :
    ‖schippersDeriv 4 luneConvexExtremalFour 0‖ = 2 := by
  rw [schippersDeriv_four_luneConvexExtremalFour_zero]; norm_num
/-- Three-fold rotational covariance of `luneConvexExtremalFour` on `Metric.ball (0 : ℂ) 1`:
whenever $u^3 = 1$, $f_4(u z) = u f_4(z)$. -/
theorem luneConvexExtremalFour_mul_of_cube_eq_one {u z : ℂ} (hu : u ^ 3 = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    luneConvexExtremalFour (u * z) = u * luneConvexExtremalFour z := by
  have hu_norm : ‖u‖ = 1 := by
    have hp3 : ‖u‖ ^ 3 = 1 := by rw [← norm_pow, hu, norm_one]
    have hfac : (‖u‖ - 1) * (‖u‖ ^ 2 + ‖u‖ + 1) = 0 := by linarith
    have hpos : 0 < ‖u‖ ^ 2 + ‖u‖ + 1 := by positivity
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
  rw [luneConvexExtremalFour_def]
  exact luneConvexRealize_mul_of_invariant (isSchwarzMap_pow (k := 3) (by omega)) hu_norm
    (fun w _ ↦ by rw [mul_pow, hu, one_mul]) hz

/-- Sharp bounds and extremal attainment for the third- and fourth-order Schippers functionals over
the lune-convex class $\mathcal{C}_{\leftmoon}$. -/
theorem luneConvex_schippersDeriv_sharp_bounds :
    (∀ f : ℂ → ℂ, IsLuneConvex f →
      ‖schippersDeriv 3 f 0‖ ≤ 1 ∧ ‖schippersDeriv 4 f 0‖ ≤ 2) ∧
      (∃ f₃ : ℂ → ℂ, IsLuneConvex f₃ ∧ ‖schippersDeriv 3 f₃ 0‖ = 1) ∧
      (∃ f₄ : ℂ → ℂ, IsLuneConvex f₄ ∧ ‖schippersDeriv 4 f₄ 0‖ = 2) :=
  ⟨fun _ hf ↦ ⟨hf.norm_schippersDeriv_three_zero_le, hf.norm_schippersDeriv_four_zero_le⟩,
    ⟨luneConvexExtremalThree, isLuneConvex_luneConvexExtremalThree,
      norm_schippersDeriv_three_luneConvexExtremalThree_zero⟩,
    ⟨luneConvexExtremalFour, isLuneConvex_luneConvexExtremalFour,
      norm_schippersDeriv_four_luneConvexExtremalFour_zero⟩⟩

end LuneConvexBounds

end Papers.arxiv_2608_06667
