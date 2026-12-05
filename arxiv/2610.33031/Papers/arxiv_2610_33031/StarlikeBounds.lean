module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Abhijit Banerjee, Shantanu
   Panja, Debabrata Pramanik, "Estimates for a Parameterized Hankel Functional of Starlike
   Mappings of Order $\alpha$ and Quasi-Convex Mappings of Type $B$ in Complex Banach Spaces",
   arXiv:2610.33031, https://arxiv.org/abs/2610.33031. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2610_33031.Defs

import Papers.arxiv_2610_33031.CaratheodoryRepr

/-!
# Parameterized Hankel Functional Bounds for Starlike Mappings of Order $\alpha$

Sharp estimates, extremal witnesses, and statement-discrepancy counterexamples in Lean with
standard axioms for the parameterized second Hankel functional of starlike mappings of order
$\alpha \in [0, 1)$ on the open unit disk $\mathbb{U}$, the open unit ball $\mathbb{B}$ of an
arbitrary complex Banach space $X$, the infinite-dimensional Hilbert sequence space
$\ell^2(\mathbb{N}, \mathbb{C})$, and the unit polydisk
$\mathbb{U}^n = (\mathbb{C}^n, \|\cdot\|_\infty)$.

## Main declarations

- `Papers.arxiv_2610_33031.starlikeHankelBound`,
  `Papers.arxiv_2610_33031.starlikeHankelBound_nonneg`,
  `Papers.arxiv_2610_33031.strictAntiOn_starlikeHankelBound_left`,
  `Papers.arxiv_2610_33031.strictAnti_starlikeHankelBound_right`:
  the upper-bound surface $B(\alpha, \mu) = (1 - \alpha)^2 (9 - 8\mu)$, its monotonicity in
  $\alpha$ and $\mu$, and benchmark evaluations at $\alpha = 0$ across $\mu \in \{0, \frac14,
  \frac12, \frac34, 1\}$.
- `Papers.arxiv_2610_33031.norm_banachHankel22_starlike_smul_id_le`,
  `Papers.arxiv_2610_33031.norm_banachHankel22_one_starlike_smul_id_le`:
  sharp Banach-space parameterized Hankel functional bound $(1 - \alpha)^2 (9 - 8\mu)$ and its
  $\mu = 1$ specialization $(1 - \alpha)^2$ for starlike mappings $F(w) = f(w) w$ of order
  $\alpha$ on any complex Banach space.
- `Papers.arxiv_2610_33031.starlikeExtremal1D`,
  `Papers.arxiv_2610_33031.isStarlikeOfOrder_starlikeExtremal1D`,
  `Papers.arxiv_2610_33031.norm_paramHankel22_starlike_le`,
  `Papers.arxiv_2610_33031.norm_hankel22_starlike_le`,
  `Papers.arxiv_2610_33031.norm_hankel22_starlikeExtremal1D`:
  the one-dimensional extremal starlike function $z (1 - z^2)^{-(1 - \alpha)}$, one-dimensional
  reduction of the parameterized bound, and the classical sharp bound
  $|H_{2,2}(F)| \le (1-\alpha)^2$.
- `Papers.arxiv_2610_33031.banach_starlike_hankel22_one_sharp`,
  `Papers.arxiv_2610_33031.exists_starlike_banachHankel22_one_sharp`,
  `Papers.arxiv_2610_33031.lp_two_starlike_banachHankel22_one_sharp`:
  sharpness of the $\mu = 1$ bound on arbitrary nontrivial complex Banach spaces via radial lifts
  and an explicit infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℂ) 2`.
- `Papers.arxiv_2610_33031.not_forall_polydiskHankelVec_starlike_pow_six`,
  `Papers.arxiv_2610_33031.exists_polydisk_two_starlike_gt_pow_six`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_starlike_smul_id_le`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_starlike_smul_id_le_on_ball`,
  `Papers.arxiv_2610_33031.norm_polydiskHankelVec_one_starlike_smul_id_le`,
  `Papers.arxiv_2610_33031.polydisk_starlike_hankelVec_one_sharp`:
  counterexamples to the $\|z\|_\infty^6$ exponent on $\mathbb{U}^n$, the sharp repaired
  $\|z\|_\infty^5$ estimates (plus the unscaled bound on $\mathbb{U}^n$), and sharpness for every
  coordinate index on $\mathbb{U}^n$.

## Source correspondence

In `Majumder+Banerjee+Panja+Pramanik_5__1_.tex`
(`arXiv:2610.33031v1`):

- Theorem A (`\label{TA1}`, lines 140–149), Figure 1, and
  Remark 2.1 (lines 609–610): `starlikeExtremal1D`, `starlikeExtremal1D_def`,
  `starlikeExtremal1D_apply`, `starlikeExtremal1D_zero`, `isStarlikeOfOrder_starlikeExtremal1D`,
  `isStarlikeOfOrderBall_starlikeExtremal1D`, `taylorCoeffZero_starlikeExtremal1D_two`,
  `taylorCoeffZero_starlikeExtremal1D_three`, `taylorCoeffZero_starlikeExtremal1D_four`,
  `paramHankel22_starlikeExtremal1D`, `norm_paramHankel22_starlikeExtremal1D`,
  `hankel22_starlikeExtremal1D`, `norm_hankel22_starlikeExtremal1D`,
  `norm_paramHankel22_starlike_le`, `norm_hankel22_starlike_le`.
- Figures 2, 3, and 4 (`\label{fig:dimension_invariance}`, lines 269–300, 335–413, 508–608):
  `starlikeHankelBound`, `starlikeHankelBound_def`, `starlikeHankelBound_apply`,
  `starlikeHankelBound_nonneg`, `starlikeHankelBound_pos`, `antitoneOn_starlikeHankelBound_left`,
  `strictAntiOn_starlikeHankelBound_left`, `antitone_starlikeHankelBound_right`,
  `antitoneOn_starlikeHankelBound_right`, `strictAnti_starlikeHankelBound_right`,
  `strictAntiOn_starlikeHankelBound_right`, `starlikeHankelBound_one_right`,
  `starlikeHankelBound_one_left`, `starlikeHankelBound_zero_left`,
  `starlikeHankelBound_zero_zero`, `starlikeHankelBound_zero_quarter`,
  `starlikeHankelBound_zero_half`, `starlikeHankelBound_zero_three_quarters`,
  `starlikeHankelBound_zero_one`.
- Theorem 2.1 (`\label{Th-21}`, lines 330–334, 630–795):
  `norm_banachHankel22_starlike_smul_id_le`.
- Corollary 2.1 and sharpness (`\label{Cr-21}`, lines 418–464):
  `norm_banachHankel22_one_starlike_smul_id_le`,
  `norm_banachHankel22_radialLift_starlikeExtremal1D`, `banach_starlike_hankel22_one_sharp`,
  `exists_starlike_banachHankel22_one_sharp`, `lp_two_starlike_banachHankel22_one_sharp`.
- Theorem 2.2 (`\label{Th-22}`, lines 465–472, 798–931) and Corollary 2.2 (`\label{Cr-22}`,
  lines 475–506):
  `polydiskHankelVec_smul_id_eq_banachHankel22`, `norm_polydiskHankelVec_smul_id_eq`,
  `norm_polydiskHankelVec_banach_starlike_smul_id_le`,
  `not_forall_polydiskHankelVec_starlike_pow_six`, `exists_polydisk_two_starlike_gt_pow_six`,
  `norm_polydiskHankelVec_starlike_smul_id_le`,
  `norm_polydiskHankelVec_starlike_smul_id_le_on_ball`,
  `norm_polydiskHankelVec_one_starlike_smul_id_le`, `polydisk_starlike_hankelVec_one_sharp`.

## Formalization Notes

In `arXiv:2610.33031v1`, Theorem 2.2 (`\label{Th-22}`, lines 468–469 and 928–929) and Corollary 2.2
(`\label{Cr-22}`, lines 478–479 and 503–504) state a scaling factor of $\|z\|_\infty^6$ on the
right-hand side, whereas the vector-valued functional
$$\frac{1}{3!} D^3 F(0)\!\left(z^2, \frac{D^3 F(0)(z^3)}{3!}\right)
  - \mu \frac{1}{4!} D^4 F(0)\!\left(z^3, \frac{D^2 F(0)(z^2)}{2!}\right)$$
is homogeneous of degree $2 + 3 = 3 + 2 = 5$ in $z$. On the paper's extremal mapping
$F(w) = (w_1 (1 - w_1^2)^{-(1-\alpha)}, \dots, w_n (1 - w_1^2)^{-(1-\alpha)})$ at $\alpha = 0$,
$\mu = 1$, and $z = (1/2, 0, \dots, 0) \in \mathbb{U}^n$, the vector functional has $\ell^\infty$
norm $1/32 = \|z\|_\infty^5 > 1/64 = \|z\|_\infty^6$
(`not_forall_polydiskHankelVec_starlike_pow_six`, `exists_polydisk_two_starlike_gt_pow_six`). The
sharp repaired homogeneity exponent is $\|z\|_\infty^5$
(`norm_polydiskHankelVec_starlike_smul_id_le`, `norm_polydiskHankelVec_one_starlike_smul_id_le`,
`polydisk_starlike_hankelVec_one_sharp`), while the intermediate unscaled bound on $\mathbb{U}^n$
at line 923 holds as stated (`norm_polydiskHankelVec_starlike_smul_id_le_on_ball`).
-/

public section

open Filter Function Metric Set
open scoped BigOperators ContDiff ENNReal Topology

namespace Papers.arxiv_2610_33031

/-! ### Part 1: Parameter-bound surface $B(\alpha, \mu) = (1 - \alpha)^2 (9 - 8\mu)$ -/

section ParameterBound

/-- The upper-bound surface $B(\alpha, \mu) = (1 - \alpha)^2 (9 - 8\mu)$ governing the
parameterized second Hankel functional on starlike mappings of order $\alpha$. -/
def starlikeHankelBound (α μ : ℝ) : ℝ := (1 - α) ^ 2 * (9 - 8 * μ)

/-- Definitional formula for `starlikeHankelBound`. -/
theorem starlikeHankelBound_def :
    starlikeHankelBound = fun α μ : ℝ ↦ (1 - α) ^ 2 * (9 - 8 * μ) := by rfl

/-- Pointwise evaluation formula for `starlikeHankelBound`. -/
@[simp, grind =]
theorem starlikeHankelBound_apply (α μ : ℝ) :
    starlikeHankelBound α μ = (1 - α) ^ 2 * (9 - 8 * μ) := by rfl

/-- For every `α : ℝ` and `μ ≤ 1` (in particular `μ ≤ 9 / 8`), `starlikeHankelBound α μ` is
nonnegative. -/
theorem starlikeHankelBound_nonneg {α μ : ℝ} (hμ : μ ≤ 1) : 0 ≤ starlikeHankelBound α μ := by
  rw [starlikeHankelBound_apply]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- For `α < 1` and `μ ≤ 1`, `starlikeHankelBound α μ` is strictly positive. -/
theorem starlikeHankelBound_pos {α μ : ℝ} (hα : α < 1) (hμ : μ ≤ 1) :
    0 < starlikeHankelBound α μ := by
  rw [starlikeHankelBound_apply]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr hα)) (by linarith)

/-- Quadratic monotone decrease in `α` on `[0, 1]` whenever `μ ≤ 1`. -/
theorem antitoneOn_starlikeHankelBound_left {μ : ℝ} (hμ : μ ≤ 1) :
    AntitoneOn (fun α ↦ starlikeHankelBound α μ) (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  simp only [starlikeHankelBound_apply]
  have hsq : (1 - α₂) ^ 2 ≤ (1 - α₁) ^ 2 := by nlinarith [hα₁.2, hα₂.2]
  exact mul_le_mul_of_nonneg_right hsq (by linarith)

/-- Strict quadratic decrease in `α` on `[0, 1]` whenever `μ ≤ 1`. -/
theorem strictAntiOn_starlikeHankelBound_left {μ : ℝ} (hμ : μ ≤ 1) :
    StrictAntiOn (fun α ↦ starlikeHankelBound α μ) (Set.Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  simp only [starlikeHankelBound_apply]
  have hsq : (1 - α₂) ^ 2 < (1 - α₁) ^ 2 := by nlinarith [hα₁.2, hα₂.2]
  exact mul_lt_mul_of_pos_right hsq (by linarith)

/-- Linear monotone decrease in `μ` on all of `ℝ` for every `α : ℝ`. -/
theorem antitone_starlikeHankelBound_right (α : ℝ) : Antitone (starlikeHankelBound α) := by
  intro μ₁ μ₂ hle
  simp only [starlikeHankelBound_apply]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Linear monotone decrease in `μ` restricted to `[0, 1]` for every `α : ℝ`. -/
theorem antitoneOn_starlikeHankelBound_right (α : ℝ) :
    AntitoneOn (starlikeHankelBound α) (Set.Icc 0 1) :=
  (antitone_starlikeHankelBound_right α).antitoneOn _

/-- Strict linear decrease in `μ` on all of `ℝ` whenever `α < 1`. -/
theorem strictAnti_starlikeHankelBound_right {α : ℝ} (hα : α < 1) :
    StrictAnti (starlikeHankelBound α) := by
  intro μ₁ μ₂ hlt
  simp only [starlikeHankelBound_apply]
  exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos (sub_pos.mpr hα))

/-- Strict linear decrease in `μ` on `[0, 1]` whenever `α < 1`. -/
theorem strictAntiOn_starlikeHankelBound_right {α : ℝ} (hα : α < 1) :
    StrictAntiOn (starlikeHankelBound α) (Set.Icc 0 1) :=
  (strictAnti_starlikeHankelBound_right hα).strictAntiOn _

/-- At `μ = 1`, `starlikeHankelBound α 1` reduces to the dimension-independent constant
`(1 - α) ^ 2`. -/
theorem starlikeHankelBound_one_right (α : ℝ) : starlikeHankelBound α 1 = (1 - α) ^ 2 := by
  rw [starlikeHankelBound_apply]; ring

/-- At the upper endpoint `α = 1`, `starlikeHankelBound 1 μ` vanishes identically. -/
theorem starlikeHankelBound_one_left (μ : ℝ) : starlikeHankelBound 1 μ = 0 := by
  rw [starlikeHankelBound_apply]; ring

/-- At `α = 0`, `starlikeHankelBound 0 μ` reduces to `9 - 8 * μ`. -/
theorem starlikeHankelBound_zero_left (μ : ℝ) : starlikeHankelBound 0 μ = 9 - 8 * μ := by
  rw [starlikeHankelBound_apply]; ring

/-- Benchmark value `starlikeHankelBound 0 0 = 9` at `α = 0` and `μ = 0`. -/
theorem starlikeHankelBound_zero_zero : starlikeHankelBound 0 0 = 9 := by
  rw [starlikeHankelBound_apply]; norm_num

/-- Benchmark value `starlikeHankelBound 0 (1 / 4) = 7` at `α = 0` and `μ = 1 / 4`. -/
theorem starlikeHankelBound_zero_quarter : starlikeHankelBound 0 (1 / 4) = 7 := by
  rw [starlikeHankelBound_apply]; norm_num

/-- Benchmark value `starlikeHankelBound 0 (1 / 2) = 5` at `α = 0` and `μ = 1 / 2`. -/
theorem starlikeHankelBound_zero_half : starlikeHankelBound 0 (1 / 2) = 5 := by
  rw [starlikeHankelBound_apply]; norm_num

/-- Benchmark value `starlikeHankelBound 0 (3 / 4) = 3` at `α = 0` and `μ = 3 / 4`. -/
theorem starlikeHankelBound_zero_three_quarters : starlikeHankelBound 0 (3 / 4) = 3 := by
  rw [starlikeHankelBound_apply]; norm_num

/-- Benchmark value `starlikeHankelBound 0 1 = 1` at `α = 0` and `μ = 1`. -/
theorem starlikeHankelBound_zero_one : starlikeHankelBound 0 1 = 1 := by
  rw [starlikeHankelBound_apply]; norm_num

end ParameterBound

/-! ### Part 2: Parameterized Hankel bounds on general complex Banach spaces -/

section BanachSpaceBounds

private lemma hasDerivAt_iteratedDeriv_two_on_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f ζ) ζ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three_on_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f ζ) ζ := by
  have hfn : iteratedDeriv 2 f = deriv (deriv f) := funext fun _ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfn, iteratedDeriv_succ, hfn]
  exact (((hf.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt

private lemma starlike_ode_deriv_one_two_three {α : ℝ} {φ h : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1)) (hφ0 : φ 0 = 1)
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)) (hh0 : h 0 = 1)
    (hode : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ((α : ℂ) + ((1 - α : ℝ) : ℂ) * h ζ) * φ ζ = φ ζ + ζ * deriv φ ζ) :
    let β : ℂ := ((1 - α : ℝ) : ℂ)
    let h₁ : ℂ := Complex.taylorCoeffZero h 1
    let h₂ : ℂ := Complex.taylorCoeffZero h 2
    let h₃ : ℂ := Complex.taylorCoeffZero h 3
    deriv φ 0 = β * h₁ ∧
      iteratedDeriv 2 φ 0 / 2 = (β * h₂ + β ^ 2 * h₁ ^ 2) / 2 ∧
      iteratedDeriv 3 φ 0 / 6 = (2 * β * h₃ + 3 * β ^ 2 * h₁ * h₂ + β ^ 3 * h₁ ^ 3) / 6 := by
  intro β h₁ h₂ h₃
  let G : ℂ → ℂ := fun ζ ↦ (α : ℂ) + β * h ζ
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hG0 : G 0 = 1 := by
    dsimp only [G, β]; rw [hh0]; push_cast; ring
  have hG_d1 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G (β * deriv h ζ) ζ := fun ζ hζ ↦
    ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt.const_mul β).const_add
      (α : ℂ)
  have hG_d2 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ β * deriv h w) (β * iteratedDeriv 2 h ζ) ζ := fun ζ hζ ↦
    (hasDerivAt_iteratedDeriv_two_on_ball hh hζ).const_mul β
  have hG_d3 : HasDerivAt (fun w ↦ β * iteratedDeriv 2 h w) (β * iteratedDeriv 3 h 0) 0 :=
    (hasDerivAt_iteratedDeriv_three_on_ball hh h0_mem).const_mul β
  have hev0 : (fun ζ ↦ G ζ * φ ζ) =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ φ ζ + ζ * deriv φ ζ :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0_mem) hode
  have hev1 : (fun ζ ↦ (β * deriv h ζ) * φ ζ + G ζ * deriv φ ζ) =ᶠ[𝓝 (0 : ℂ)]
      fun ζ ↦ 2 * deriv φ ζ + ζ * iteratedDeriv 2 φ ζ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem, hev0.eventuallyEq_nhds] with ζ hζ heq
    have hφ1 := (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hφ2 := hasDerivAt_iteratedDeriv_two_on_ball hφ hζ
    have hL := ((hG_d1 ζ hζ).fun_mul hφ1).deriv
    have hR := (hφ1.fun_add ((hasDerivAt_id' ζ).fun_mul hφ2)).deriv
    linear_combination hL.symm.trans (heq.deriv_eq.trans hR)
  have hev2 : (fun ζ ↦ (β * iteratedDeriv 2 h ζ) * φ ζ + 2 * (β * deriv h ζ) * deriv φ ζ +
        G ζ * iteratedDeriv 2 φ ζ) =ᶠ[𝓝 (0 : ℂ)]
      fun ζ ↦ 3 * iteratedDeriv 2 φ ζ + ζ * iteratedDeriv 3 φ ζ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem, hev1.eventuallyEq_nhds] with ζ hζ heq
    have hφ1 := (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hφ2 := hasDerivAt_iteratedDeriv_two_on_ball hφ hζ
    have hφ3 := hasDerivAt_iteratedDeriv_three_on_ball hφ hζ
    have hL := (((hG_d2 ζ hζ).fun_mul hφ1).fun_add ((hG_d1 ζ hζ).fun_mul hφ2)).deriv
    have hR := ((hφ2.const_mul 2).fun_add ((hasDerivAt_id' ζ).fun_mul hφ3)).deriv
    linear_combination hL.symm.trans (heq.deriv_eq.trans hR)
  have hh₁_eq : deriv h 0 = h₁ := (Complex.taylorCoeffZero_one h).symm
  have hh₂_eq : iteratedDeriv 2 h 0 = 2 * h₂ := by
    have h2 := Complex.taylorCoeffZero_two h
    change h₂ = iteratedDeriv 2 h 0 / 2 at h2
    linear_combination -2 * h2
  have hh₃_eq : iteratedDeriv 3 h 0 = 6 * h₃ := by
    have h3 := Complex.taylorCoeffZero_three h
    change h₃ = iteratedDeriv 3 h 0 / 6 at h3
    linear_combination -6 * h3
  have hd1_φ : deriv φ 0 = β * h₁ := by
    have h0 := hev1.self_of_nhds
    simp only [hφ0, hG0, hh₁_eq, mul_one, one_mul, zero_mul, add_zero] at h0
    linear_combination -h0
  have hd2_φ : iteratedDeriv 2 φ 0 = β * h₂ + β ^ 2 * h₁ ^ 2 := by
    have h0 := hev2.self_of_nhds
    simp only [hφ0, hG0, hh₁_eq, hh₂_eq, hd1_φ, mul_one, one_mul, zero_mul, add_zero] at h0
    linear_combination -h0 / 2
  have hd3_φ : iteratedDeriv 3 φ 0 / 6 = (2 * β * h₃ + 3 * β ^ 2 * h₁ * h₂ + β ^ 3 * h₁ ^ 3) / 6 :=
    by
    have hφ1_0 := (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hφ2_0 := hasDerivAt_iteratedDeriv_two_on_ball hφ h0_mem
    have hφ3_0 := hasDerivAt_iteratedDeriv_three_on_ball hφ h0_mem
    have hφ4_0 : DifferentiableAt ℂ (iteratedDeriv 3 φ) 0 := by
      have hfn : iteratedDeriv 3 φ = deriv (deriv (deriv φ)) := funext fun _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      rw [hfn]
      exact (((hφ.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball).deriv
        Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hL := (((hG_d3.fun_mul hφ1_0).fun_add
      (((hG_d2 0 h0_mem).const_mul 2).fun_mul hφ2_0)).fun_add
      ((hG_d1 0 h0_mem).fun_mul hφ3_0)).deriv
    have hR := ((hφ3_0.const_mul 3).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hφ4_0.hasDerivAt))
      |>.deriv
    have hEq := hL.symm.trans (hev2.deriv_eq.trans hR)
    simp only [hφ0, hG0, hh₁_eq, hh₂_eq, hh₃_eq, hd1_φ, hd2_φ, mul_one, one_mul, zero_mul,
      add_zero] at hEq
    linear_combination -hEq / 18
  exact ⟨hd1_φ, by rw [hd2_φ], hd3_φ⟩

/-- **Sharp Banach-space parameterized second Hankel functional bound for starlike mappings of
order $\alpha$.** Let $X$ be a complex Banach space, $\alpha \in [0, 1)$, $\mu \in [0, 1]$, and
$f : X \to \mathbb{C}$ complex differentiable on the open unit ball $\mathbb{B}$ with $f(0) = 1$
such that $F(w) = f(w) w$ is starlike of order $\alpha$ on $\mathbb{B}$. Then for every $z \in X$
and every support functional $l \in T(z)$,
$$\|H_{2,2}^\mu(F; z, l)\| \le (1 - \alpha)^2 (9 - 8\mu).$$ -/
theorem norm_banachHankel22_starlike_smul_id_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsStarlikeOfOrderBall α (fun w : X ↦ f w • w))
    (z : X) {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    ‖banachHankel22 μ (fun w : X ↦ f w • w) z l‖ ≤ (1 - α) ^ 2 * (9 - 8 * μ) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [banachHankel22_zero_vec, norm_zero]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let z₀ : X := (‖z‖ : ℂ)⁻¹ • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      simp [z₀, norm_smul, Complex.norm_real, inv_mul_cancel₀ hz_pos.ne']
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_norm
    have hζ_mem : ∀ {ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) 1 → ζ • z₀ ∈ Metric.ball (0 : X) 1 :=
      fun {ζ} hζ ↦ by
        rw [mem_ball_zero_iff] at hζ ⊢
        rwa [norm_smul, hz₀_norm, mul_one]
    let φ : ℂ → ℂ := fun ζ ↦ f (ζ • z₀)
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      hf.comp (differentiable_id.smul_const z₀).differentiableOn fun _ hζ ↦ hζ_mem hζ
    have hφ0 : φ 0 = 1 := by simp [φ, hf0]
    have hφ_deriv : ∀ {ζ : ℂ}, ζ ∈ Metric.ball (0 : ℂ) 1 →
        ζ * deriv φ ζ = fderiv ℂ f (ζ • z₀) (ζ • z₀) := fun {ζ} hζ ↦ by
      have hf_at := hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hζ_mem hζ))
      have hsmul : HasDerivAt (fun w : ℂ ↦ w • z₀) z₀ ζ :=
        ((hasDerivAt_id' ζ).smul_const z₀).congr_deriv (one_smul ℂ z₀)
      have hd : HasDerivAt φ (fderiv ℂ f (ζ • z₀) z₀) ζ :=
        hf_at.hasFDerivAt.comp_hasDerivAt ζ hsmul
      rw [hd.deriv, ← smul_eq_mul, ← map_smul]
    obtain ⟨hloc, hstar⟩ := isStarlikeOfOrderBall_iff.mp hF
    have hinv_ball := (isNormalizedLocallyBiholomorphic_iff.mp hloc).2
    have hφ_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ ζ ≠ 0 := fun ζ hζ ↦ by
      by_cases hζ0 : ζ = 0
      · subst hζ0; rw [hφ0]; exact one_ne_zero
      · have hw_ne : ζ • z₀ ≠ 0 := smul_ne_zero hζ0 hz₀_ne
        obtain ⟨lw, hlw⟩ := supportFunctionals_nonempty hw_ne
        intro hzero
        apply (hstar (ζ • z₀) (hζ_mem hζ) hw_ne lw hlw).1
        change lw ((fderiv ℂ (fun w : X ↦ f w • w) (ζ • z₀)).inverse (φ ζ • (ζ • z₀))) = 0
        rw [hzero, zero_smul, map_zero, map_zero]
    let g : ℂ → ℂ := fun ζ ↦ 1 + ζ * deriv φ ζ / φ ζ
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_id.mul (hφ_diff.deriv Metric.isOpen_ball)).div hφ_diff hφ_ne)
    have hg0 : g 0 = 1 := by simp [g]
    have hg_re : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, α < (g ζ).re := fun ζ hζ ↦ by
      by_cases hζ0 : ζ = 0
      · subst hζ0; simpa [hg0] using hα1
      · let w : X := ζ • z₀
        have hw : w ∈ Metric.ball (0 : X) 1 := hζ_mem hζ
        have hw_ne : w ≠ 0 := smul_ne_zero hζ0 hz₀_ne
        have hw_cne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
        obtain ⟨lw, hlw⟩ := supportFunctionals_nonempty hw_ne
        have hinv_w := hinv_ball w hw
        have hsum_ne : f w + fderiv ℂ f w w ≠ 0 :=
          (inverse_fderiv_smul_id_apply_self hf hw hinv_w hw_ne).1
        have hfw_ne : f w ≠ 0 := hφ_ne ζ hζ
        have hgt := (hstar w hw hw_ne lw hlw).2
        have hquot : (‖w‖ : ℂ) / lw ((fderiv ℂ (fun x : X ↦ f x • x) w).inverse (f w • w)) =
            g ζ := by
          rw [inverse_fderiv_smul_id_apply_smul hf hw hinv_w hw_ne (f w), map_smul,
            (mem_supportFunctionals_iff.mp hlw).1, smul_eq_mul]
          dsimp only [g]
          rw [hφ_deriv hζ, show φ ζ = f w from rfl]
          field_simp [hw_cne, hfw_ne, hsum_ne]; rfl
        rwa [hquot] at hgt
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hβ_ne : ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1α_pos.ne'
    let h : ℂ → ℂ := fun ζ ↦ (g ζ - (α : ℂ)) / ((1 - α : ℝ) : ℂ)
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
      (hg_diff.sub (differentiableOn_const (α : ℂ))).div_const ((1 - α : ℝ) : ℂ)
    have hh0 : h 0 = 1 := by
      dsimp only [h]
      rw [hg0, Complex.ofReal_sub, Complex.ofReal_one]
      exact div_self (by exact_mod_cast h1α_pos.ne')
    have hh_car : Complex.IsNormalizedCaratheodory h := by
      rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
      refine ⟨⟨hh_diff, fun ζ hζ ↦ ?_⟩, hh0⟩
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
      exact div_nonneg (sub_nonneg.mpr (hg_re ζ hζ).le) h1α_pos.le
    have hode : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        ((α : ℂ) + ((1 - α : ℝ) : ℂ) * h ζ) * φ ζ = φ ζ + ζ * deriv φ ζ := fun ζ hζ ↦ by
      have hg_eq : (α : ℂ) + ((1 - α : ℝ) : ℂ) * h ζ = g ζ := by
        dsimp only [h]; rw [mul_div_cancel₀ _ hβ_ne, add_sub_cancel]
      rw [hg_eq]; dsimp only [g]
      rw [add_mul, one_mul, div_mul_cancel₀ _ (hφ_ne ζ hζ)]
    obtain ⟨hd1, hd2, hd3⟩ := starlike_ode_deriv_one_two_three hφ_diff hφ0 hh_diff hh0 hode
    have h0_ball : (0 : X) ∈ Metric.ball (0 : X) 1 := Metric.mem_ball_self zero_lt_one
    have hcomp_eq : (fun ζ : ℂ ↦ f (0 + ζ • z₀)) = φ := funext fun ζ ↦ by simp [φ]
    have hf1 : fderiv ℂ f 0 z₀ = ((1 - α : ℝ) : ℂ) * Complex.taylorCoeffZero h 1 := by
      rw [← iteratedFDeriv_one_apply (m := fun _ : Fin 1 ↦ z₀),
        ← hf.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0_ball z₀ 1,
        hcomp_eq, iteratedDeriv_one, hd1]
    have hf2 : iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z₀) / 2 =
        (((1 - α : ℝ) : ℂ) * Complex.taylorCoeffZero h 2 +
          ((1 - α : ℝ) : ℂ) ^ 2 * (Complex.taylorCoeffZero h 1) ^ 2) / 2 := by
      rw [← hf.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0_ball z₀ 2,
        hcomp_eq, hd2]
    have hf3 : iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z₀) / 6 =
        (2 * ((1 - α : ℝ) : ℂ) * Complex.taylorCoeffZero h 3 +
          3 * ((1 - α : ℝ) : ℂ) ^ 2 * Complex.taylorCoeffZero h 1 * Complex.taylorCoeffZero h 2 +
          ((1 - α : ℝ) : ℂ) ^ 3 * (Complex.taylorCoeffZero h 1) ^ 3) / 6 := by
      rw [← hf.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0_ball z₀ 3,
        hcomp_eq, hd3]
    let h₁ : ℂ := Complex.taylorCoeffZero h 1
    let h₂ : ℂ := Complex.taylorCoeffZero h 2
    let h₃ : ℂ := Complex.taylorCoeffZero h 3
    let E : ℂ := 4 * (μ : ℂ) * h₁ * h₃ - 3 * h₂ ^ 2 +
      6 * ((μ - 1 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) * h₁ ^ 2 * h₂ +
      ((2 * μ - 3 : ℝ) : ℂ) * ((1 - α : ℝ) : ℂ) ^ 2 * h₁ ^ 4
    have hbh_eq : banachHankel22 μ (fun w : X ↦ f w • w) z l =
        (((1 - α : ℝ) : ℂ) ^ 2 / 12) * E := by
      rw [banachHankel22_smul_id μ hf hz0 hl]
      change (μ : ℂ) * fderiv ℂ f 0 z₀ * (iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z₀) / 6) -
        (iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z₀) / 2) ^ 2 = (((1 - α : ℝ) : ℂ) ^ 2 / 12) * E
      rw [hf1, hf2, hf3]; dsimp only [E, h₁, h₂, h₃]; push_cast; ring
    have hE_le : ‖E‖ ≤ 12 * (9 - 8 * μ) :=
      norm_starlike_caratheodory_hankel_le hα0 hα1 hμ0 hμ1 hh_car
    rw [hbh_eq, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1α_pos.le,
      Complex.norm_ofNat]
    calc ((1 - α) ^ 2 / 12) * ‖E‖
        ≤ ((1 - α) ^ 2 / 12) * (12 * (9 - 8 * μ)) :=
          mul_le_mul_of_nonneg_left hE_le (div_nonneg (sq_nonneg _) (by positivity))
      _ = (1 - α) ^ 2 * (9 - 8 * μ) := by ring

/-- **Classical $\mu = 1$ Banach-space second Hankel bound for starlike mappings of order
$\alpha$.** For any complex Banach space $X$, $\alpha \in [0, 1)$, and $f : X \to \mathbb{C}$
complex differentiable on $\mathbb{B}$ with $f(0) = 1$ such that $F(w) = f(w) w$ belongs to
$\mathcal{S}^*_\alpha(\mathbb{B})$, every $z \in X$ and $l \in T(z)$ satisfy
$$\|H_{2,2}^1(F; z, l)\| \le (1 - \alpha)^2.$$ -/
theorem norm_banachHankel22_one_starlike_smul_id_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsStarlikeOfOrderBall α (fun w : X ↦ f w • w))
    (z : X) {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    ‖banachHankel22 1 (fun w : X ↦ f w • w) z l‖ ≤ (1 - α) ^ 2 :=
  (norm_banachHankel22_starlike_smul_id_le hα0 hα1 zero_le_one le_rfl hf hf0 hF z hl).trans_eq
    (by ring)

end BanachSpaceBounds

/-! ### Part 3: One-dimensional extremal function, 1D bounds, and Banach-space sharpness -/

section OneDimAndSharpness

/-- The one-dimensional extremal starlike function $z (1 - z^2)^{-(1 - \alpha)}$ of order
$\alpha$. -/
noncomputable def starlikeExtremal1D (α : ℝ) (z : ℂ) : ℂ :=
  z * (1 - z ^ 2) ^ (-((1 - α : ℝ) : ℂ))

/-- Definitional formula for `starlikeExtremal1D`. -/
theorem starlikeExtremal1D_def (α : ℝ) :
    starlikeExtremal1D α = fun z : ℂ ↦ z * (1 - z ^ 2) ^ (-((1 - α : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation formula for `starlikeExtremal1D`. -/
@[simp, grind =]
theorem starlikeExtremal1D_apply (α : ℝ) (z : ℂ) :
    starlikeExtremal1D α z = z * (1 - z ^ 2) ^ (-((1 - α : ℝ) : ℂ)) := by rfl

/-- `starlikeExtremal1D α` vanishes at `0`. -/
theorem starlikeExtremal1D_zero (α : ℝ) : starlikeExtremal1D α 0 = 0 := by
  simp

private lemma starlikeExtremal1D_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ 2 ∈ Metric.ball (0 : ℂ) 1 ∧ 1 - z ^ 2 ∈ Complex.slitPlane ∧ 1 - z ^ 2 ≠ 0 := by
  have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  have hslit : 1 - z ^ 2 ∈ Complex.slitPlane :=
    Complex.one_sub_mem_slitPlane_iff.mpr (Complex.ball_zero_one_subset_slitPlaneOne hz2)
  exact ⟨hz2, hslit, Complex.slitPlane_ne_zero hslit⟩

private lemma isNormalizedHolomorphicOn_and_dslope_starlikeExtremal1D (α : ℝ) :
    Complex.IsNormalizedHolomorphicOn (Metric.ball 0 1) (starlikeExtremal1D α) ∧
      Set.EqOn (dslope (starlikeExtremal1D α) 0)
        (fun z ↦ (1 - z ^ 2) ^ (-((1 - α : ℝ) : ℂ))) (Metric.ball 0 1) := by
  let β : ℂ := ((1 - α : ℝ) : ℂ)
  have hsub : ∀ z : ℂ, HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (-2 * z) z := fun z ↦
    ((hasDerivAt_pow 2 z).const_sub (1 : ℂ)).congr_deriv (by ring)
  have hd_at : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (starlikeExtremal1D α)
      ((1 - z ^ 2) ^ (-β) + z * (2 * β * z * (1 - z ^ 2) ^ (-β - 1))) z := fun z hz ↦ by
    obtain ⟨_, hslit, _⟩ := starlikeExtremal1D_slitPlane hz
    exact (((hasDerivAt_id' z).fun_mul ((hsub z).cpow_const (c := -β) hslit)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hnorm : Complex.IsNormalizedHolomorphicOn (Metric.ball 0 1) (starlikeExtremal1D α) :=
    Complex.isNormalizedHolomorphicOn_iff.mpr
      ⟨fun z hz ↦ (hd_at z hz).differentiableAt.differentiableWithinAt,
        starlikeExtremal1D_zero α,
        by simpa using (hd_at 0 (Metric.mem_ball_self zero_lt_one)).deriv⟩
  refine ⟨hnorm, fun z _ ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, (Complex.isNormalizedHolomorphicOn_iff.mp hnorm).2.2]; simp
  · rw [dslope_of_ne _ hz0, slope_def_field, starlikeExtremal1D_zero, sub_zero, sub_zero,
      starlikeExtremal1D_apply, mul_div_cancel_left₀ _ hz0]

/-- For every `α < 1`, `starlikeExtremal1D α` belongs to `Complex.IsStarlikeOfOrder α`. -/
theorem isStarlikeOfOrder_starlikeExtremal1D {α : ℝ} (hα : α < 1) :
    Complex.IsStarlikeOfOrder α (starlikeExtremal1D α) := by
  obtain ⟨hnorm, hd_eq⟩ := isNormalizedHolomorphicOn_and_dslope_starlikeExtremal1D α
  let β : ℝ := 1 - α
  have hβ_pos : 0 < β := sub_pos.mpr hα
  rw [Complex.isStarlikeOfOrder_iff]
  refine ⟨hnorm, fun z hz h0 ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨_, _, hne⟩ := starlikeExtremal1D_slitPlane hz
    exact hne ((Complex.cpow_eq_zero_iff _ _).mp ((hd_eq hz).symm.trans h0)).1
  · obtain ⟨hz2, hslit, hne⟩ := starlikeExtremal1D_slitPlane hz
    have hpow_ne : (1 - z ^ 2) ^ (-((β : ℝ) : ℂ)) ≠ 0 :=
      fun h0 ↦ hne ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (-2 * z) z :=
      ((hasDerivAt_pow 2 z).const_sub (1 : ℂ)).congr_deriv (by ring)
    have hderiv : deriv (dslope (starlikeExtremal1D α) 0) z =
        2 * (β : ℂ) * z * (1 - z ^ 2) ^ (-(β : ℂ) - 1) := by
      rw [(hd_eq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)).deriv_eq,
        (hsub.cpow_const (c := -(β : ℂ)) hslit).deriv]; ring
    have hsimp : z * (2 * (β : ℂ) * z * ((1 - z ^ 2) ^ (-(β : ℂ)) * (1 - z ^ 2)⁻¹)) /
        (1 - z ^ 2) ^ (-(β : ℂ)) = 2 * (β : ℂ) * z ^ 2 / (1 - z ^ 2) := by
      rw [div_eq_iff hpow_ne, div_eq_mul_inv]; ring
    have hlog : Complex.logDerivNormalized (starlikeExtremal1D α) z =
        (α : ℂ) + (β : ℂ) * Complex.cayleyCaratheodoryKernel (z ^ 2) := by
      rw [Complex.logDerivNormalized_def, hderiv, hd_eq hz,
        show -(β : ℂ) - 1 = -(β : ℂ) + (-1 : ℂ) by ring, Complex.cpow_add _ _ hne,
        Complex.cpow_neg_one, hsimp, Complex.cayleyCaratheodoryKernel_apply]
      dsimp only [β]; push_cast; field_simp [hne]; ring
    rw [hlog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz2]

/-- For `0 ≤ α` and `α < 1`, `starlikeExtremal1D α` belongs to `IsStarlikeOfOrderBall α` on `ℂ`. -/
theorem isStarlikeOfOrderBall_starlikeExtremal1D {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsStarlikeOfOrderBall α (starlikeExtremal1D α) :=
  (isStarlikeOfOrderBall_complex_iff hα0 hα1).mpr (isStarlikeOfOrder_starlikeExtremal1D hα1)

private lemma taylorCoeffZero_dslope_starlikeExtremal1D (α : ℝ) (k : ℕ) :
    Complex.taylorCoeffZero (dslope (starlikeExtremal1D α) 0) k =
      if k % 2 = 0 then
        (((ascPochhammer ℝ (k / 2)).eval (1 - α) / ((k / 2).factorial : ℝ) : ℝ) : ℂ)
      else 0 := by
  let c : ℕ → ℂ := fun n ↦ (((ascPochhammer ℝ n).eval (1 - α) / (n.factorial : ℝ) : ℝ) : ℂ)
  let a : ℕ → ℂ := fun m ↦ if m % 2 = 0 then c (m / 2) else 0
  obtain ⟨_, hd_eq⟩ := isNormalizedHolomorphicOn_and_dslope_starlikeExtremal1D α
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦ ?_) k
  obtain ⟨hz2, _, _⟩ := starlikeExtremal1D_slitPlane hz
  have hs := Complex.hasSum_one_sub_cpow_neg (1 - α) hz2
  have hd_z : dslope (starlikeExtremal1D α) 0 z = (1 - z ^ 2) ^ (-((1 - α : ℝ) : ℂ)) := hd_eq hz
  rw [← hd_z] at hs
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun _ _ h ↦ by dsimp only at h; omega
  refine (hinj.hasSum_iff (f := fun m ↦ a m * z ^ m) (a := dslope (starlikeExtremal1D α) 0 z)
    fun m hm ↦ ?_).mp (hs.congr_fun fun n ↦ ?_)
  · have hmod : m % 2 ≠ 0 := fun h0 ↦ hm ⟨m / 2, by change 2 * (m / 2) = m; omega⟩
    simp [a, hmod]
  · simp [a, c, pow_mul]

private lemma taylorCoeffZero_starlikeExtremal1D (α : ℝ) (k : ℕ) :
    Complex.taylorCoeffZero (starlikeExtremal1D α) k =
      if k % 2 = 1 then
        (((ascPochhammer ℝ (k / 2)).eval (1 - α) / ((k / 2).factorial : ℝ) : ℝ) : ℂ)
      else 0 := by
  let c : ℕ → ℂ := fun n ↦ (((ascPochhammer ℝ n).eval (1 - α) / (n.factorial : ℝ) : ℝ) : ℂ)
  let a : ℕ → ℂ := fun m ↦ if m % 2 = 1 then c (m / 2) else 0
  refine Complex.taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦ ?_) k
  obtain ⟨hz2, _, _⟩ := starlikeExtremal1D_slitPlane hz
  have hs := (Complex.hasSum_one_sub_cpow_neg (1 - α) hz2).mul_left z
  rw [← starlikeExtremal1D_apply] at hs
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun _ _ h ↦ by
    dsimp only at h; omega
  refine (hinj.hasSum_iff (f := fun m ↦ a m * z ^ m) (a := starlikeExtremal1D α z)
    fun m hm ↦ ?_).mp (hs.congr_fun fun n ↦ ?_)
  · have hmod : m % 2 ≠ 1 := fun h1 ↦ hm ⟨m / 2, by change 2 * (m / 2) + 1 = m; omega⟩
    simp [a, hmod]
  · have hodd : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp only [Function.comp_apply, a, hodd, ↓reduceIte, hdiv, c]
    rw [← pow_mul, pow_succ]; ring

/-- Second Maclaurin coefficient `a₂ = 0` of `starlikeExtremal1D α`. -/
@[simp, grind =]
theorem taylorCoeffZero_starlikeExtremal1D_two (α : ℝ) :
    Complex.taylorCoeffZero (starlikeExtremal1D α) 2 = 0 := by
  rw [taylorCoeffZero_starlikeExtremal1D]; simp

/-- Third Maclaurin coefficient `a₃ = 1 - α` of `starlikeExtremal1D α`. -/
@[simp, grind =]
theorem taylorCoeffZero_starlikeExtremal1D_three (α : ℝ) :
    Complex.taylorCoeffZero (starlikeExtremal1D α) 3 = ((1 - α : ℝ) : ℂ) := by
  rw [taylorCoeffZero_starlikeExtremal1D]
  simp [ascPochhammer_one]

/-- Fourth Maclaurin coefficient `a₄ = 0` of `starlikeExtremal1D α`. -/
@[simp, grind =]
theorem taylorCoeffZero_starlikeExtremal1D_four (α : ℝ) :
    Complex.taylorCoeffZero (starlikeExtremal1D α) 4 = 0 := by
  rw [taylorCoeffZero_starlikeExtremal1D]; simp

/-- Closed-form value `paramHankel22 μ (starlikeExtremal1D α) = -(1 - α)^2`. -/
@[simp, grind =]
theorem paramHankel22_starlikeExtremal1D (μ α : ℝ) :
    paramHankel22 μ (starlikeExtremal1D α) = -((1 - α : ℝ) : ℂ) ^ 2 := by
  simp [paramHankel22_def]

/-- Exact modulus `‖paramHankel22 μ (starlikeExtremal1D α)‖ = (1 - α)^2`. -/
theorem norm_paramHankel22_starlikeExtremal1D (μ α : ℝ) :
    ‖paramHankel22 μ (starlikeExtremal1D α)‖ = (1 - α) ^ 2 := by
  rw [paramHankel22_starlikeExtremal1D, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- Closed-form value `hankel22 (starlikeExtremal1D α) = -(1 - α)^2`. -/
@[simp, grind =]
theorem hankel22_starlikeExtremal1D (α : ℝ) :
    hankel22 (starlikeExtremal1D α) = -((1 - α : ℝ) : ℂ) ^ 2 := by
  rw [← paramHankel22_one, paramHankel22_starlikeExtremal1D]

/-- Exact modulus `‖hankel22 (starlikeExtremal1D α)‖ = (1 - α)^2`. -/
theorem norm_hankel22_starlikeExtremal1D (α : ℝ) :
    ‖hankel22 (starlikeExtremal1D α)‖ = (1 - α) ^ 2 := by
  rw [← paramHankel22_one, norm_paramHankel22_starlikeExtremal1D]

/-- **One-dimensional parameterized second Hankel bound for starlike functions of order $\alpha$.**
For $\alpha \in [0, 1)$, $\mu \in [0, 1]$, and $F \in \mathcal{S}^*_\alpha(\mathbb{U})$,
$$|H_{2,2}^\mu(F)| \le (1 - \alpha)^2 (9 - 8\mu),$$
recovered directly as the $X = \mathbb{C}$ specialization of
`norm_banachHankel22_starlike_smul_id_le`. -/
theorem norm_paramHankel22_starlike_le {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {F : ℂ → ℂ} (hF : Complex.IsStarlikeOfOrder α F) :
    ‖paramHankel22 μ F‖ ≤ (1 - α) ^ 2 * (9 - 8 * μ) := by
  have hnorm : Complex.IsNormalizedAnalytic F :=
    Complex.isNormalizedHolomorphicOn_ball_iff.mp (Complex.isStarlikeOfOrder_iff.mp hF).1
  let f : ℂ → ℂ := dslope F 0
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := hnorm.differentiableOn_dslope
  have hf0 : f 0 = 1 := hnorm.dslope_zero
  have hF_eq : (fun w : ℂ ↦ f w • w) = F := funext fun w ↦ by
    dsimp only [f]
    rw [smul_eq_mul, mul_comm, ← hnorm.eq_mul_dslope]
  have hF_ball : IsStarlikeOfOrderBall α (fun w : ℂ ↦ f w • w) := by
    rw [hF_eq]; exact (isStarlikeOfOrderBall_complex_iff hα0 hα1).mpr hF
  have hz_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨l, hl⟩ := supportFunctionals_nonempty hz_ne
  rw [← norm_banachHankel22_complex μ F hz_ne hl, ← hF_eq]
  exact norm_banachHankel22_starlike_smul_id_le hα0 hα1 hμ0 hμ1 hf_diff hf0 hF_ball (1 / 2) hl

/-- **Classical sharp second Hankel determinant bound for starlike functions of order $\alpha$.**
For $\alpha \in [0, 1)$ and $F \in \mathcal{S}^*_\alpha(\mathbb{U})$,
$$|H_{2,2}(F)| \le (1 - \alpha)^2,$$
with equality attained by `starlikeExtremal1D α` (`norm_hankel22_starlikeExtremal1D`). -/
theorem norm_hankel22_starlike_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {F : ℂ → ℂ} (hF : Complex.IsStarlikeOfOrder α F) :
    ‖hankel22 F‖ ≤ (1 - α) ^ 2 := by
  rw [← paramHankel22_one]
  exact (norm_paramHankel22_starlike_le hα0 hα1 zero_le_one le_rfl hF).trans_eq (by ring)

/-- Evaluation of `banachHankel22 μ` on the radial lift of `starlikeExtremal1D α` along any unit
vector `u : X`, support functional `l_u ∈ supportFunctionals u`, and positive ray point
`z = (r : ℂ) • u` (`0 < r`): the Hankel functional equals `-((1 - α : ℝ) : ℂ) ^ 2` with modulus
`(1 - α) ^ 2`. -/
theorem norm_banachHankel22_radialLift_starlikeExtremal1D
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (μ α : ℝ) {u : X} (hu : ‖u‖ = 1) {lu : X →L[ℂ] ℂ} (hlu : lu ∈ supportFunctionals u)
    {r : ℝ} (hr0 : 0 < r) :
    let f : X → ℂ := fun w ↦ dslope (starlikeExtremal1D α) 0 (lu w)
    banachHankel22 μ (fun w : X ↦ f w • w) ((r : ℂ) • u) lu = -((1 - α : ℝ) : ℂ) ^ 2 ∧
      ‖banachHankel22 μ (fun w : X ↦ f w • w) ((r : ℂ) • u) lu‖ = (1 - α) ^ 2 := by
  intro f
  obtain ⟨hlu_u, hlu_norm⟩ := mem_supportFunctionals_iff.mp hlu
  have hnorm_φ : Complex.IsNormalizedAnalytic (starlikeExtremal1D α) :=
    Complex.isNormalizedHolomorphicOn_ball_iff.mp
      (isNormalizedHolomorphicOn_and_dslope_starlikeExtremal1D α).1
  have hlu_maps : MapsTo lu (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (lu.le_opNorm w).trans_lt (by rwa [hlu_norm, one_mul])
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : X) 1) :=
    hnorm_φ.differentiableOn_dslope.comp lu.differentiable.differentiableOn hlu_maps
  let z : X := (r : ℂ) • u
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, Real.norm_of_nonneg hr0.le, hu]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm ▸ hr0.ne')
  have hlu_z : lu ∈ supportFunctionals z := (mem_supportFunctionals_smul_pos hu hr0).mpr hlu
  have hz₀_eq : (‖z‖ : ℂ)⁻¹ • z = u := by
    dsimp only [z]
    rw [hz_norm, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_smul]
  have hcomp_u : (fun ζ : ℂ ↦ f (0 + ζ • u)) = dslope (starlikeExtremal1D α) 0 := funext fun ζ ↦ by
    dsimp only [f]
    rw [zero_add, map_smul, hlu_u, hu, Complex.ofReal_one, smul_eq_mul, mul_one]
  have h0_ball : (0 : X) ∈ Metric.ball (0 : X) 1 := Metric.mem_ball_self zero_lt_one
  have hd1 : fderiv ℂ f 0 u = 0 := by
    rw [← iteratedFDeriv_one_apply (m := fun _ : Fin 1 ↦ u),
      ← hf_diff.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0_ball u 1,
      hcomp_u, iteratedDeriv_one, ← Complex.taylorCoeffZero_one,
      taylorCoeffZero_dslope_starlikeExtremal1D]
    simp
  have hd2 : iteratedFDeriv ℂ 2 f 0 (fun _ ↦ u) / 2 = ((1 - α : ℝ) : ℂ) := by
    rw [← hf_diff.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0_ball u 2,
      hcomp_u, ← Complex.taylorCoeffZero_two, taylorCoeffZero_dslope_starlikeExtremal1D]
    simp [ascPochhammer_one]
  have hd3 : iteratedFDeriv ℂ 3 f 0 (fun _ ↦ u) / 6 = 0 := by
    rw [← hf_diff.iteratedDeriv_comp_smul_eq_iteratedFDeriv Metric.isOpen_ball h0_ball u 3,
      hcomp_u, ← Complex.taylorCoeffZero_three, taylorCoeffZero_dslope_starlikeExtremal1D]
    simp
  have hval : banachHankel22 μ (fun w : X ↦ f w • w) z lu = -((1 - α : ℝ) : ℂ) ^ 2 := by
    rw [banachHankel22_smul_id μ hf_diff hz_ne hlu_z]
    change (μ : ℂ) * fderiv ℂ f 0 ((‖z‖ : ℂ)⁻¹ • z) *
        (iteratedFDeriv ℂ 3 f 0 (fun _ ↦ (‖z‖ : ℂ)⁻¹ • z) / 6) -
      (iteratedFDeriv ℂ 2 f 0 (fun _ ↦ (‖z‖ : ℂ)⁻¹ • z) / 2) ^ 2 = -((1 - α : ℝ) : ℂ) ^ 2
    rw [hz₀_eq, hd1, hd2, hd3]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Sharpness of the $\mu = 1$ Banach-space starlike Hankel bound along any unit vector.**
For any complex Banach space $X$, $\alpha \in [0, 1)$, unit vector $u \in X$, support functional
$l_u \in T(u)$, and $r \in (0, 1)$, the radial lift
$F(w) = \mathrm{radialLift}(\mathrm{starlikeExtremal1D}\;\alpha, l_u)(w) = f(w) w$ belongs to both
$\mathcal{S}(\mathbb{B})$ and $\mathcal{S}^*_\alpha(\mathbb{B})$, and attains
$\|H_{2,2}^1(F; r u, l_u)\| = (1 - \alpha)^2$. -/
theorem banach_starlike_hankel22_one_sharp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {u : X} (hu : ‖u‖ = 1) {lu : X →L[ℂ] ℂ} (hlu : lu ∈ supportFunctionals u)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let f : X → ℂ := fun w ↦ dslope (starlikeExtremal1D α) 0 (lu w)
    let z : X := (r : ℂ) • u
    radialLift (starlikeExtremal1D α) lu = (fun w : X ↦ f w • w) ∧
      DifferentiableOn ℂ f (Metric.ball (0 : X) 1) ∧
      f 0 = 1 ∧
      IsNormalizedBiholomorphic (fun w : X ↦ f w • w) ∧
      IsStarlikeOfOrderBall α (fun w : X ↦ f w • w) ∧
      z ∈ Metric.ball (0 : X) 1 ∧
      z ≠ 0 ∧
      lu ∈ supportFunctionals z ∧
      ‖banachHankel22 1 (fun w : X ↦ f w • w) z lu‖ = (1 - α) ^ 2 := by
  intro f z
  have hlu_norm : ‖lu‖ = 1 := (mem_supportFunctionals_iff.mp hlu).2
  have hφ : Complex.IsStarlikeOfOrder α (starlikeExtremal1D α) :=
    isStarlikeOfOrder_starlikeExtremal1D hα1
  have hnorm_φ : Complex.IsNormalizedAnalytic (starlikeExtremal1D α) :=
    Complex.isNormalizedHolomorphicOn_ball_iff.mp (Complex.isStarlikeOfOrder_iff.mp hφ).1
  have hlu_maps : MapsTo lu (Metric.ball (0 : X) 1) (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    exact (lu.le_opNorm w).trans_lt (by rwa [hlu_norm, one_mul])
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : X) 1) :=
    hnorm_φ.differentiableOn_dslope.comp lu.differentiable.differentiableOn hlu_maps
  have hf0 : f 0 = 1 := by
    dsimp only [f]; rw [map_zero, hnorm_φ.dslope_zero]
  have hrl_eq : radialLift (starlikeExtremal1D α) lu = fun w : X ↦ f w • w :=
    radialLift_def (starlikeExtremal1D α) lu
  obtain ⟨hbihol, hstar⟩ := isStarlikeOfOrderBall_radialLift hα0 hlu_norm.le hφ
  rw [hrl_eq] at hbihol hstar
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, Real.norm_of_nonneg hr0.le, hu]
  have hz_mem : z ∈ Metric.ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr1
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm ▸ hr0.ne')
  have hlu_z : lu ∈ supportFunctionals z := (mem_supportFunctionals_smul_pos hu hr0).mpr hlu
  exact ⟨hrl_eq, hf_diff, hf0, hbihol, hstar, hz_mem, hz_ne, hlu_z,
    (norm_banachHankel22_radialLift_starlikeExtremal1D 1 α hu hlu hr0).2⟩

/-- **Existential sharpness on every nontrivial complex Banach space.** Whenever $X$ is a
nontrivial complex Banach space and $\alpha \in [0, 1)$, there exist $f : X \to \mathbb{C}$,
a nonzero $z \in \mathbb{B}$, and $l \in T(z)$ satisfying all hypotheses of
`norm_banachHankel22_one_starlike_smul_id_le` (with $F(w) = f(w) w$ globally biholomorphic) and
attaining $\|H_{2,2}^1(F; z, l)\| = (1 - \alpha)^2$. -/
theorem exists_starlike_banachHankel22_one_sharp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ (f : X → ℂ) (z : X) (l : X →L[ℂ] ℂ),
      DifferentiableOn ℂ f (Metric.ball (0 : X) 1) ∧
      f 0 = 1 ∧
      IsNormalizedBiholomorphic (fun w : X ↦ f w • w) ∧
      IsStarlikeOfOrderBall α (fun w : X ↦ f w • w) ∧
      z ∈ Metric.ball (0 : X) 1 ∧
      z ≠ 0 ∧
      l ∈ supportFunctionals z ∧
      ‖banachHankel22 1 (fun w : X ↦ f w • w) z l‖ = (1 - α) ^ 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : X := (‖v‖ : ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, Complex.norm_real, inv_mul_cancel₀ hv_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  obtain ⟨lu, hlu⟩ := supportFunctionals_nonempty hu_ne
  obtain ⟨_, hf, hf0, hbihol, hstar, hz, hzne, hlz, heq⟩ :=
    banach_starlike_hankel22_one_sharp hα0 hα1 hu hlu (r := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨_, _, lu, hf, hf0, hbihol, hstar, hz, hzne, hlz, heq⟩

/-- **Explicit infinite-dimensional Hilbert-space witness on $\ell^2(\mathbb{N}, \mathbb{C})$.**
On `lp (fun _ : ℕ ↦ ℂ) 2`, the coordinate functional `l = lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0`,
basis vector `u = lp.single 2 0 1`, interior point `z = (1 / 2 : ℂ) • u`, and scalar map
`f w = dslope (starlikeExtremal1D α) 0 (l w)` satisfy all hypotheses of
`norm_banachHankel22_one_starlike_smul_id_le` and achieve exact equality
`‖banachHankel22 1 (fun w ↦ f w • w) z l‖ = (1 - α) ^ 2`. -/
theorem lp_two_starlike_banachHankel22_one_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let u : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    let l : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0
    let z : lp (fun _ : ℕ ↦ ℂ) 2 := (1 / 2 : ℂ) • u
    let f : lp (fun _ : ℕ ↦ ℂ) 2 → ℂ := fun w ↦ dslope (starlikeExtremal1D α) 0 (l w)
    DifferentiableOn ℂ f (Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1) ∧
      f 0 = 1 ∧
      IsNormalizedBiholomorphic (fun w ↦ f w • w) ∧
      IsStarlikeOfOrderBall α (fun w ↦ f w • w) ∧
      z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℂ) 2) 1 ∧
      z ≠ 0 ∧
      l ∈ supportFunctionals z ∧
      ‖banachHankel22 1 (fun w ↦ f w • w) z l‖ = (1 - α) ^ 2 := by
  intro u l z f
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hlu_val : l u = 1 := by simp [l, u, lp.evalCLM]
  have hlu_le : ‖l‖ ≤ 1 := l.opNorm_le_bound zero_le_one fun w ↦ by
    simpa [l, lp.evalCLM] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) w 0
  have hlu_ge : 1 ≤ ‖l‖ := by
    have hle := l.le_opNorm u
    rwa [hlu_val, hu, norm_one, mul_one] at hle
  have hl_mem : l ∈ supportFunctionals u :=
    mem_supportFunctionals_iff.mpr ⟨by rw [hlu_val, hu, Complex.ofReal_one],
      le_antisymm hlu_le hlu_ge⟩
  have hr_eq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  obtain ⟨_, hf_diff, hf0, hbihol, hstar, hz_mem, hz_ne, hl_z, heq⟩ :=
    banach_starlike_hankel22_one_sharp hα0 hα1 hu hl_mem (r := 1 / 2) (by norm_num) (by norm_num)
  rw [← hr_eq] at hz_mem hz_ne hl_z heq
  exact ⟨hf_diff, hf0, hbihol, hstar, hz_mem, hz_ne, hl_z, heq⟩

end OneDimAndSharpness

/-! ### Part 4: Vector Hankel identity, polydisk erratum counterexamples, and sharp bounds -/

section PolydiskBounds

/-- Exact Banach-space vector relation: for any complex Banach space $X$, holomorphic scalar map
$f : X \to \mathbb{C}$ on $\mathbb{B}$, nonzero $z \in X$, and $l \in T(z)$,
$$\mathrm{polydiskHankelVec}\;\mu\;(w \mapsto f(w) w)\;z
  = \bigl(-\|z\|^4\, \mathrm{banachHankel22}\;\mu\;(w \mapsto f(w) w)\;z\;l\bigr) z.$$ -/
theorem polydiskHankelVec_smul_id_eq_banachHankel22
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (μ : ℝ) {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    {z : X} (hz : z ≠ 0) {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    polydiskHankelVec μ (fun w : X ↦ f w • w) z =
      (-((‖z‖ : ℂ) ^ 4 * banachHankel22 μ (fun w : X ↦ f w • w) z l)) • z := by
  let z₀ : X := (‖z‖ : ℂ)⁻¹ • z
  have hz_cne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hz_eq : z = (‖z‖ : ℂ) • z₀ := by
    dsimp only [z₀]; rw [smul_smul, mul_inv_cancel₀ hz_cne, one_smul]
  have hscale (k : ℕ) : iteratedFDeriv ℂ k f 0 (fun _ ↦ z) =
      (‖z‖ : ℂ) ^ k * iteratedFDeriv ℂ k f 0 (fun _ ↦ z₀) := by
    conv_lhs => rw [hz_eq]
    simpa [smul_eq_mul] using
      (iteratedFDeriv ℂ k f 0).map_smul_univ (fun _ : Fin k ↦ (‖z‖ : ℂ)) (fun _ ↦ z₀)
  have hscale1 : fderiv ℂ f 0 z = (‖z‖ : ℂ) * fderiv ℂ f 0 z₀ := by
    conv_lhs => rw [hz_eq]
    rw [map_smul, smul_eq_mul]
  rw [polydiskHankelVec_smul_id μ hf z, banachHankel22_smul_id μ hf hz hl]
  change ((iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z) / 2) ^ 2 -
      (μ : ℂ) * fderiv ℂ f 0 z * (iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z) / 6)) • z =
    (-((‖z‖ : ℂ) ^ 4 * ((μ : ℂ) * fderiv ℂ f 0 z₀ *
      (iteratedFDeriv ℂ 3 f 0 (fun _ ↦ z₀) / 6) -
      (iteratedFDeriv ℂ 2 f 0 (fun _ ↦ z₀) / 2) ^ 2))) • z
  rw [hscale1, hscale 2, hscale 3]
  congr 1; ring

/-- Norm identity relating `polydiskHankelVec` and `banachHankel22` for radial mappings
`w ↦ f w • w` at any nonzero `z : X` and `l ∈ supportFunctionals z`. -/
theorem norm_polydiskHankelVec_smul_id_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (μ : ℝ) {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1))
    {z : X} (hz : z ≠ 0) {l : X →L[ℂ] ℂ} (hl : l ∈ supportFunctionals z) :
    ‖polydiskHankelVec μ (fun w : X ↦ f w • w) z‖ =
      ‖banachHankel22 μ (fun w : X ↦ f w • w) z l‖ * ‖z‖ ^ 5 := by
  rw [polydiskHankelVec_smul_id_eq_banachHankel22 μ hf hz hl, norm_smul, norm_neg, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  ring

/-- **General Banach-space degree-$5$ vector Hankel bound for starlike mappings of order $\alpha$.**
On any complex Banach space $X$, for $\alpha \in [0, 1)$, $\mu \in [0, 1]$, and
$f : X \to \mathbb{C}$ complex differentiable on $\mathbb{B}$ with $f(0) = 1$ such that
$F(w) = f(w) w$ belongs to $\mathcal{S}^*_\alpha(\mathbb{B})$, every $z \in X$ satisfies
$$\|\mathrm{polydiskHankelVec}\;\mu\;F\;z\| \le (1 - \alpha)^2 (9 - 8\mu) \|z\|^5.$$ -/
theorem norm_polydiskHankelVec_banach_starlike_smul_id_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : X → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : X) 1)) (hf0 : f 0 = 1)
    (hF : IsStarlikeOfOrderBall α (fun w : X ↦ f w • w)) (z : X) :
    ‖polydiskHankelVec μ (fun w : X ↦ f w • w) z‖ ≤
      (1 - α) ^ 2 * (9 - 8 * μ) * ‖z‖ ^ 5 := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · obtain ⟨l, hl⟩ := supportFunctionals_nonempty hz0
    rw [norm_polydiskHankelVec_smul_id_eq μ hf hz0 hl]
    exact mul_le_mul_of_nonneg_right
      (norm_banachHankel22_starlike_smul_id_le hα0 hα1 hμ0 hμ1 hf hf0 hF z hl)
      (pow_nonneg (norm_nonneg z) 5)

private lemma norm_pi_single {n : ℕ} (i₀ : Fin n) (c : ℂ) :
    ‖Pi.single (M := fun _ : Fin n ↦ ℂ) i₀ c‖ = ‖c‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun j ↦ ?_) ?_
  · by_cases hj : j = i₀
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  · simpa using norm_le_pi_norm (Pi.single (M := fun _ : Fin n ↦ ℂ) i₀ c) i₀

private lemma proj_mem_supportFunctionals_single {n : ℕ} (i₀ : Fin n) :
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i₀) ∈
      supportFunctionals (Pi.single (M := fun _ : Fin n ↦ ℂ) i₀ (1 : ℂ)) := by
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i₀
  let u : Fin n → ℂ := Pi.single i₀ (1 : ℂ)
  have hu : ‖u‖ = 1 := by rw [norm_pi_single, norm_one]
  have hLu : L u = 1 := by simp [L, u]
  have hL_le : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun w ↦ by
    simpa [L] using norm_le_pi_norm w i₀
  have hL_ge : 1 ≤ ‖L‖ := by
    have hle := L.le_opNorm u
    rwa [hLu, hu, norm_one, mul_one] at hle
  exact mem_supportFunctionals_iff.mpr ⟨by rw [hLu, hu, Complex.ofReal_one],
    le_antisymm hL_le hL_ge⟩

/-- **Sharpness of the degree-$5$ polydisk Hankel bound along any coordinate axis.**
For every $n$, coordinate index $i_0 : \mathrm{Fin}\;n$, $\alpha \in [0, 1)$, and $r \in (0, 1)$,
the radial lift $F = \mathrm{radialLift}(\mathrm{starlikeExtremal1D}\;\alpha, \pi_{i_0})$ on
$\mathbb{U}^n = (\mathrm{Fin}\;n \to \mathbb{C})$ belongs to $\mathcal{S}(\mathbb{U}^n)$ and
$\mathcal{S}^*_\alpha(\mathbb{U}^n)$, and at $z = r e_{i_0} \in \mathbb{U}^n$ satisfies
$$\|\mathrm{polydiskHankelVec}\;1\;F\;z\|_\infty = (1 - \alpha)^2 \|z\|_\infty^5.$$ -/
theorem polydisk_starlike_hankelVec_one_sharp {n : ℕ} (i₀ : Fin n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let f : (Fin n → ℂ) → ℂ := fun w ↦ dslope (starlikeExtremal1D α) 0 (w i₀)
    let z : Fin n → ℂ := Pi.single i₀ (r : ℂ)
    radialLift (starlikeExtremal1D α) (ContinuousLinearMap.proj i₀) = (fun w ↦ f w • w) ∧
      DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1) ∧
      f 0 = 1 ∧
      IsNormalizedBiholomorphic (fun w ↦ f w • w) ∧
      IsStarlikeOfOrderBall α (fun w ↦ f w • w) ∧
      z ∈ Metric.ball (0 : Fin n → ℂ) 1 ∧
      z ≠ 0 ∧
      ‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ = (1 - α) ^ 2 * ‖z‖ ^ 5 := by
  intro f z
  let u : Fin n → ℂ := Pi.single i₀ (1 : ℂ)
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i₀
  have hu : ‖u‖ = 1 := by rw [norm_pi_single, norm_one]
  have hL : L ∈ supportFunctionals u := proj_mem_supportFunctionals_single i₀
  have hz_smul : z = (r : ℂ) • u := by
    ext j; simp [z, u, Pi.single_apply]
  obtain ⟨hrl, hf_diff, hf0, hbihol, hstar, hz_mem, hz_ne, hL_z, hbh⟩ :=
    banach_starlike_hankel22_one_sharp hα0 hα1 hu hL hr0 hr1
  change radialLift (starlikeExtremal1D α) L = (fun w ↦ f w • w) at hrl
  change DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1) at hf_diff
  change f 0 = 1 at hf0
  change IsNormalizedBiholomorphic (fun w ↦ f w • w) at hbihol
  change IsStarlikeOfOrderBall α (fun w ↦ f w • w) at hstar
  rw [← hz_smul] at hz_mem hz_ne hL_z hbh
  change ‖banachHankel22 1 (fun w ↦ f w • w) z L‖ = (1 - α) ^ 2 at hbh
  refine ⟨hrl, hf_diff, hf0, hbihol, hstar, hz_mem, hz_ne, ?_⟩
  rw [norm_polydiskHankelVec_smul_id_eq 1 hf_diff hz_ne hL_z, hbh]

/-- **Counterexample to the $\|z\|_\infty^6$ exponent on $\mathbb{U}^n$ ($n \ge 1$).**
For every positive dimension $n$, the extremal radial mapping
$F(w) = f(w) w$ with $f(w) = (1 - w_0^2)^{-1}$ (`α = 0`, `μ = 1`) belongs to
$\mathcal{S}(\mathbb{U}^n) \cap \mathcal{S}^*_0(\mathbb{U}^n)$, and at
$z = (1/2, 0, \dots, 0) \in \mathbb{U}^n$ achieves
$$\|\mathrm{polydiskHankelVec}\;1\;F\;z\|_\infty = \frac{1}{32}
  > \frac{1}{64} = (1 - 0)^2 (9 - 8 \cdot 1) \|z\|_\infty^6.$$ -/
theorem not_forall_polydiskHankelVec_starlike_pow_six {n : ℕ} [NeZero n] :
    let f : (Fin n → ℂ) → ℂ := fun w ↦ dslope (starlikeExtremal1D 0) 0 (w 0)
    let z : Fin n → ℂ := Pi.single 0 (1 / 2 : ℂ)
    DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1) ∧
      f 0 = 1 ∧
      IsNormalizedBiholomorphic (fun w ↦ f w • w) ∧
      IsStarlikeOfOrderBall 0 (fun w ↦ f w • w) ∧
      z ∈ Metric.ball (0 : Fin n → ℂ) 1 ∧
      ‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ = 1 / 32 ∧
      (1 - (0 : ℝ)) ^ 2 * (9 - 8 * (1 : ℝ)) * ‖z‖ ^ 6 = 1 / 64 ∧
      (1 - (0 : ℝ)) ^ 2 * (9 - 8 * (1 : ℝ)) * ‖z‖ ^ 6 <
        ‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ ∧
      ¬ ∀ (α μ : ℝ), 0 ≤ α → α < 1 → 0 ≤ μ → μ ≤ 1 →
        ∀ g : (Fin n → ℂ) → ℂ,
          DifferentiableOn ℂ g (Metric.ball (0 : Fin n → ℂ) 1) → g 0 = 1 →
          IsStarlikeOfOrderBall α (fun w ↦ g w • w) →
          ∀ w ∈ Metric.ball (0 : Fin n → ℂ) 1,
            ‖polydiskHankelVec μ (fun x ↦ g x • x) w‖ ≤
              (1 - α) ^ 2 * (9 - 8 * μ) * ‖w‖ ^ 6 := by
  intro f z
  have hr_eq : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  obtain ⟨_, hf_diff, hf0, hbihol, hstar, hz_mem, _, hnorm5⟩ :=
    polydisk_starlike_hankelVec_one_sharp (0 : Fin n) le_rfl zero_lt_one
      (r := 1 / 2) (by norm_num) (by norm_num)
  rw [← hr_eq] at hz_mem hnorm5
  have hz_norm : ‖z‖ = 1 / 2 := by
    dsimp only [z]
    rw [norm_pi_single, norm_div, norm_one, Complex.norm_ofNat]
  have hval32 : ‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ = 1 / 32 := by
    rw [hnorm5, hz_norm]; norm_num
  have hval64 : (1 - (0 : ℝ)) ^ 2 * (9 - 8 * (1 : ℝ)) * ‖z‖ ^ 6 = 1 / 64 := by
    rw [hz_norm]; norm_num
  have hlt : (1 - (0 : ℝ)) ^ 2 * (9 - 8 * (1 : ℝ)) * ‖z‖ ^ 6 <
      ‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ := by
    rw [hval64, hval32]; norm_num
  refine ⟨hf_diff, hf0, hbihol, hstar, hz_mem, hval32, hval64, hlt, fun hall ↦ ?_⟩
  have hle := hall 0 1 le_rfl zero_lt_one zero_le_one le_rfl f hf_diff hf0 hstar z hz_mem
  linarith

/-- Explicit bidisk ($n = 2$) witness refuting the $\|z\|_\infty^6$ exponent at $\alpha = 0$ and
$\mu = 1$. -/
theorem exists_polydisk_two_starlike_gt_pow_six :
    ∃ (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ),
      DifferentiableOn ℂ f (Metric.ball (0 : Fin 2 → ℂ) 1) ∧
      f 0 = 1 ∧
      IsNormalizedBiholomorphic (fun w ↦ f w • w) ∧
      IsStarlikeOfOrderBall 0 (fun w ↦ f w • w) ∧
      z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 ∧
      ‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ = 1 / 32 ∧
      (1 - (0 : ℝ)) ^ 2 * (9 - 8 * (1 : ℝ)) * ‖z‖ ^ 6 = 1 / 64 ∧
      (1 - (0 : ℝ)) ^ 2 * (9 - 8 * (1 : ℝ)) * ‖z‖ ^ 6 <
        ‖polydiskHankelVec 1 (fun w ↦ f w • w) z‖ := by
  obtain ⟨hf_diff, hf0, hbihol, hstar, hz_mem, h32, h64, hlt, _⟩ :=
    not_forall_polydiskHankelVec_starlike_pow_six (n := 2)
  exact ⟨_, _, hf_diff, hf0, hbihol, hstar, hz_mem, h32, h64, hlt⟩

/-- **Sharp repaired polydisk parameterized Hankel bound for starlike mappings of order $\alpha$.**
For every $n \in \mathbb{N}$, $\alpha \in [0, 1)$, $\mu \in [0, 1]$, and $f : \mathbb{C}^n \to
\mathbb{C}$ complex differentiable on $\mathbb{U}^n$ with $f(0) = 1$ such that $F(w) = f(w) w$
belongs to $\mathcal{S}^*_\alpha(\mathbb{U}^n)$, every $z \in \mathbb{C}^n$ satisfies
$$\|\mathrm{polydiskHankelVec}\;\mu\;F\;z\|_\infty \le (1 - \alpha)^2 (9 - 8\mu) \|z\|_\infty^5.$$
-/
theorem norm_polydiskHankelVec_starlike_smul_id_le {n : ℕ}
    {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1))
    (hf0 : f 0 = 1) (hF : IsStarlikeOfOrderBall α (fun w : Fin n → ℂ ↦ f w • w))
    (z : Fin n → ℂ) :
    ‖polydiskHankelVec μ (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤
      (1 - α) ^ 2 * (9 - 8 * μ) * ‖z‖ ^ 5 :=
  norm_polydiskHankelVec_banach_starlike_smul_id_le hα0 hα1 hμ0 hμ1 hf hf0 hF z

/-- **Unscaled unit-polydisk parameterized Hankel bound.** Under the hypotheses of
`norm_polydiskHankelVec_starlike_smul_id_le`, every $z \in \mathbb{U}^n$ satisfies
$$\|\mathrm{polydiskHankelVec}\;\mu\;F\;z\|_\infty \le (1 - \alpha)^2 (9 - 8\mu).$$ -/
theorem norm_polydiskHankelVec_starlike_smul_id_le_on_ball {n : ℕ}
    {α μ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1))
    (hf0 : f 0 = 1) (hF : IsStarlikeOfOrderBall α (fun w : Fin n → ℂ ↦ f w • w))
    {z : Fin n → ℂ} (hz : z ∈ Metric.ball (0 : Fin n → ℂ) 1) :
    ‖polydiskHankelVec μ (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤
      (1 - α) ^ 2 * (9 - 8 * μ) := by
  have hz5 : ‖z‖ ^ 5 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  have hbd : 0 ≤ (1 - α) ^ 2 * (9 - 8 * μ) := mul_nonneg (sq_nonneg _) (by linarith)
  exact (norm_polydiskHankelVec_starlike_smul_id_le hα0 hα1 hμ0 hμ1 hf hf0 hF z).trans
    (mul_le_of_le_one_right hbd hz5)

/-- **Sharp repaired $\mu = 1$ polydisk second Hankel bound for starlike mappings of order
$\alpha$.** For every $n \in \mathbb{N}$, $\alpha \in [0, 1)$, and $f : \mathbb{C}^n \to
\mathbb{C}$ complex differentiable on $\mathbb{U}^n$ with $f(0) = 1$ such that $F(w) = f(w) w$
belongs to $\mathcal{S}^*_\alpha(\mathbb{U}^n)$, every $z \in \mathbb{C}^n$ satisfies
$$\|\mathrm{polydiskHankelVec}\;1\;F\;z\|_\infty \le (1 - \alpha)^2 \|z\|_\infty^5,$$
with sharpness established in `polydisk_starlike_hankelVec_one_sharp`. -/
theorem norm_polydiskHankelVec_one_starlike_smul_id_le {n : ℕ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : Fin n → ℂ) 1))
    (hf0 : f 0 = 1) (hF : IsStarlikeOfOrderBall α (fun w : Fin n → ℂ ↦ f w • w))
    (z : Fin n → ℂ) :
    ‖polydiskHankelVec 1 (fun w : Fin n → ℂ ↦ f w • w) z‖ ≤ (1 - α) ^ 2 * ‖z‖ ^ 5 :=
  (norm_polydiskHankelVec_starlike_smul_id_le hα0 hα1 zero_le_one le_rfl hf hf0 hF z).trans_eq
    (by ring)

end PolydiskBounds

end Papers.arxiv_2610_33031

end
