module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "Collapsing Fifty
   Dilogarithm Arguments to Five Terms over $\mathbb{Q}\bigl(u,\sqrt{4-3u^{2}}\bigr)$",
   arXiv:2608.23792 (v1), https://arxiv.org/abs/2608.23792. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import Papers.arxiv_2608_23792.BlockRecombination
public import Papers.arxiv_2608_23792.RogersDilogarithm

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Niven

/-!
# Relations Between Quadratic Fields and the Clausen Function

This module formalizes the imaginary-axis specialization $u = ik$ ($k > 0$) of the complex
seven-block dilogarithm identity and the resulting quadratic-field relations for the Clausen
function $\mathrm{Cl}_2$ and Catalan's constant $G$ (`DirichletBeta.catalanConstant`) in Lean
under standard Lean axioms:
* the bridge from `Real.multipleClausen [2]` to `(TauCeti.Polylog.polylog 2 (e^{i\theta})).im`,
  its duplication identity, special values at $0$, $\pi$, $2\pi/3$, and $4\pi/3$, and Catalan's
  constant $\mathrm{Cl}_2(\pi/2) = G = \mathrm{Im}\,\mathrm{Li}_2(i) =
  \sum_{n=0}^\infty (-1)^n / (2n + 1)^2$;
* the imaginary-axis arguments $X_1(k)$, $X_2(k)$, $X_3(k)$, the discrepancy counterexample at
  $k = 1$ for the literal formula $(X_j - 2) / (X_j + 2)$, and the sharp four-term images
  $A_1(k) = (1 - X_1) / (1 + X_1)$ and $A_2(k) = (1 + X_2) / (1 - X_2)$ satisfying
  $A_1(k)\,A_2(k) = (k + i) / (k - i) = e^{2i\arctan(1/k)}$, together with polar coordinates of
  $z = A_2(k)$, rational-angle characterization, infinitude, and Niven's classification of the
  three rational-$k^2$ specializations $k \in \{\sqrt{3}, 1, 1 / \sqrt{3}\}$;
* the master imaginary-axis Clausen identity for every $k > 0$,
  $$3\,\mathrm{Im}\,\mathrm{Li}_2(A_2(k)) - \mathrm{Im}\,\mathrm{Li}_2(-A_2(k)) =
    2\,\mathrm{Cl}_2(2\arctan(1/k)) - \tfrac{1}{4}\,\mathrm{Cl}_2(4\arctan(1/k)) +
    \bigl(\tfrac{\pi}{2} - \arctan(1/k)\bigr)\log\|A_2(k)\|;$$
* the explicit quadratic-field evaluations at $k = \sqrt{3}$ over $\mathbb{Q}(\sqrt{13}, \sqrt{3})$
  for $\mathrm{Cl}_2(\pi/3)$, at $k = 1$ over $\mathbb{Q}(\sqrt{7}, \sqrt{2})$ for Catalan's
  constant $G = \mathrm{Cl}_2(\pi/2)$, and at $k = 1 / \sqrt{3}$ over $\mathbb{Q}(\sqrt{5})$.

## Main declarations

* `Papers.arxiv_2608_23792.multipleClausen_two_eq_im_polylog`,
  `Papers.arxiv_2608_23792.multipleClausen_two_duplication`,
  `Papers.arxiv_2608_23792.multipleClausen_two_two_pi_div_three`,
  `Papers.arxiv_2608_23792.multipleClausen_two_pi_div_two_eq_catalanConstant`,
  `Papers.arxiv_2608_23792.multipleClausen_two_pi_div_two_eq_tsum`
* `Papers.arxiv_2608_23792.clausenArgX1`, `Papers.arxiv_2608_23792.clausenArgX2`,
  `Papers.arxiv_2608_23792.clausenArgX3`, `Papers.arxiv_2608_23792.clausenImageA1`,
  `Papers.arxiv_2608_23792.clausenImageA2`
* `Papers.arxiv_2608_23792.clausen_printed_image_counterexample`,
  `Papers.arxiv_2608_23792.clausenImageA1_mul_clausenImageA2`,
  `Papers.arxiv_2608_23792.clausenImageA2_polar`,
  `Papers.arxiv_2608_23792.clausen_rational_sq_iff`
* `Papers.arxiv_2608_23792.clausen_master_identity`
* `Papers.arxiv_2608_23792.clausenZ13`, `Papers.arxiv_2608_23792.clausen_relation_sqrt13`,
  `Papers.arxiv_2608_23792.clausenZ7`, `Papers.arxiv_2608_23792.clausen_relation_sqrt7`,
  `Papers.arxiv_2608_23792.clausen_relation_sqrt7_catalan`,
  `Papers.arxiv_2608_23792.clausenZ5`, `Papers.arxiv_2608_23792.clausen_relation_sqrt5`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.23792`), Section 7
(, lines 821–869):
* Imaginary-axis specialization $u = ik$, nonsingularity of $h = 1 / (k(1 + k^2))$, and four-term
  images `\eqref{eq:clkey}`: `clausenArgX1`, `clausenArgX2`, `clausenArgX3`, `clausenImageA1`,
  `clausenImageA2`, `clausen_printed_image_counterexample`, `clausenImageA1_mul_clausenImageA2`,
  `clausenImageA2_polar`
* Rational-angle characterization, infinitude, and Table 1 rational-$k^2$
  classification: `clausen_rational_angle_iff`, `infinite_clausen_rational_angle`,
  `clausen_rational_sq_iff`
* Master imaginary-axis Clausen identity: `clausen_master_identity`
* Display `\eqref{eq:cl13}` ($k = \sqrt{3}$, $\mathbb{Q}(\sqrt{13})$): `clausenZ13`,
  `clausen_relation_sqrt13`
* Display `\eqref{eq:cl7}` ($k = 1$, $\mathbb{Q}(\sqrt{7})$, Catalan's constant): `clausenZ7`,
  `clausen_relation_sqrt7`, `clausen_relation_sqrt7_catalan`, `clausen_relation_sqrt7_polylog_I`
* Third row of Table 1 (, $k = 1 / \sqrt{3}$, $\mathbb{Q}(\sqrt{5})$):
  `clausenZ5`, `clausen_relation_sqrt5`

## Formalization notes

In `arXiv:2608.23792v1`, lines 832–836 (`\eqref{eq:clkey}`), the prose writes
$A_j = (X_j - 2) / (X_j + 2)$ for the four-term images of $X_1 = 2 / (u - r)$ and
$X_2 = -2 / (u + r)$. Under that literal formula at $k = 1$, the product
$((X_1 - 2) / (X_1 + 2)) \cdot ((X_2 - 2) / (X_2 + 2))$ is purely real and does not equal
$(1 + i) / (1 - i) = i$ (`clausen_printed_image_counterexample`). The genuine four-term relation
(`\eqref{eq:fourterm}`) maps $X$ to $(1 - X) / (1 + X)$; taking $A_1 = (1 - X_1) / (1 + X_1)$ and
$A_2 = (1 + X_2) / (1 - X_2)$ satisfies $A_1 A_2 = (k + i) / (k - i) = e^{2i\arctan(1/k)}$
(`\eqref{eq:clkey}`) as well as Table 1, `\eqref{eq:cl13}`, and
`\eqref{eq:cl7}` with $z = A_2$.
-/

public section

namespace Papers.arxiv_2608_23792

open Complex Filter MultipleZeta PaperLib Set TauCeti.Polylog
open scoped Real Topology

/-! ### Classical Clausen Function $\mathrm{Cl}_2$ and Catalan's Constant Bridge -/

/-- Bridge between the canonical depth-$1$ weight-$2$ Clausen function `Real.multipleClausen [2]`
and the imaginary part of `TauCeti.Polylog.polylog 2` on the unit circle. -/
theorem multipleClausen_two_eq_im_polylog (θ : ℝ) :
    Real.multipleClausen [2] θ = (polylog 2 (Complex.exp (Complex.I * θ))).im := by
  have hev : Even ([2] : List ℕ).sum := by decide
  rw [Real.multipleClausen_of_even hev]
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp_I_mul_ofReal]
  have h := MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 hnorm
  simpa using congrArg Complex.im h

/-- Duplication relation for the weight-$2$ Clausen function:
$\mathrm{Cl}_2(\theta) + \mathrm{Cl}_2(\theta + \pi) = \frac{1}{2}\,\mathrm{Cl}_2(2\theta)$. -/
theorem multipleClausen_two_duplication (θ : ℝ) :
    Real.multipleClausen [2] θ + Real.multipleClausen [2] (θ + Real.pi) =
      (1 / 2 : ℝ) * Real.multipleClausen [2] (2 * θ) := by
  rw [multipleClausen_two_eq_im_polylog, multipleClausen_two_eq_im_polylog,
    multipleClausen_two_eq_im_polylog]
  have hexp_pi : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I, mul_neg_one]
  have hexp_two : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [hexp_pi, hexp_two]
  have hdup := congrArg Complex.im
    (polylog_two_add_polylog_two_neg (z := Complex.exp (Complex.I * (θ : ℂ)))
      (by rw [Complex.norm_exp_I_mul_ofReal]))
  simpa [Complex.add_im] using hdup

/-- Fourier sine series $\mathrm{Cl}_2(\theta) = \sum_{k=0}^\infty \sin((k+1)\theta)/(k+1)^2$. -/
theorem multipleClausen_two_eq_tsum_sin (θ : ℝ) :
    Real.multipleClausen [2] θ = ∑' k : ℕ, Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ 2) := by
  simpa using Real.multipleClausen_singleton (n := 2) (by decide) θ

/-- Odd symmetry $\mathrm{Cl}_2(-\theta) = -\mathrm{Cl}_2(\theta)$. -/
theorem multipleClausen_two_neg (θ : ℝ) :
    Real.multipleClausen [2] (-θ) = -Real.multipleClausen [2] θ := by
  simpa using Real.multipleClausen_neg [2] θ

/-- Vanishing $\mathrm{Cl}_2(0) = 0$. -/
theorem multipleClausen_two_zero : Real.multipleClausen [2] 0 = 0 := by
  simp

/-- Vanishing $\mathrm{Cl}_2(\pi) = 0$. -/
theorem multipleClausen_two_pi : Real.multipleClausen [2] Real.pi = 0 := by
  rw [multipleClausen_two_eq_im_polylog,
    show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I, polylog_two_neg_one]
  norm_cast

/-- Evaluation $\mathrm{Cl}_2(2\pi / 3) = \frac{2}{3}\,\mathrm{Cl}_2(\pi / 3)$. -/
theorem multipleClausen_two_two_pi_div_three :
    Real.multipleClausen [2] (2 * Real.pi / 3) =
      (2 / 3 : ℝ) * Real.multipleClausen [2] (Real.pi / 3) := by
  have hdup := multipleClausen_two_duplication (Real.pi / 3)
  have h1 : Real.pi / 3 + Real.pi = -(2 * Real.pi / 3) + 2 * Real.pi := by ring
  have h2 : 2 * (Real.pi / 3) = 2 * Real.pi / 3 := by ring
  rw [h1, Real.multipleClausen_add_two_pi, multipleClausen_two_neg, h2] at hdup
  linarith

/-- Evaluation $\mathrm{Cl}_2(4\pi / 3) = -\frac{2}{3}\,\mathrm{Cl}_2(\pi / 3)$. -/
theorem multipleClausen_two_four_pi_div_three :
    Real.multipleClausen [2] (4 * Real.pi / 3) =
      -(2 / 3 : ℝ) * Real.multipleClausen [2] (Real.pi / 3) := by
  rw [show 4 * Real.pi / 3 = -(2 * Real.pi / 3) + 2 * Real.pi by ring,
    Real.multipleClausen_add_two_pi, multipleClausen_two_neg,
    multipleClausen_two_two_pi_div_three]
  ring

/-- Bridge between $\mathrm{Cl}_2(\pi / 2)$ and $\mathrm{Im}\,\mathrm{Li}_2(i)$ (Catalan's
constant). -/
theorem multipleClausen_two_pi_div_two_eq_im_polylog_I :
    Real.multipleClausen [2] (Real.pi / 2) = (polylog 2 Complex.I).im := by
  rw [multipleClausen_two_eq_im_polylog]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I]
    simp
  rw [hexp]

/-- Bridge between $\mathrm{Cl}_2(\pi / 2)$ and the canonical Catalan constant
`DirichletBeta.catalanConstant`. -/
theorem multipleClausen_two_pi_div_two_eq_catalanConstant :
    Real.multipleClausen [2] (Real.pi / 2) = DirichletBeta.catalanConstant := by
  rw [multipleClausen_two_pi_div_two_eq_im_polylog_I,
    DirichletBeta.catalanConstant_eq_polylog_two_I_im]

/-- Alternating odd-square series representation for $\mathrm{Cl}_2(\pi / 2)$ (Catalan's
constant $G = \sum_{n=0}^\infty (-1)^n / (2n + 1)^2$). -/
theorem multipleClausen_two_pi_div_two_eq_tsum :
    Real.multipleClausen [2] (Real.pi / 2) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [multipleClausen_two_pi_div_two_eq_catalanConstant, DirichletBeta.catalanConstant_eq_tsum]

/-! ### Imaginary-Axis Parameters, Four-Term Images, and Rational-Angle Classification -/

/-- First antisymmetric-pair argument $X_1(k) = 2 / (ik - \sqrt{4 + 3k^2})$ on the imaginary
axis $u = ik$. -/
noncomputable def clausenArgX1 (k : ℝ) : ℂ :=
  2 / (Complex.I * (k : ℂ) - (Real.sqrt (4 + 3 * k ^ 2) : ℂ))

/-- Definitional unfolding of `clausenArgX1`. -/
theorem clausenArgX1_def (k : ℝ) :
    clausenArgX1 k = 2 / (Complex.I * (k : ℂ) - (Real.sqrt (4 + 3 * k ^ 2) : ℂ)) := by
  rfl

/-- Second antisymmetric-pair argument $X_2(k) = -2 / (ik + \sqrt{4 + 3k^2})$ on the imaginary
axis $u = ik$. -/
noncomputable def clausenArgX2 (k : ℝ) : ℂ :=
  -2 / (Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ))

/-- Definitional unfolding of `clausenArgX2`. -/
theorem clausenArgX2_def (k : ℝ) :
    clausenArgX2 k = -2 / (Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ)) := by
  rfl

/-- Third antisymmetric-pair argument $X_3(k) = -1 / (ik)$ on the imaginary axis $u = ik$. -/
noncomputable def clausenArgX3 (k : ℝ) : ℂ :=
  -1 / (Complex.I * (k : ℂ))

/-- Definitional unfolding of `clausenArgX3`. -/
theorem clausenArgX3_def (k : ℝ) :
    clausenArgX3 k = -1 / (Complex.I * (k : ℂ)) := by
  rfl

/-- Four-term image $A_1(k) = (1 - X_1(k)) / (1 + X_1(k))$ of $X_1(k)$. -/
noncomputable def clausenImageA1 (k : ℝ) : ℂ :=
  (1 - clausenArgX1 k) / (1 + clausenArgX1 k)

/-- Definitional unfolding of `clausenImageA1`. -/
theorem clausenImageA1_def (k : ℝ) :
    clausenImageA1 k = (1 - clausenArgX1 k) / (1 + clausenArgX1 k) := by
  rfl

/-- Four-term image $A_2(k) = (1 + X_2(k)) / (1 - X_2(k))$ of $-X_2(k)$. -/
noncomputable def clausenImageA2 (k : ℝ) : ℂ :=
  (1 + clausenArgX2 k) / (1 - clausenArgX2 k)

/-- Definitional unfolding of `clausenImageA2`. -/
theorem clausenImageA2_def (k : ℝ) :
    clausenImageA2 k = (1 + clausenArgX2 k) / (1 - clausenArgX2 k) := by
  rfl

/-- Positive imaginary points $u = ik$ ($k > 0$) lie in `blockDomain` and avoid the branch-cut
hyperbola $3(\mathrm{Re}\,u)^2 - (\mathrm{Im}\,u)^2 = 1$, with real nonsingular integral
parameter $h = i / (u(1 - u^2)) = 1 / (k(1 + k^2))$. -/
theorem imag_axis_mem_blockDomain_and_nonsingular {k : ℝ} (hk : 0 < k) :
    Complex.I * (k : ℂ) ∈ blockDomain ∧
      3 * (Complex.I * (k : ℂ)).re ^ 2 - (Complex.I * (k : ℂ)).im ^ 2 ≠ 1 ∧
      Complex.I / ((Complex.I * (k : ℂ)) * (1 - (Complex.I * (k : ℂ)) ^ 2)) =
        ((1 / (k * (1 + k ^ 2)) : ℝ) : ℂ) ∧
      (((1 / (k * (1 + k ^ 2)) : ℝ) : ℂ)) ∈ nonsingularDomainOmega := by
  have hu : Complex.I * (k : ℂ) ∈ blockDomain :=
    mem_blockDomain_iff.mpr ⟨by simp [hk], by simp⟩
  have hcut : 3 * (Complex.I * (k : ℂ)).re ^ 2 - (Complex.I * (k : ℂ)).im ^ 2 ≠ 1 := by
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im,
      sub_zero, Complex.mul_im, Complex.ofReal_re]
    nlinarith
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hk1 : (1 : ℂ) + (k : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (1 : ℝ) + k ^ 2 ≠ 0)
  have hh : Complex.I / ((Complex.I * (k : ℂ)) * (1 - (Complex.I * (k : ℂ)) ^ 2)) =
      ((1 / (k * (1 + k ^ 2)) : ℝ) : ℂ) := by
    rw [show 1 - (Complex.I * (k : ℂ)) ^ 2 = 1 + (k : ℂ) ^ 2 by
      rw [mul_pow, Complex.I_sq]; ring]
    push_cast
    field_simp [Complex.I_ne_zero, hk0, hk1]
  refine ⟨hu, hcut, hh, ?_⟩
  rw [← hh]
  exact div_cubicProfile_mem_nonsingularDomainOmega_of_im_ne_zero (by simp [hk.ne'])

/-- Specialization of the seven-block dilogarithm identity to the positive imaginary axis
$u = ik$ ($k > 0$), expressing $K(ik)$ in terms of $X_1(k)$, $X_2(k)$, and $X_3(k)$. -/
theorem block_identity_mul_I_ofReal {k : ℝ} (hk : 0 < k) :
    let u : ℂ := Complex.I * (k : ℂ)
    blockA u + blockB u + blockJ u + blockC u + blockH u + blockD u =
      (1 / 2 : ℂ) * (polylog 2 (clausenArgX1 k) - polylog 2 (-clausenArgX1 k)) -
        (1 / 2 : ℂ) * (polylog 2 (clausenArgX2 k) - polylog 2 (-clausenArgX2 k)) +
        (1 / 2 : ℂ) * (polylog 2 (clausenArgX3 k) - polylog 2 (-clausenArgX3 k)) := by
  dsimp only
  obtain ⟨hu, hcut, _, _⟩ := imag_axis_mem_blockDomain_and_nonsingular hk
  rw [block_identity hu hcut, blockK_def, radR_mul_I_ofReal hk, clausenArgX1_def,
    clausenArgX2_def, clausenArgX3_def]
  set r : ℂ := (Real.sqrt (4 + 3 * k ^ 2) : ℂ)
  set u : ℂ := Complex.I * (k : ℂ)
  have hx1 : 2 / (-r + u) = 2 / (u - r) := by congr 1; ring
  have hnx1 : 2 / (r - u) = -(2 / (u - r)) := by
    rw [← neg_div_neg_eq, show -(r - u) = u - r by ring, neg_div]
  have hx2 : -2 / (r + u) = -2 / (u + r) := by congr 1; ring
  have hnx2 : 2 / (r + u) = -(-2 / (u + r)) := by
    rw [show -2 / (u + r) = -(2 / (u + r)) by ring, neg_neg]; congr 1; ring
  have hnx3 : 1 / u = -(-1 / u) := by ring
  rw [hx1, hnx1, hx2, hnx2, hnx3]
  ring

/-- Complex conjugation symmetry $X_1(k) = \overline{X_2(k)}$ for all $k \in \mathbb{R}$. -/
theorem clausenArgX1_eq_conj_clausenArgX2 (k : ℝ) :
    clausenArgX1 k = starRingEnd ℂ (clausenArgX2 k) := by
  rw [clausenArgX2_def, clausenArgX1_def, map_div₀, map_neg, map_ofNat, map_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, ← neg_div_neg_eq]
  congr 1; ring

/-- Counterexample to the literal formula $A_j = (X_j - 2) / (X_j + 2)$ at $k = 1$: its product
is positive real (with zero imaginary part), whereas $(1 + i) / (1 - i) = i$ has imaginary
part $1$. -/
theorem clausen_printed_image_counterexample :
    ((clausenArgX1 1 - 2) / (clausenArgX1 1 + 2)) *
        ((clausenArgX2 1 - 2) / (clausenArgX2 1 + 2)) ≠
      (1 + Complex.I) / (1 - Complex.I) := by
  intro h
  set p2 : ℂ := (clausenArgX2 1 - 2) / (clausenArgX2 1 + 2)
  have hp1 : (clausenArgX1 1 - 2) / (clausenArgX1 1 + 2) = starRingEnd ℂ p2 := by
    dsimp [p2]
    rw [clausenArgX1_eq_conj_clausenArgX2 1, map_div₀, map_sub, map_add, map_ofNat]
  rw [hp1, Complex.conj_mul'] at h
  have him := congrArg Complex.im h
  have h_lhs : (((‖p2‖ : ℂ) ^ 2)).im = 0 := by norm_cast
  have h_rhs : ((1 + Complex.I) / (1 - Complex.I)).im = 1 := by
    have h1mI : (1 : ℂ) - Complex.I ≠ 0 := by
      intro hc
      have := congrArg Complex.im hc
      simp at this
    have hi : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
      rw [div_eq_iff h1mI]
      linear_combination Complex.I_sq
    rw [hi, Complex.I_im]
  rw [h_lhs, h_rhs] at him
  norm_num at him

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_four_add_three_sq_gt_two {k : ℝ} (hk : 0 < k) :
    2 < Real.sqrt (4 + 3 * k ^ 2) := by
  rw [← sqrt_four_eq_two]
  exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)

private lemma rad_denom_pos_ne_zero (k : ℝ) (c : ℝ) (hc : -2 < c) :
    ((Real.sqrt (4 + 3 * k ^ 2) + c : ℝ) : ℂ) + Complex.I * (k : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, Complex.zero_re] at hre
  have hk0 : k = 0 := by
    have him := congrArg Complex.im h
    simpa using him
  subst hk0
  rw [show (4 + 3 * (0 : ℝ) ^ 2) = 4 by norm_num, sqrt_four_eq_two] at hre
  linarith

/-- Explicit rationalized form of $A_2(k)$:
$A_2(k) = \frac{(\sqrt{4 + 3k^2} - 2) + ik}{(\sqrt{4 + 3k^2} + 2) + ik}$. -/
theorem clausenImageA2_eq (k : ℝ) :
    clausenImageA2 k =
      (((Real.sqrt (4 + 3 * k ^ 2) - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) /
        (((Real.sqrt (4 + 3 * k ^ 2) + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) := by
  rw [clausenImageA2_def, clausenArgX2_def]
  have hd1 : Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ) ≠ 0 := by
    simpa [add_comm] using rad_denom_pos_ne_zero k 0 (by norm_num)
  have hd2 : (((Real.sqrt (4 + 3 * k ^ 2) + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) ≠ 0 :=
    rad_denom_pos_ne_zero k 2 (by norm_num)
  push_cast
  field_simp [hd1, hd2]
  ring

/-- Conjugate-inverse symmetry $A_1(k) = \overline{A_2(k)}^{-1}$. -/
theorem clausenImageA1_eq_inv_conj_clausenImageA2 (k : ℝ) :
    clausenImageA1 k = (starRingEnd ℂ (clausenImageA2 k))⁻¹ := by
  rw [clausenImageA1_def, clausenImageA2_def, clausenArgX1_eq_conj_clausenArgX2,
    map_div₀, map_add, map_sub, map_one, inv_div]

private lemma rad_sub_two_mul_add_two_conj (k : ℝ) :
    ((((Real.sqrt (4 + 3 * k ^ 2) - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) *
      (((Real.sqrt (4 + 3 * k ^ 2) + 2 : ℝ) : ℂ) - Complex.I * (k : ℂ))) =
      4 * (k : ℂ) * ((k : ℂ) + Complex.I) := by
  have hr_sq : ((Real.sqrt (4 + 3 * k ^ 2) : ℂ)) ^ 2 = 4 + 3 * (k : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 + 3 * k ^ 2)
  push_cast
  linear_combination hr_sq - (k : ℂ) ^ 2 * Complex.I_sq

private lemma ofReal_add_I_eq_sqrt_mul_exp {k : ℝ} (hk : 0 < k) :
    (k : ℂ) + Complex.I =
      ((Real.sqrt (k ^ 2 + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.arctan (1 / k) : ℂ)) := by
  set θ : ℝ := Real.arctan (1 / k)
  have h1k2 : 1 + (1 / k) ^ 2 = (k ^ 2 + 1) / k ^ 2 := by field_simp [hk.ne']
  have hsqrt : Real.sqrt (1 + (1 / k) ^ 2) = Real.sqrt (k ^ 2 + 1) / k := by
    rw [h1k2, Real.sqrt_div (by positivity), Real.sqrt_sq hk.le]
  have hsq_ne : Real.sqrt (k ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcos : Real.cos θ = k / Real.sqrt (k ^ 2 + 1) := by
    rw [Real.cos_arctan, hsqrt]; field_simp [hk.ne', hsq_ne]
  have hsin : Real.sin θ = 1 / Real.sqrt (k ^ 2 + 1) := by
    rw [Real.sin_arctan, hsqrt]; field_simp [hk.ne', hsq_ne]
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I,
    hcos, hsin]
  apply Complex.ext <;> simp <;> field_simp [hsq_ne]

/-- Product relation for the four-term images $A_1(k)$ and $A_2(k)$: for every $k > 0$,
$A_1(k)\,A_2(k) = \frac{k + i}{k - i} = e^{2i\arctan(1/k)}$. -/
theorem clausenImageA1_mul_clausenImageA2 {k : ℝ} (hk : 0 < k) :
    clausenImageA1 k * clausenImageA2 k = ((k : ℂ) + Complex.I) / ((k : ℂ) - Complex.I) ∧
      ((k : ℂ) + Complex.I) / ((k : ℂ) - Complex.I) =
        Complex.exp (2 * Complex.I * (Real.arctan (1 / k) : ℂ)) := by
  set r : ℝ := Real.sqrt (4 + 3 * k ^ 2)
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  refine ⟨?_, ?_⟩
  · set num : ℂ := ((r - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)
    set den : ℂ := ((r + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)
    have hden_ne : den ≠ 0 := rad_denom_pos_ne_zero k 2 (by norm_num)
    have hden_conj_ne : starRingEnd ℂ den ≠ 0 := fun h0 ↦
      hden_ne (by simpa using congrArg (starRingEnd ℂ) h0)
    have hnum_conj_ne : starRingEnd ℂ num ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [num] at him
      linarith
    have hconj_den : starRingEnd ℂ den = ((r + 2 : ℝ) : ℂ) - Complex.I * (k : ℂ) := by
      dsimp [den]
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hprod1 : num * starRingEnd ℂ den = 4 * (k : ℂ) * ((k : ℂ) + Complex.I) := by
      rw [hconj_den]
      exact rad_sub_two_mul_add_two_conj k
    have hprod2 : den * starRingEnd ℂ num = 4 * (k : ℂ) * ((k : ℂ) - Complex.I) := by
      have hc := congrArg (starRingEnd ℂ) hprod1
      simp only [map_mul, map_add, map_ofNat, starRingEnd_self_apply, Complex.conj_I,
        Complex.conj_ofReal] at hc
      linear_combination hc
    have hdiv_swap :
        (starRingEnd ℂ num / starRingEnd ℂ den)⁻¹ * (num / den) =
          (num * starRingEnd ℂ den) / (den * starRingEnd ℂ num) := by
      field_simp [hden_ne, hden_conj_ne, hnum_conj_ne]
    rw [clausenImageA1_eq_inv_conj_clausenImageA2, clausenImageA2_eq,
      show (((Real.sqrt (4 + 3 * k ^ 2) - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) = num from rfl,
      show (((Real.sqrt (4 + 3 * k ^ 2) + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) = den from rfl,
      map_div₀, hdiv_swap, hprod1, hprod2]
    have h4k_ne : (4 : ℂ) * (k : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hk_ne
    exact mul_div_mul_left _ _ h4k_ne
  · have hpos := ofReal_add_I_eq_sqrt_mul_exp hk
    have hneg : (k : ℂ) - Complex.I =
        ((Real.sqrt (k ^ 2 + 1) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (Real.arctan (1 / k) : ℂ))) := by
      have hc := congrArg (starRingEnd ℂ) hpos
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj] at hc
      rw [sub_eq_add_neg, ← neg_mul]
      exact hc
    have hsq_ne : (((Real.sqrt (k ^ 2 + 1) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hpos, hneg, mul_div_mul_left _ _ hsq_ne, ← Complex.exp_sub]
    congr 1
    ring

/-- Polar decomposition of $z = A_2(k)$ for $k > 0$:
$A_2(k) = \frac{2 + k^2 - \sqrt{4 + 3k^2}}{k\sqrt{k^2 + 1}}\,e^{i\arctan(1/k)}$. -/
theorem clausenImageA2_polar {k : ℝ} (hk : 0 < k) :
    clausenImageA2 k =
      (((2 + k ^ 2 - Real.sqrt (4 + 3 * k ^ 2)) / (k * Real.sqrt (k ^ 2 + 1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.arctan (1 / k) : ℂ)) := by
  set r : ℝ := Real.sqrt (4 + 3 * k ^ 2)
  have hr_sq : r ^ 2 = 4 + 3 * k ^ 2 := Real.sq_sqrt (by positivity)
  have hsq_pos : 0 < Real.sqrt (k ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  set num : ℂ := ((r - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)
  set den : ℂ := ((r + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)
  set den_c : ℂ := ((r + 2 : ℝ) : ℂ) - Complex.I * (k : ℂ)
  have hden_ne : den ≠ 0 := rad_denom_pos_ne_zero k 2 (by norm_num)
  have hden_c_ne : den_c ≠ 0 := by
    intro h0
    have hcj : starRingEnd ℂ den = 0 := by
      dsimp [den, den_c] at h0 ⊢
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination h0
    exact hden_ne (by simpa using congrArg (starRingEnd ℂ) hcj)
  have hden_prod : den * den_c = ((4 * (2 + k ^ 2 + r) : ℝ) : ℂ) := by
    dsimp [den, den_c]
    have hr_sq_c : ((r : ℂ)) ^ 2 = 4 + 3 * (k : ℂ) ^ 2 := by exact_mod_cast hr_sq
    push_cast
    linear_combination hr_sq_c - (k : ℂ) ^ 2 * Complex.I_sq
  have hrat_real : (1 : ℝ) / (2 + k ^ 2 + r) = (2 + k ^ 2 - r) / (k ^ 2 * (k ^ 2 + 1)) := by
    have hd1 : 2 + k ^ 2 + r ≠ 0 := by positivity
    have hd2 : k ^ 2 * (k ^ 2 + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff hd1 hd2]
    nlinarith [hr_sq]
  have hstep1 : clausenImageA2 k =
      (((2 + k ^ 2 - r) / (k * (k ^ 2 + 1)) : ℝ) : ℂ) * ((k : ℂ) + Complex.I) := by
    rw [clausenImageA2_eq,
      show (((Real.sqrt (4 + 3 * k ^ 2) - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) = num from rfl,
      show (((Real.sqrt (4 + 3 * k ^ 2) + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) = den from rfl,
      ← mul_div_mul_right num den hden_c_ne, rad_sub_two_mul_add_two_conj k, hden_prod]
    have hcoeff : (4 : ℂ) * (k : ℂ) / ((4 * (2 + k ^ 2 + r) : ℝ) : ℂ) =
        (((2 + k ^ 2 - r) / (k * (k ^ 2 + 1)) : ℝ) : ℂ) := by
      have hreal : 4 * k / (4 * (2 + k ^ 2 + r)) = (2 + k ^ 2 - r) / (k * (k ^ 2 + 1)) := by
        calc 4 * k / (4 * (2 + k ^ 2 + r)) = k * (1 / (2 + k ^ 2 + r)) := by
              field_simp [show 2 + k ^ 2 + r ≠ 0 by positivity]
          _ = k * ((2 + k ^ 2 - r) / (k ^ 2 * (k ^ 2 + 1))) := by rw [hrat_real]
          _ = (2 + k ^ 2 - r) / (k * (k ^ 2 + 1)) := by
              field_simp [hk.ne', show k ^ 2 + 1 ≠ 0 by positivity]
      exact_mod_cast hreal
    rw [mul_div_right_comm, hcoeff]
  rw [hstep1, ofReal_add_I_eq_sqrt_mul_exp hk, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  have hsq1 : Real.sqrt (k ^ 2 + 1) ^ 2 = k ^ 2 + 1 := Real.sq_sqrt (by positivity)
  field_simp [hk.ne', hsq_pos.ne']
  linear_combination (2 + k ^ 2 - r) * hsq1

/-- Modulus, unit-interval bounds, and principal argument of $z = A_2(k)$ for $k > 0$. -/
theorem norm_and_arg_clausenImageA2 {k : ℝ} (hk : 0 < k) :
    ‖clausenImageA2 k‖ = (2 + k ^ 2 - Real.sqrt (4 + 3 * k ^ 2)) / (k * Real.sqrt (k ^ 2 + 1)) ∧
      ‖clausenImageA2 k‖ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Complex.arg (clausenImageA2 k) = Real.arctan (1 / k) := by
  set r : ℝ := Real.sqrt (4 + 3 * k ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 4 + 3 * k ^ 2 := Real.sq_sqrt (by positivity)
  have hnum_pos : 0 < 2 + k ^ 2 - r := by
    have hgt : r ^ 2 < (2 + k ^ 2) ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos hk) (by positivity : 0 < k ^ 2 + 1)]
    have hlt : r < 2 + k ^ 2 := by nlinarith [hr_pos]
    linarith
  have hden_pos : 0 < k * Real.sqrt (k ^ 2 + 1) :=
    mul_pos hk (Real.sqrt_pos.mpr (by positivity))
  set ρ : ℝ := (2 + k ^ 2 - r) / (k * Real.sqrt (k ^ 2 + 1))
  have hρ_pos : 0 < ρ := div_pos hnum_pos hden_pos
  have hnorm_eq : ‖clausenImageA2 k‖ = ρ := by
    rw [clausenImageA2_polar hk, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hnorm_lt_one : ‖clausenImageA2 k‖ < 1 := by
    rw [clausenImageA2_eq, norm_div]
    have hd_pos' : 0 < ‖(((r + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ))‖ :=
      norm_pos_iff.mpr (rad_denom_pos_ne_zero k 2 (by norm_num))
    rw [div_lt_one hd_pos', ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hn1 :
        Complex.normSq (((r - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) = (r - 2) ^ 2 + k ^ 2 := by
      simp [Complex.normSq_apply, sq]
    have hn2 :
        Complex.normSq (((r + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) = (r + 2) ^ 2 + k ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hn1, hn2]
    nlinarith
  have harg : Complex.arg (clausenImageA2 k) = Real.arctan (1 / k) := by
    rw [clausenImageA2_polar hk,
      show Complex.I * (Real.arctan (1 / k) : ℂ) = (Real.arctan (1 / k) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I (r := ρ) hρ_pos
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (1 / k), Real.pi_pos],
        by linarith [Real.arctan_lt_pi_div_two (1 / k), Real.pi_pos]⟩
  exact ⟨hnorm_eq, ⟨hnorm_eq ▸ hρ_pos, hnorm_lt_one⟩, harg⟩

/-- Rational-angle characterization for $k > 0$: $2\arctan(1/k) \in \mathbb{Q}\pi$ if and only if
$\arctan(1/k) \in \mathbb{Q}\pi$, if and only if $k = 1 / \tan(r\pi)$ for some rational
$r \in (0, 1/2)$. -/
theorem clausen_rational_angle_iff {k : ℝ} (hk : 0 < k) :
    ((∃ q : ℚ, 2 * Real.arctan (1 / k) = (q : ℝ) * Real.pi) ↔
        ∃ r : ℚ, Real.arctan (1 / k) = (r : ℝ) * Real.pi) ∧
      ((∃ r : ℚ, Real.arctan (1 / k) = (r : ℝ) * Real.pi) ↔
        ∃ r : ℚ, (r : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ k = 1 / Real.tan ((r : ℝ) * Real.pi)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq⟩
    exact ⟨q / 2, by push_cast; linarith⟩
  · rintro ⟨r, hr⟩
    exact ⟨2 * r, by push_cast; linarith⟩
  · rintro ⟨r, hr⟩
    have hpos : 0 < Real.arctan (1 / k) := Real.arctan_pos.mpr (one_div_pos.mpr hk)
    have hlt : Real.arctan (1 / k) < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / k)
    have hr0 : 0 < (r : ℝ) := by
      rw [hr] at hpos
      exact pos_of_mul_pos_left hpos Real.pi_pos.le
    have hrhalf : (r : ℝ) < 1 / 2 := by
      rw [hr] at hlt
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have htan : Real.tan ((r : ℝ) * Real.pi) = 1 / k := by
      rw [← hr, Real.tan_arctan]
    exact ⟨r, ⟨hr0, hrhalf⟩, by rw [htan, one_div_one_div]⟩
  · rintro ⟨r, ⟨hr0, hrhalf⟩, rfl⟩
    have hangle0 : 0 < (r : ℝ) * Real.pi := mul_pos hr0 Real.pi_pos
    have hangle_lt : (r : ℝ) * Real.pi < Real.pi / 2 := by
      have hpi := Real.pi_pos
      nlinarith
    refine ⟨r, ?_⟩
    rw [one_div_one_div]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hangle_lt

/-- There are infinitely many $k > 0$ for which $\arctan(1/k)$ is a rational multiple of $\pi$. -/
theorem infinite_clausen_rational_angle :
    {k : ℝ | 0 < k ∧ ∃ r : ℚ, Real.arctan (1 / k) = (r : ℝ) * Real.pi}.Infinite := by
  let f : ℕ → ℝ := fun n ↦ 1 / Real.tan (((1 / (n + 3 : ℚ) : ℚ) : ℝ) * Real.pi)
  refine Set.infinite_of_injective_forall_mem ?_ (f := f) ?_
  · intro m n hmn
    have angle_bounds : ∀ j : ℕ,
        0 < (((1 / (j + 3 : ℚ) : ℚ) : ℝ) * Real.pi) ∧
          (((1 / (j + 3 : ℚ) : ℚ) : ℝ) * Real.pi) < Real.pi / 2 := by
      intro j
      have hj : (2 : ℝ) < (j : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hq : ((1 / (j + 3 : ℚ) : ℚ) : ℝ) = 1 / ((j : ℝ) + 3) := by push_cast; rfl
      rw [hq]
      refine ⟨mul_pos (by positivity) Real.pi_pos, ?_⟩
      rw [div_mul_eq_mul_div, one_mul]
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hj
    have htan_eq : Real.tan (((1 / (m + 3 : ℚ) : ℚ) : ℝ) * Real.pi) =
        Real.tan (((1 / (n + 3 : ℚ) : ℚ) : ℝ) * Real.pi) := by
      dsimp [f] at hmn
      simpa only [one_div, inv_inj] using hmn
    have harg_eq : (((1 / (m + 3 : ℚ) : ℚ) : ℝ) * Real.pi) =
        (((1 / (n + 3 : ℚ) : ℚ) : ℝ) * Real.pi) := by
      have h1 := Real.arctan_tan (by linarith [(angle_bounds m).1, Real.pi_pos]) (angle_bounds m).2
      have h2 := Real.arctan_tan (by linarith [(angle_bounds n).1, Real.pi_pos]) (angle_bounds n).2
      rw [← h1, ← h2, htan_eq]
    have hrat_eq : ((m : ℝ) + 3)⁻¹ = ((n : ℝ) + 3)⁻¹ := by
      have h := mul_right_cancel₀ Real.pi_ne_zero harg_eq
      simpa using h
    have hmn_real : (m : ℝ) + 3 = (n : ℝ) + 3 := inv_inj.mp hrat_eq
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  · intro n
    have hq : ((1 / (n + 3 : ℚ) : ℚ) : ℝ) = 1 / ((n : ℝ) + 3) := by push_cast; rfl
    have hr_mem : ((1 / (n + 3 : ℚ) : ℚ) : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      rw [hq]
      refine ⟨by positivity, ?_⟩
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have htan_pos : 0 < Real.tan (((1 / (n + 3 : ℚ) : ℚ) : ℝ) * Real.pi) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos hr_mem.1 Real.pi_pos)
        (by nlinarith [hr_mem.2, Real.pi_pos])
    have hk_pos : 0 < f n := one_div_pos.mpr htan_pos
    exact ⟨hk_pos, (clausen_rational_angle_iff hk_pos).2.mpr ⟨1 / (n + 3 : ℚ), hr_mem, rfl⟩⟩

/-- Classification of all $k > 0$ with $\arctan(1/k) \in \mathbb{Q}\pi$ and $k^2 \in \mathbb{Q}$
via Niven's theorem: the unique solutions are $k \in \{\sqrt{3}, 1, 1 / \sqrt{3}\}$. -/
theorem clausen_rational_sq_iff {k : ℝ} (hk : 0 < k) :
    ((∃ r : ℚ, Real.arctan (1 / k) = (r : ℝ) * Real.pi) ∧ ∃ q : ℚ, k ^ 2 = (q : ℝ)) ↔
      k = Real.sqrt 3 ∨ k = 1 ∨ k = 1 / Real.sqrt 3 := by
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨q, hq⟩⟩
    set α : ℝ := Real.arctan (1 / k)
    have hcos_α : Real.cos α = k / Real.sqrt (k ^ 2 + 1) := by
      have h1k2 : 1 + (1 / k) ^ 2 = (k ^ 2 + 1) / k ^ 2 := by field_simp [hk.ne']
      rw [Real.cos_arctan, h1k2, Real.sqrt_div (by positivity), Real.sqrt_sq hk.le]
      field_simp [hk.ne', (Real.sqrt_pos.mpr (by positivity : 0 < k ^ 2 + 1)).ne']
    have hcos_2α : Real.cos (2 * α) = (k ^ 2 - 1) / (k ^ 2 + 1) := by
      rw [Real.cos_two_mul, hcos_α, div_pow, Real.sq_sqrt (by positivity)]
      field_simp [show k ^ 2 + 1 ≠ 0 by positivity]
      ring
    have hq_rat : ∃ c : ℚ, Real.cos (2 * α) = (c : ℝ) :=
      ⟨(q - 1) / (q + 1), by rw [hcos_2α, hq]; push_cast; rfl⟩
    have hniven := niven ⟨2 * r, by push_cast; linarith [hr]⟩ hq_rat
    have hgt_m1 : -1 < Real.cos (2 * α) := by
      rw [hcos_2α]
      have hden : 0 < k ^ 2 + 1 := by positivity
      rw [lt_div_iff₀ hden]
      nlinarith [sq_pos_of_pos hk]
    have hlt_1 : Real.cos (2 * α) < 1 := by
      rw [hcos_2α]
      have hden : 0 < k ^ 2 + 1 := by positivity
      rw [div_lt_one hden]
      linarith
    have hden_ne : k ^ 2 + 1 ≠ 0 := by positivity
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hniven
    rcases hniven with h | h | h | h | h
    · linarith
    · right; right
      rw [hcos_2α] at h
      have hk2 : k ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        field_simp [hden_ne] at h
        linarith
      exact (sq_eq_sq₀ hk.le (by positivity)).mp hk2
    · right; left
      rw [hcos_2α] at h
      have hk2 : k ^ 2 = 1 ^ 2 := by
        field_simp [hden_ne] at h
        linarith
      exact (sq_eq_sq₀ hk.le zero_le_one).mp hk2
    · left
      rw [hcos_2α] at h
      have hk2 : k ^ 2 = (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        field_simp [hden_ne] at h
        linarith
      exact (sq_eq_sq₀ hk.le (Real.sqrt_nonneg 3)).mp hk2
    · linarith
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨1 / 6, ?_⟩, ⟨3, by norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩⟩
      rw [← Real.tan_pi_div_six,
        Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      push_cast; ring
    · refine ⟨⟨1 / 4, ?_⟩, ⟨1, by norm_num⟩⟩
      rw [one_div_one, Real.arctan_one]
      push_cast; ring
    · refine ⟨⟨1 / 3, ?_⟩, ⟨1 / 3, ?_⟩⟩
      · rw [one_div_one_div, ← Real.tan_pi_div_three,
          Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
        push_cast; ring
      · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        push_cast; ring

/-! ### Master Imaginary-Axis Clausen Identity -/

private lemma blockK_mul_I_eq_six_terms {k : ℝ} (hk : 0 < k) :
    let z : ℂ := clausenImageA2 k
    let w : ℂ := ((k : ℂ) - Complex.I) / ((k : ℂ) + Complex.I)
    blockK (Complex.I * (k : ℂ)) =
      polylog 2 (1 - starRingEnd ℂ z) + polylog 2 ((z - 1) / z) - polylog 2 (1 - w) +
        (1 / 4 : ℂ) * Complex.log z⁻¹ ^ 2 + (1 / 4 : ℂ) * Complex.log (starRingEnd ℂ z) ^ 2 -
        (1 / 4 : ℂ) * Complex.log w ^ 2 := by
  dsimp only
  set R : ℂ := ((Real.sqrt (4 + 3 * k ^ 2) : ℝ) : ℂ)
  set U : ℂ := Complex.I * (k : ℂ)
  set z : ℂ := clausenImageA2 k
  set w : ℂ := ((k : ℂ) - Complex.I) / ((k : ℂ) + Complex.I)
  have hu : U ∈ blockDomain := (imag_axis_mem_blockDomain_and_nonsingular hk).1
  have hr_k : radR U = R := radR_mul_I_ofReal hk
  have hmain := blockM_add_recombLogJC_add_recombLogHD_eq_blockK hu
  set z1 : ℂ := (R - U + 2) / 4
  set z2 : ℂ := (-R - U + 2) / 4
  set z3 : ℂ := (1 - U) / 2
  set wp : ℂ := (R + U + 2) / 4
  set nwm : ℂ := (R + U - 2) / 4
  set vp : ℂ := (-R + U + 2) / 4
  set nvm : ℂ := (-R + U - 2) / 4
  have hwp_im : 0 < wp.im := by simp [wp, R, U, Complex.div_ofNat_im]; linarith
  have hnwm_im : 0 < nwm.im := by simp [nwm, R, U, Complex.div_ofNat_im]; linarith
  have hvp_im : 0 < vp.im := by simp [vp, R, U, Complex.div_ofNat_im]; linarith
  have hnvm_im : 0 < nvm.im := by simp [nvm, R, U, Complex.div_ofNat_im]; linarith
  have hz3_im : z3.im < 0 := by simp [z3, U, Complex.div_ofNat_im]; linarith
  have hnz1 : -z1 = nvm := by dsimp [z1, nvm]; ring
  have hnz2 : -z2 = nwm := by dsimp [z2, nwm]; ring
  have eq1 := polylog_two_add_polylog_two_inv (z := z1) (by rw [hnz1]; exact Or.inr hnvm_im.ne')
  have eq2 := polylog_two_add_polylog_two_inv (z := z2) (by rw [hnz2]; exact Or.inr hnwm_im.ne')
  have eq3 := polylog_two_add_polylog_two_inv (z := z3)
    (Or.inr (by rw [Complex.neg_im, neg_ne_zero]; exact hz3_im.ne))
  rw [hnz1, show z1⁻¹ = 4 / (R - U + 2) by dsimp [z1]; rw [inv_div]] at eq1
  rw [hnz2, show z2⁻¹ = 4 / (-R - U + 2) by dsimp [z2]; rw [inv_div]] at eq2
  rw [log_neg_of_im_neg hz3_im, show z3⁻¹ = 2 / (1 - U) by dsimp [z3]; rw [inv_div]] at eq3
  have hnwm_inv_im : (nwm⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnwm_im)
      (Complex.normSq_pos.mpr fun h ↦ hnwm_im.ne' (by simp [h]))
  have hnvm_inv_im : (nvm⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnvm_im)
      (Complex.normSq_pos.mpr fun h ↦ hnvm_im.ne' (by simp [h]))
  have hnwm1_ne : R + U - 2 ≠ 0 := fun h ↦
    hnwm_im.ne' (by dsimp [nwm]; rw [h, zero_div, Complex.zero_im])
  have hnvm1_ne : -R + U - 2 ≠ 0 := fun h ↦
    hnvm_im.ne' (by dsimp [nvm]; rw [h, zero_div, Complex.zero_im])
  have hlog_wn : Complex.log (1 + 4 / (R + U - 2)) = Complex.log wp - Complex.log nwm := by
    rw [show 1 + 4 / (R + U - 2) = wp * nwm⁻¹ by
        dsimp [wp, nwm]; rw [inv_div]; field_simp [hnwm1_ne]; ring,
      log_mul_of_im_pos_neg hwp_im hnwm_inv_im,
      Complex.log_inv nwm (Complex.slitPlane_arg_ne_pi (Or.inr hnwm_im.ne'))]
    ring
  have hlog_vn : Complex.log (1 + 4 / (-R + U - 2)) = Complex.log vp - Complex.log nvm := by
    rw [show 1 + 4 / (-R + U - 2) = vp * nvm⁻¹ by
        dsimp [vp, nvm]; rw [inv_div]; field_simp [hnvm1_ne]; ring,
      log_mul_of_im_pos_neg hvp_im hnvm_inv_im,
      Complex.log_inv nvm (Complex.slitPlane_arg_ne_pi (Or.inr hnvm_im.ne'))]
    ring
  have hu1_ne : U - 1 ≠ 0 := fun h ↦ hk.ne' (by simpa [U] using congrArg Complex.im h)
  have hlog_u : Complex.log (1 + 2 / (U - 1)) =
      Complex.log ((U + 1) / 2) - Complex.log z3 - (Real.pi : ℂ) * Complex.I := by
    rw [show 1 + 2 / (U - 1) = (U + 1) / (U - 1) by field_simp [hu1_ne]; ring]
    exact log_add_one_div_sub_one (by simp [U, hk])
  have hblockK_raw : blockK U =
      polylog 2 (4 / (R - U + 2)) + polylog 2 (4 / (-R - U + 2)) - polylog 2 (2 / (1 - U)) +
        (1 / 4 : ℂ) * Complex.log (1 + 4 / (R + U - 2)) ^ 2 +
        (1 / 4 : ℂ) * Complex.log (1 + 4 / (-R + U - 2)) ^ 2 -
        (1 / 4 : ℂ) * Complex.log (1 + 2 / (U - 1)) ^ 2 := by
    rw [blockM_def, recombLogJC_def, recombLogHD_def, hr_k] at hmain
    dsimp only [z1, z2, z3, wp, nwm, vp, nvm] at eq1 eq2 eq3
    rw [hlog_wn, hlog_vn, hlog_u]
    dsimp only [z3, wp, nwm, vp, nvm]
    linear_combination -hmain - eq1 - eq2 + eq3 - (1 / 4 : ℂ) * (Real.pi : ℂ) ^ 2 * Complex.I_sq
  have hwp1_ne : R + U + 2 ≠ 0 := fun h ↦
    hwp_im.ne' (by dsimp [wp]; rw [h, zero_div, Complex.zero_im])
  have hrmu2_ne : R - U + 2 ≠ 0 := fun h ↦
    hnvm_im.ne' (by dsimp [nvm]; rw [show -R + U - 2 = -(R - U + 2) by ring, h]; simp)
  have hz_eq : z = (R + U - 2) / (R + U + 2) := by
    dsimp [z, R, U]; rw [clausenImageA2_eq]; push_cast; congr 1 <;> ring
  have hzc_eq : starRingEnd ℂ z = (R - U - 2) / (R - U + 2) := by
    rw [hz_eq, map_div₀]; dsimp [R, U]
    simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    congr 1 <;> ring
  have h1mzc : 4 / (R - U + 2) = 1 - starRingEnd ℂ z := by
    rw [hzc_eq]; field_simp [hrmu2_ne]; ring
  have hzm1_div_z : 4 / (-R - U + 2) = (z - 1) / z := by
    rw [hz_eq, show -R - U + 2 = -(R + U - 2) by ring]; field_simp [hnwm1_ne, hwp1_ne]; ring
  have hk_add_I_ne : (k : ℂ) + Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have h1mu_ne : 1 - U ≠ 0 := fun h ↦ hu1_ne (by linear_combination -h)
  have hw_eq : 1 + 2 / (U - 1) = w := by
    have hu1_raw : Complex.I * (k : ℂ) - 1 ≠ 0 := hu1_ne
    dsimp [U, w]; field_simp [hu1_raw, hk_add_I_ne]
    linear_combination 2 * (k : ℂ) * Complex.I_sq
  have h1mw : 2 / (1 - U) = 1 - w := by rw [← hw_eq]; field_simp [hu1_ne, h1mu_ne]; ring
  have hz_inv : 1 + 4 / (R + U - 2) = z⁻¹ := by rw [hz_eq, inv_div]; field_simp [hnwm1_ne]; ring
  have hzc_arg : 1 + 4 / (-R + U - 2) = starRingEnd ℂ z := by
    rw [hzc_eq, show -R + U - 2 = -(R - U + 2) by ring]; field_simp [hrmu2_ne]; ring
  rw [hblockK_raw, h1mzc, hzm1_div_z, h1mw, hz_inv, hzc_arg, hw_eq]

private lemma clausenImageA2_im_pos {k : ℝ} (hk : 0 < k) :
    0 < (clausenImageA2 k).im := by
  have hρ : 0 < (2 + k ^ 2 - Real.sqrt (4 + 3 * k ^ 2)) / (k * Real.sqrt (k ^ 2 + 1)) := by
    obtain ⟨h1, h2, _⟩ := norm_and_arg_clausenImageA2 hk; linarith [h2.1]
  have hθ0 : 0 < Real.arctan (1 / k) := Real.arctan_pos.mpr (one_div_pos.mpr hk)
  have hθ_pi : Real.arctan (1 / k) < Real.pi :=
    lt_trans (Real.arctan_lt_pi_div_two _) (by linarith [Real.pi_pos])
  rw [clausenImageA2_polar hk,
    show Complex.I * (Real.arctan (1 / k) : ℂ) = (Real.arctan (1 / k) : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, zero_mul]
  exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ_pi)

private lemma arg_mem_Ico_of_re_pos_im_nonneg {z : ℂ} (hre : 0 < z.re) (him : 0 ≤ z.im) :
    0 ≤ z.arg ∧ z.arg < Real.pi / 2 :=
  ⟨Complex.arg_nonneg_iff.mpr him, Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩

private lemma clausen_log_combination {k : ℝ} (hk : 0 < k) :
    let z : ℂ := clausenImageA2 k
    let θ : ℝ := Real.arctan (1 / k)
    (Complex.log z *
        (Complex.log ((1 + z) / (1 - z)) - 2 * Complex.log (1 - z) +
          (1 / 2 : ℂ) * Complex.log z)).im -
      θ * Real.log k + 2 * θ * Real.log (2 / Real.sqrt (k ^ 2 + 1)) =
      (Real.pi / 2 - θ) * Real.log ‖z‖ := by
  dsimp only
  set z : ℂ := clausenImageA2 k
  set θ : ℝ := Real.arctan (1 / k)
  set r : ℝ := Real.sqrt (4 + 3 * k ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 4 + 3 * k ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨hnorm_eq, hnorm_mem, harg_z⟩ := norm_and_arg_clausenImageA2 hk
  change ‖z‖ = (2 + k ^ 2 - r) / (k * Real.sqrt (k ^ 2 + 1)) at hnorm_eq
  change ‖z‖ ∈ Set.Ioo (0 : ℝ) 1 at hnorm_mem
  change z.arg = θ at harg_z
  set a : ℂ := (r : ℂ) + Complex.I * (k : ℂ)
  set b : ℂ := ((r + 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)
  have ha_re : 0 < a.re := by simp [a, hr_pos]
  have ha_im : 0 ≤ a.im := by simp [a, hk.le]
  have hb_re : 0 < b.re := by simp [b]; linarith
  have hb_im : 0 ≤ b.im := by simp [b, hk.le]
  have ha_ne : a ≠ 0 := fun h ↦ ha_re.ne' (by simp [h])
  have hb_ne : b ≠ 0 := fun h ↦ hb_re.ne' (by simp [h])
  have hz_ab : z = (((r - 2 : ℝ) : ℂ) + Complex.I * (k : ℂ)) / b := by
    dsimp [z, b]; exact clausenImageA2_eq k
  have h1mz : 1 - z = ((4 : ℝ) : ℂ) * b⁻¹ := by
    rw [hz_ab, one_sub_div hb_ne]; dsimp [b]; push_cast; ring
  have h1pz_div_1mz : (1 + z) / (1 - z) = ((1 / 2 : ℝ) : ℂ) * a := by
    have h1pz : 1 + z = 2 * a / b := by
      rw [hz_ab, one_add_div hb_ne]; dsimp [a, b]; push_cast; ring
    rw [h1pz, h1mz]; push_cast; field_simp [hb_ne]; ring
  have hlog_1mz : Complex.log (1 - z) = ((2 * Real.log 2 : ℝ) : ℂ) - Complex.log b := by
    rw [h1mz, Complex.log_ofReal_mul (by norm_num) (inv_ne_zero hb_ne),
      Complex.log_inv b (Complex.slitPlane_arg_ne_pi (Or.inl hb_re)),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hlog_quo : Complex.log ((1 + z) / (1 - z)) =
      -((Real.log 2 : ℝ) : ℂ) + Complex.log a := by
    rw [h1pz_div_1mz, Complex.log_ofReal_mul (by norm_num) ha_ne, one_div, Real.log_inv]
    push_cast; ring
  have ha_arg := arg_mem_Ico_of_re_pos_im_nonneg ha_re ha_im
  have hb_arg := arg_mem_Ico_of_re_pos_im_nonneg hb_re hb_im
  have hlog_ab : Complex.log (a * b) = Complex.log a + Complex.log b :=
    Complex.log_mul ha_ne hb_ne ⟨by linarith [Real.pi_pos], by linarith⟩
  have hab_re : 0 < (a * b).re := by
    have hre : (a * b).re = r * (r + 2) - k ^ 2 := by simp [a, b, sq]
    rw [hre]; nlinarith [hr_sq]
  have hab_im : 0 ≤ (a * b).im := by
    have him : (a * b).im = k * (2 * r + 2) := by simp [a, b]; ring
    rw [him]; positivity
  have hab_arg := arg_mem_Ico_of_re_pos_im_nonneg hab_re hab_im
  have hlog_abb : Complex.log (a * b * b) = Complex.log a + 2 * Complex.log b := by
    rw [Complex.log_mul (mul_ne_zero ha_ne hb_ne) hb_ne
      ⟨by linarith [Real.pi_pos], by linarith⟩, hlog_ab]
    ring
  have habb_eq : a * b * b = ((8 * (2 + k ^ 2 + r) : ℝ) : ℂ) * (1 + Complex.I * (k : ℂ)) := by
    have hr_mul : r * r = 4 + 3 * (k * k) := by simpa [sq] using hr_sq
    have hr3 : r * (r * r) = r * (4 + 3 * (k * k)) := by rw [hr_mul]
    apply Complex.ext <;> simp [a, b, sq] <;> nlinarith [hr_mul, hr3]
  have h1pIk_polar : 1 + Complex.I * (k : ℂ) =
      ((Real.sqrt (k ^ 2 + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 2 - θ : ℝ) : ℂ)) := by
    have hc := congrArg (starRingEnd ℂ) (ofReal_add_I_eq_sqrt_mul_exp hk)
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj] at hc
    have hmul : 1 + Complex.I * (k : ℂ) = Complex.I * ((k : ℂ) + -Complex.I) := by
      linear_combination Complex.I_sq
    have hI_exp : Complex.I = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I]; simp
    rw [hmul, hc]
    nth_rw 1 [hI_exp]
    rw [← mul_left_comm, ← Complex.exp_add]
    congr 2
    change Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + -Complex.I * (θ : ℂ) =
      Complex.I * ((Real.pi / 2 - θ : ℝ) : ℂ)
    push_cast; ring
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr (one_div_pos.mpr hk)
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / k)
  have hlog_1pIk : Complex.log (1 + Complex.I * (k : ℂ)) =
      ((Real.log (Real.sqrt (k ^ 2 + 1)) : ℝ) : ℂ) +
        Complex.I * ((Real.pi / 2 - θ : ℝ) : ℂ) := by
    rw [h1pIk_polar, Complex.log_ofReal_mul (Real.sqrt_pos.mpr (by positivity))
      (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  have h1pIk_ne : 1 + Complex.I * (k : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hlog_abb_val : Complex.log (a * b * b) =
      ((Real.log (8 * (2 + k ^ 2 + r)) + Real.log (Real.sqrt (k ^ 2 + 1)) : ℝ) : ℂ) +
        Complex.I * ((Real.pi / 2 - θ : ℝ) : ℂ) := by
    rw [habb_eq, Complex.log_ofReal_mul (by positivity) h1pIk_ne, hlog_1pIk]; push_cast; ring
  have h2k_eq : 2 + k ^ 2 + r = k * Real.sqrt (k ^ 2 + 1) / ‖z‖ := by
    have hprod : (2 + k ^ 2 + r) * (2 + k ^ 2 - r) = k ^ 2 * (k ^ 2 + 1) := by nlinarith [hr_sq]
    have hsq_1 : Real.sqrt (k ^ 2 + 1) ^ 2 = k ^ 2 + 1 := Real.sq_sqrt (by positivity)
    rw [eq_div_iff hnorm_mem.1.ne', hnorm_eq]
    field_simp [hk.ne', (Real.sqrt_pos.mpr (by positivity : 0 < k ^ 2 + 1)).ne']
    nlinarith [hprod, hsq_1]
  have hlog_z : Complex.log z = ((Real.log ‖z‖ : ℝ) : ℂ) + Complex.I * (θ : ℂ) := by
    rw [← Complex.log_re, ← harg_z, ← Complex.log_im, mul_comm Complex.I]
    exact (Complex.re_add_im (Complex.log z)).symm
  have hreal_logs :
      -5 * Real.log 2 + Real.log (8 * (2 + k ^ 2 + r)) + Real.log (Real.sqrt (k ^ 2 + 1)) +
          (1 / 2 : ℝ) * Real.log ‖z‖ =
        Real.log k - 2 * Real.log (2 / Real.sqrt (k ^ 2 + 1)) -
          (1 / 2 : ℝ) * Real.log ‖z‖ := by
    have hsq_pos : 0 < Real.sqrt (k ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [h2k_eq, show (8 : ℝ) * (k * Real.sqrt (k ^ 2 + 1) / ‖z‖) =
        2 ^ 3 * k * Real.sqrt (k ^ 2 + 1) / ‖z‖ by ring,
      Real.log_div (by positivity) hnorm_mem.1.ne', Real.log_mul (by positivity) hsq_pos.ne',
      Real.log_mul (by positivity) hk.ne', Real.log_pow, Real.log_div (by norm_num) hsq_pos.ne']
    push_cast; ring
  have hw_comb :
      Complex.log ((1 + z) / (1 - z)) - 2 * Complex.log (1 - z) + (1 / 2 : ℂ) * Complex.log z =
        ((Real.log k - 2 * Real.log (2 / Real.sqrt (k ^ 2 + 1)) -
            (1 / 2 : ℝ) * Real.log ‖z‖ : ℝ) : ℂ) +
          Complex.I * ((Real.pi / 2 - (1 / 2 : ℝ) * θ : ℝ) : ℂ) := by
    rw [hlog_quo, hlog_1mz]
    have hlin : -((Real.log 2 : ℝ) : ℂ) + Complex.log a -
        2 * (((2 * Real.log 2 : ℝ) : ℂ) - Complex.log b) + (1 / 2 : ℂ) * Complex.log z =
        ((-5 * Real.log 2 : ℝ) : ℂ) + (Complex.log a + 2 * Complex.log b) +
          (1 / 2 : ℂ) * Complex.log z := by push_cast; ring
    rw [hlin, ← hlog_abb, hlog_abb_val, hlog_z]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.one_re,
        Complex.div_ofNat_re, Complex.one_im, Complex.div_ofNat_im]
      linarith [hreal_logs]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_re, zero_add, Complex.one_re,
        Complex.div_ofNat_re, Complex.one_im, Complex.div_ofNat_im]
      ring
  rw [hw_comb, hlog_z]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Master imaginary-axis Clausen identity: for every $k > 0$, with $z = A_2(k)$,
$3\,\mathrm{Im}\,\mathrm{Li}_2(z) - \mathrm{Im}\,\mathrm{Li}_2(-z) =
2\,\mathrm{Cl}_2(2\arctan(1/k)) - \frac{1}{4}\,\mathrm{Cl}_2(4\arctan(1/k)) +
\bigl(\frac{\pi}{2} - \arctan(1/k)\bigr)\log\|z\|$. -/
theorem clausen_master_identity {k : ℝ} (hk : 0 < k) :
    3 * (polylog 2 (clausenImageA2 k)).im - (polylog 2 (-clausenImageA2 k)).im =
      2 * Real.multipleClausen [2] (2 * Real.arctan (1 / k)) -
        (1 / 4 : ℝ) * Real.multipleClausen [2] (4 * Real.arctan (1 / k)) +
        (Real.pi / 2 - Real.arctan (1 / k)) * Real.log ‖clausenImageA2 k‖ := by
  set z : ℂ := clausenImageA2 k
  set θ : ℝ := Real.arctan (1 / k)
  set w : ℂ := ((k : ℂ) - Complex.I) / ((k : ℂ) + Complex.I)
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr (one_div_pos.mpr hk)
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two (1 / k)
  have hz_im : 0 < z.im := clausenImageA2_im_pos hk
  have hz_slit : z ∈ Complex.slitPlane := Or.inr hz_im.ne'
  have h1mz_slit : 1 - z ∈ Complex.slitPlane := Or.inr (by simp [Complex.sub_im, hz_im.ne'])
  have hw_exp : w = Complex.exp (Complex.I * ((-2 * θ : ℝ) : ℂ)) := by
    have hinv := (clausenImageA1_mul_clausenImageA2 hk).2
    dsimp [w]; rw [← inv_div, hinv, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hw_im : w.im < 0 := by
    rw [hw_exp, show Complex.I * ((-2 * θ : ℝ) : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_im, show -2 * θ = -(2 * θ) by ring, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw_slit : w ∈ Complex.slitPlane := Or.inr hw_im.ne
  have h1mw_slit : 1 - w ∈ Complex.slitPlane := Or.inr (by simp [Complex.sub_im, hw_im.ne])
  have hlog_w : Complex.log w = Complex.I * ((-2 * θ : ℝ) : ℂ) := by
    rw [hw_exp, Complex.log_exp (by simp; linarith) (by simp; linarith)]
  have h1mw_norm : ‖1 - w‖ = 2 / Real.sqrt (k ^ 2 + 1) := by
    have hkI_ne : (k : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this
    have h1mw_eq : 1 - w = (2 * Complex.I) / ((k : ℂ) + Complex.I) := by
      dsimp [w]; field_simp [hkI_ne]; ring
    rw [h1mw_eq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      ofReal_add_I_eq_sqrt_mul_exp hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_I_mul_ofReal, mul_one]
  have h_landen_z := polylog_two_add_polylog_two_div_sub_one (w := 1 - z) (by simpa using hz_slit)
  rw [show (1 - z) / (1 - z - 1) = (z - 1) / z by
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
    field_simp [hz0]; ring, show 1 - (1 - z) = z by ring] at h_landen_z
  have h_euler_z := polylog_two_add_polylog_two_one_sub hz_slit h1mz_slit
  have h_conj_1mz : polylog 2 (1 - starRingEnd ℂ z) = starRingEnd ℂ (polylog 2 (1 - z)) := by
    rw [show 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp]
    exact polylog_two_conj (Or.inl (by simpa using hz_slit))
  have h_euler_w := polylog_two_add_polylog_two_one_sub hw_slit h1mw_slit
  have hlog_zinv_sq : (Complex.log z⁻¹ ^ 2 + Complex.log (starRingEnd ℂ z) ^ 2).im = 0 := by
    rw [Complex.log_inv z (Complex.slitPlane_arg_ne_pi hz_slit), neg_sq,
      Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz_slit), ← map_pow, Complex.add_im,
      Complex.conj_im]
    ring
  have hlog_w_sq_im : (Complex.log w ^ 2).im = 0 := by
    rw [hlog_w, mul_pow, Complex.I_sq]; norm_cast
  have him_rhs : (blockK (Complex.I * (k : ℂ))).im =
      2 * (polylog 2 z).im + 2 * (Complex.log z * Complex.log (1 - z)).im -
        (1 / 2 : ℝ) * (Complex.log z ^ 2).im - Real.multipleClausen [2] (2 * θ) -
        2 * θ * Real.log (2 / Real.sqrt (k ^ 2 + 1)) := by
    have h6 := blockK_mul_I_eq_six_terms hk
    dsimp only at h6
    have hc_eq :
        polylog 2 (1 - starRingEnd ℂ z) + polylog 2 ((z - 1) / z) - polylog 2 (1 - w) +
          (1 / 4 : ℂ) * Complex.log z⁻¹ ^ 2 + (1 / 4 : ℂ) * Complex.log (starRingEnd ℂ z) ^ 2 -
          (1 / 4 : ℂ) * Complex.log w ^ 2 =
        (starRingEnd ℂ (polylog 2 (1 - z)) - polylog 2 (1 - z)) - (1 / 2 : ℂ) * Complex.log z ^ 2 +
          (polylog 2 w - (Real.pi ^ 2 / 6 : ℂ) + Complex.log w * Complex.log (1 - w)) +
          (1 / 4 : ℂ) * (Complex.log z⁻¹ ^ 2 + Complex.log (starRingEnd ℂ z) ^ 2) -
          (1 / 4 : ℂ) * Complex.log w ^ 2 := by
      rw [h_conj_1mz]; dsimp only [z, w] at h_landen_z h_euler_w ⊢
      linear_combination h_landen_z - h_euler_w
    change blockK (Complex.I * (k : ℂ)) =
      polylog 2 (1 - starRingEnd ℂ z) + polylog 2 ((z - 1) / z) - polylog 2 (1 - w) +
        (1 / 4 : ℂ) * Complex.log z⁻¹ ^ 2 + (1 / 4 : ℂ) * Complex.log (starRingEnd ℂ z) ^ 2 -
        (1 / 4 : ℂ) * Complex.log w ^ 2 at h6
    rw [h6, hc_eq]
    have him_1mz : -(polylog 2 (1 - z)).im =
        (polylog 2 z).im + (Complex.log z * Complex.log (1 - z)).im := by
      have hi := congrArg Complex.im h_euler_z
      have hpi_im : ((Real.pi ^ 2 / 6 : ℂ)).im = 0 := by norm_cast
      simp only [Complex.add_im, Complex.sub_im, hpi_im] at hi; linarith
    have him_w : (polylog 2 w).im = -Real.multipleClausen [2] (2 * θ) := by
      rw [hw_exp, ← multipleClausen_two_eq_im_polylog (-2 * θ),
        show -2 * θ = -(2 * θ) by ring, multipleClausen_two_neg]
    have him_logw : (Complex.log w * Complex.log (1 - w)).im =
        -2 * θ * Real.log (2 / Real.sqrt (k ^ 2 + 1)) := by
      rw [hlog_w]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.log_re, h1mw_norm]
      ring
    have hpi_im : ((Real.pi ^ 2 / 6 : ℂ)).im = 0 := by norm_cast
    have h12 : ((1 / 2 : ℂ) * Complex.log z ^ 2).im = (1 / 2 : ℝ) * (Complex.log z ^ 2).im := by
      simp [Complex.mul_im]
    have h14a : ((1 / 4 : ℂ) * (Complex.log z⁻¹ ^ 2 + Complex.log (starRingEnd ℂ z) ^ 2)).im =
        0 := by simp [Complex.mul_im, hlog_zinv_sq]
    have h14b : ((1 / 4 : ℂ) * Complex.log w ^ 2).im = 0 := by simp [Complex.mul_im, hlog_w_sq_im]
    simp only [Complex.add_im, Complex.sub_im, Complex.conj_im, him_w, him_logw, hpi_im,
      h12, h14a, h14b]
    linarith [him_1mz]
  set x2 : ℂ := clausenArgX2 k
  set x3 : ℂ := clausenArgX3 k
  have h1mx2 : 1 - x2 ≠ 0 := by
    dsimp [x2]; rw [clausenArgX2_def]
    have hd : Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ) ≠ 0 := by
      simpa [add_comm] using rad_denom_pos_ne_zero k 0 (by norm_num)
    intro hc
    have hm : (Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ)) + 2 = 0 := by
      field_simp [hd] at hc; linear_combination hc
    exact rad_denom_pos_ne_zero k 2 (by norm_num) (by push_cast; linear_combination hm)
  have hx2_rel : (1 - z) / (1 + z) = -x2 ∧ (z - 1) / (1 + z) = x2 := by
    have hz_x2 : z = (1 + x2) / (1 - x2) := clausenImageA2_def k
    rw [hz_x2, one_sub_div h1mx2, one_add_div h1mx2, div_sub_one h1mx2,
      div_div_div_cancel_right₀ h1mx2, div_div_div_cancel_right₀ h1mx2]
    have h2_eq : 1 - x2 + (1 + x2) = 2 := by ring
    rw [h2_eq]
    exact ⟨by ring, by ring⟩
  have h4_z := polylog_two_four_term hz_slit h1mz_slit
  rw [hx2_rel.1, hx2_rel.2] at h4_z
  have hx2_im_pos : 0 < (clausenArgX2 k).im := by
    rw [clausenArgX2_def, Complex.div_im]
    have hd : Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ) ≠ 0 := by
      simpa [add_comm] using rad_denom_pos_ne_zero k 0 (by norm_num)
    have hns : 0 < Complex.normSq (Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ)) :=
      Complex.normSq_pos.mpr hd
    simp only [← sub_div]
    have hnum : (-2 : ℂ).im * (Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ)).re -
        (-2 : ℂ).re * (Complex.I * (k : ℂ) + (Real.sqrt (4 + 3 * k ^ 2) : ℂ)).im = 2 * k := by
      simp
    rw [hnum]
    exact div_pos (by linarith) hns
  have hx3_eq : x3 = Complex.I / (k : ℂ) := by
    dsimp [x3]; rw [clausenArgX3_def]
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp [hk_ne, Complex.I_ne_zero]; linear_combination -Complex.I_sq
  have hx3_im : 0 < x3.im := by
    rw [hx3_eq, show Complex.I / (k : ℂ) = ((1 / k : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp [hk]
  have h4_x3 := polylog_two_four_term (x := x3) (Or.inr hx3_im.ne')
    (Or.inr (by simp [Complex.sub_im, hx3_im.ne']))
  have hx3_imgs : (1 - x3) / (1 + x3) = w ∧ (x3 - 1) / (1 + x3) = -w ∧
      (1 + x3) / (1 - x3) = w⁻¹ := by
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hkI_ne : (k : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this
    have hk_mI_ne : (k : ℂ) - Complex.I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this
    rw [hx3_eq]; dsimp [w]
    exact ⟨by field_simp [hk_ne, hkI_ne], by field_simp [hk_ne, hkI_ne]; ring,
      by rw [inv_div]; field_simp [hk_ne, hk_mI_ne]⟩
  rw [hx3_imgs.1, hx3_imgs.2.1, hx3_imgs.2.2] at h4_x3
  have him_lhs : (blockK (Complex.I * (k : ℂ))).im =
      -(polylog 2 z).im + (polylog 2 (-z)).im +
        (Complex.log z * Complex.log ((1 + z) / (1 - z))).im +
        Real.multipleClausen [2] (2 * θ) -
        (1 / 4 : ℝ) * Real.multipleClausen [2] (4 * θ) - θ * Real.log k := by
    obtain ⟨hu, hcut, _, _⟩ := imag_axis_mem_blockDomain_and_nonsingular hk
    have hbk := block_identity_mul_I_ofReal hk
    dsimp only at hbk; rw [block_identity hu hcut] at hbk
    have hconj_pair :
        polylog 2 (clausenArgX1 k) - polylog 2 (-clausenArgX1 k) =
          starRingEnd ℂ (polylog 2 x2 - polylog 2 (-x2)) := by
      dsimp [x2]
      rw [clausenArgX1_eq_conj_clausenArgX2, ← map_neg, map_sub,
        polylog_two_conj (Or.inl (Or.inr (by simp [hx2_im_pos.ne']))),
        polylog_two_conj (Or.inl (Or.inr (by simp [hx2_im_pos.ne'])))]
    have him_z4 : (polylog 2 (-x2)).im - (polylog 2 x2).im =
        -(polylog 2 z).im + (polylog 2 (-z)).im +
          (Complex.log z * Complex.log ((1 + z) / (1 - z))).im := by
      have hi := congrArg Complex.im h4_z
      have hpi4 : ((Real.pi ^ 2 / 4 : ℂ)).im = 0 := by norm_cast
      simp only [Complex.add_im, Complex.sub_im, hpi4] at hi; linarith
    have him_nw : (polylog 2 (-w)).im =
        Real.multipleClausen [2] (2 * θ) - (1 / 2 : ℝ) * Real.multipleClausen [2] (4 * θ) := by
      have hnw_exp : -w = Complex.exp (Complex.I * ((Real.pi - 2 * θ : ℝ) : ℂ)) := by
        rw [show ((Real.pi - 2 * θ : ℝ) : ℂ) = (Real.pi : ℂ) + ((-2 * θ : ℝ) : ℂ) by
            push_cast; ring,
          mul_add, Complex.exp_add,
          show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_pi_mul_I, ← hw_exp, neg_one_mul]
      rw [hnw_exp, ← multipleClausen_two_eq_im_polylog (Real.pi - 2 * θ),
        show Real.pi - 2 * θ = -(2 * θ + Real.pi) + 2 * Real.pi by ring,
        Real.multipleClausen_add_two_pi, multipleClausen_two_neg]
      have hdup := multipleClausen_two_duplication (2 * θ)
      rw [show 2 * (2 * θ) = 4 * θ by ring] at hdup; linarith
    have him_w : (polylog 2 w).im = -Real.multipleClausen [2] (2 * θ) := by
      rw [hw_exp, ← multipleClausen_two_eq_im_polylog (-2 * θ),
        show -2 * θ = -(2 * θ) by ring, multipleClausen_two_neg]
    have him_log_x3 : (Complex.log x3 * Complex.log w⁻¹).im = -2 * θ * Real.log k := by
      have hlog_winv : Complex.log w⁻¹ = Complex.I * ((2 * θ : ℝ) : ℂ) := by
        rw [Complex.log_inv w (Complex.slitPlane_arg_ne_pi hw_slit), hlog_w]; push_cast; ring
      have hx3_norm : ‖x3‖ = k⁻¹ := by
        rw [hx3_eq, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hk.le,
          one_div]
      rw [hlog_winv]
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.log_re, hx3_norm, Real.log_inv]
      ring
    have him_x3 : (polylog 2 x3).im - (polylog 2 (-x3)).im =
        2 * Real.multipleClausen [2] (2 * θ) - (1 / 2 : ℝ) * Real.multipleClausen [2] (4 * θ) -
          2 * θ * Real.log k := by
      have hi := congrArg Complex.im h4_x3
      have hpi4 : ((Real.pi ^ 2 / 4 : ℂ)).im = 0 := by norm_cast
      simp only [Complex.add_im, Complex.sub_im, hpi4, him_w, him_nw, him_log_x3] at hi; linarith
    rw [hbk, hconj_pair]
    dsimp only [x2, x3] at him_z4 him_x3 ⊢
    have half_im : ∀ c : ℂ, ((1 / 2 : ℂ) * c).im = (1 / 2 : ℝ) * c.im := fun c ↦ by
      simp [Complex.mul_im]
    simp only [Complex.add_im, Complex.sub_im, half_im, Complex.conj_im]
    linarith [him_z4, him_x3]
  have hlog_eq := clausen_log_combination hk
  dsimp only at hlog_eq
  have hlog_expand :
      (Complex.log z *
          (Complex.log ((1 + z) / (1 - z)) - 2 * Complex.log (1 - z) +
            (1 / 2 : ℂ) * Complex.log z)).im =
        (Complex.log z * Complex.log ((1 + z) / (1 - z))).im -
          2 * (Complex.log z * Complex.log (1 - z)).im +
          (1 / 2 : ℝ) * (Complex.log z ^ 2).im := by
    rw [show Complex.log z *
        (Complex.log ((1 + z) / (1 - z)) - 2 * Complex.log (1 - z) +
          (1 / 2 : ℂ) * Complex.log z) =
        Complex.log z * Complex.log ((1 + z) / (1 - z)) -
          2 * (Complex.log z * Complex.log (1 - z)) +
          (1 / 2 : ℂ) * Complex.log z ^ 2 by ring]
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im]
  change (Complex.log z *
      (Complex.log ((1 + z) / (1 - z)) - 2 * Complex.log (1 - z) +
        (1 / 2 : ℂ) * Complex.log z)).im -
    θ * Real.log k + 2 * θ * Real.log (2 / Real.sqrt (k ^ 2 + 1)) =
    (Real.pi / 2 - θ) * Real.log ‖z‖ at hlog_eq
  rw [hlog_expand] at hlog_eq
  linarith [him_rhs, him_lhs, hlog_eq]

/-! ### Quadratic-Field Specializations for $\mathrm{Cl}_2(\pi / 3)$ and Catalan's Constant -/

private lemma neg_two_mul_log_and_cosh_of_sq_mul_eq_one {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hprod : ρ ^ 2 * c = 1) :
    -2 * Real.log ρ = Real.log c ∧ Real.cosh (-2 * Real.log ρ) = (ρ ^ 2 + c) / 2 := by
  have hlog : -2 * Real.log ρ = Real.log c := by
    have h0 : Real.log (ρ ^ 2 * c) = 0 := by rw [hprod, Real.log_one]
    rw [Real.log_mul (pow_pos hρ 2).ne' hc.ne', Real.log_pow] at h0
    push_cast at h0; linarith
  refine ⟨hlog, ?_⟩
  rw [hlog, Real.cosh_eq, Real.exp_log hc, Real.exp_neg, Real.exp_log hc]
  have hinv : c⁻¹ = ρ ^ 2 := by field_simp [hc.ne']; linarith
  rw [hinv]; ring

/-- Complex argument $z_{13} = \frac{5 - \sqrt{13}}{\sqrt{12}}\,e^{i\pi / 6}$ for the
$k = \sqrt{3}$ specialization over $\mathbb{Q}(\sqrt{13}, \sqrt{3})$. -/
noncomputable def clausenZ13 : ℂ :=
  (((5 - Real.sqrt 13) / Real.sqrt 12 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))

/-- Definitional unfolding of `clausenZ13`. -/
theorem clausenZ13_def :
    clausenZ13 =
      (((5 - Real.sqrt 13) / Real.sqrt 12 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) := by
  rfl

/-- Identification $A_2(\sqrt{3}) = z_{13}$, together with $\arg z_{13} = \pi / 6$,
$-2\log\|z_{13}\| = \log\frac{19 + 5\sqrt{13}}{6}$, and $\cosh(-2\log\|z_{13}\|) = \frac{19}{6}$. -/
theorem clausenZ13_properties :
    clausenImageA2 (Real.sqrt 3) = clausenZ13 ∧
      Complex.arg clausenZ13 = Real.pi / 6 ∧
      -2 * Real.log ‖clausenZ13‖ = Real.log ((19 + 5 * Real.sqrt 13) / 6) ∧
      Real.cosh (-2 * Real.log ‖clausenZ13‖) = 19 / 6 := by
  have hk : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hk_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have harctan : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
    rw [← Real.tan_pi_div_six]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hden12 : Real.sqrt 3 * Real.sqrt (Real.sqrt 3 ^ 2 + 1) = Real.sqrt 12 := by
    rw [hk_sq, ← Real.sqrt_mul (by norm_num)]; norm_num
  have ha2 : clausenImageA2 (Real.sqrt 3) = clausenZ13 := by
    rw [clausenImageA2_polar hk, clausenZ13_def, harctan, hden12]; congr 2; rw [hk_sq]; norm_num
  obtain ⟨hnorm, hmem, harg⟩ := norm_and_arg_clausenImageA2 hk
  rw [ha2] at hnorm hmem harg; rw [harctan] at harg; rw [hden12, hk_sq] at hnorm
  have hnorm_z13 : ‖clausenZ13‖ = (5 - Real.sqrt 13) / Real.sqrt 12 := by rw [hnorm]; norm_num
  have hc_pos : 0 < (19 + 5 * Real.sqrt 13) / 6 := by positivity
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hρ_sq : ((5 - Real.sqrt 13) / Real.sqrt 12) ^ 2 = (19 - 5 * Real.sqrt 13) / 6 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  have hprod : ((5 - Real.sqrt 13) / Real.sqrt 12) ^ 2 * ((19 + 5 * Real.sqrt 13) / 6) = 1 := by
    rw [hρ_sq]; nlinarith
  obtain ⟨hlog, hcosh⟩ :=
    neg_two_mul_log_and_cosh_of_sq_mul_eq_one (hnorm_z13 ▸ hmem.1) hc_pos hprod
  rw [hρ_sq] at hcosh; rw [← hnorm_z13] at hlog hcosh
  exact ⟨ha2, harg, hlog, by linarith⟩

/-- Relation between $\mathbb{Q}(\sqrt{13})$, $\mathbb{Q}(\sqrt{3})$, and $\mathrm{Cl}_2(\pi / 3)$:
$3\,\mathrm{Im}\,\mathrm{Li}_2(z_{13}) - \mathrm{Im}\,\mathrm{Li}_2(-z_{13}) =
\frac{11}{6}\,\mathrm{Cl}_2(\pi / 3) + \frac{\pi}{3}\,\log\|z_{13}\|$. -/
theorem clausen_relation_sqrt13 :
    3 * (polylog 2 clausenZ13).im - (polylog 2 (-clausenZ13)).im =
      (11 / 6 : ℝ) * Real.multipleClausen [2] (Real.pi / 3) +
        (Real.pi / 3) * Real.log ‖clausenZ13‖ := by
  have hm := clausen_master_identity (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
  have harctan : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
    rw [← Real.tan_pi_div_six]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [clausenZ13_properties.1, harctan, show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
    show 4 * (Real.pi / 6) = 2 * Real.pi / 3 by ring, multipleClausen_two_two_pi_div_three] at hm
  linarith

/-- Complex argument $z_7 = \frac{3 - \sqrt{7}}{\sqrt{2}}\,e^{i\pi / 4}$ for the $k = 1$
specialization over $\mathbb{Q}(\sqrt{7}, \sqrt{2})$. -/
noncomputable def clausenZ7 : ℂ :=
  (((3 - Real.sqrt 7) / Real.sqrt 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

/-- Definitional unfolding of `clausenZ7`. -/
theorem clausenZ7_def :
    clausenZ7 =
      (((3 - Real.sqrt 7) / Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rfl

/-- Identification $A_2(1) = z_7$, together with $\arg z_7 = \pi / 4$,
$-2\log\|z_7\| = \log(8 + 3\sqrt{7})$, and $\cosh(-2\log\|z_7\|) = 8$. -/
theorem clausenZ7_properties :
    clausenImageA2 1 = clausenZ7 ∧
      Complex.arg clausenZ7 = Real.pi / 4 ∧
      -2 * Real.log ‖clausenZ7‖ = Real.log (8 + 3 * Real.sqrt 7) ∧
      Real.cosh (-2 * Real.log ‖clausenZ7‖) = 8 := by
  have hk : (0 : ℝ) < 1 := zero_lt_one
  have harctan : Real.arctan (1 / (1 : ℝ)) = Real.pi / 4 := by rw [one_div_one, Real.arctan_one]
  have ha2 : clausenImageA2 1 = clausenZ7 := by
    rw [clausenImageA2_polar hk, clausenZ7_def, harctan]; congr 2; norm_num
  obtain ⟨hnorm, hmem, harg⟩ := norm_and_arg_clausenImageA2 hk
  rw [ha2] at hnorm hmem harg; rw [harctan] at harg
  have hnorm_z7 : ‖clausenZ7‖ = (3 - Real.sqrt 7) / Real.sqrt 2 := by rw [hnorm]; norm_num
  have hc_pos : 0 < 8 + 3 * Real.sqrt 7 := by positivity
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hρ_sq : ((3 - Real.sqrt 7) / Real.sqrt 2) ^ 2 = 8 - 3 * Real.sqrt 7 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  have hprod : ((3 - Real.sqrt 7) / Real.sqrt 2) ^ 2 * (8 + 3 * Real.sqrt 7) = 1 := by
    rw [hρ_sq]; nlinarith
  obtain ⟨hlog, hcosh⟩ :=
    neg_two_mul_log_and_cosh_of_sq_mul_eq_one (hnorm_z7 ▸ hmem.1) hc_pos hprod
  rw [hρ_sq] at hcosh; rw [← hnorm_z7] at hlog hcosh
  exact ⟨ha2, harg, hlog, by linarith⟩

/-- Quadratic-field identity for Catalan's constant $G = \mathrm{Cl}_2(\pi / 2)$ over
$\mathbb{Q}(\sqrt{7}, \sqrt{2})$:
$3\,\mathrm{Im}\,\mathrm{Li}_2(z_7) - \mathrm{Im}\,\mathrm{Li}_2(-z_7) =
2\,\mathrm{Cl}_2(\pi / 2) + \frac{\pi}{4}\,\log\|z_7\|$. -/
theorem clausen_relation_sqrt7 :
    3 * (polylog 2 clausenZ7).im - (polylog 2 (-clausenZ7)).im =
      2 * Real.multipleClausen [2] (Real.pi / 2) +
        (Real.pi / 4) * Real.log ‖clausenZ7‖ := by
  have hm := clausen_master_identity zero_lt_one
  rw [clausenZ7_properties.1, one_div_one, Real.arctan_one,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, show 4 * (Real.pi / 4) = Real.pi by ring,
    multipleClausen_two_pi] at hm
  linarith

/-- Formulation of the $\mathbb{Q}(\sqrt{7})$ Catalan relation directly in terms of
$\mathrm{Im}\,\mathrm{Li}_2(i)$. -/
theorem clausen_relation_sqrt7_polylog_I :
    3 * (polylog 2 clausenZ7).im - (polylog 2 (-clausenZ7)).im =
      2 * (polylog 2 Complex.I).im + (Real.pi / 4) * Real.log ‖clausenZ7‖ := by
  rw [clausen_relation_sqrt7, multipleClausen_two_pi_div_two_eq_im_polylog_I]

/-- Formulation of the $\mathbb{Q}(\sqrt{7})$ Catalan relation directly in terms of the canonical
Catalan constant `DirichletBeta.catalanConstant`. -/
theorem clausen_relation_sqrt7_catalan :
    3 * (polylog 2 clausenZ7).im - (polylog 2 (-clausenZ7)).im =
      2 * DirichletBeta.catalanConstant + (Real.pi / 4) * Real.log ‖clausenZ7‖ := by
  rw [clausen_relation_sqrt7, multipleClausen_two_pi_div_two_eq_catalanConstant]

/-- Complex argument $z_5 = \frac{7 - 3\sqrt{5}}{2}\,e^{i\pi / 3}$ for the $k = 1 / \sqrt{3}$
specialization over $\mathbb{Q}(\sqrt{5})$. -/
noncomputable def clausenZ5 : ℂ :=
  (((7 - 3 * Real.sqrt 5) / 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))

/-- Definitional unfolding of `clausenZ5`. -/
theorem clausenZ5_def :
    clausenZ5 =
      (((7 - 3 * Real.sqrt 5) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) := by
  rfl

/-- Identification $A_2(1 / \sqrt{3}) = z_5$, together with $\arg z_5 = \pi / 3$,
$-2\log\|z_5\| = \log\frac{47 + 21\sqrt{5}}{2}$, and $\cosh(-2\log\|z_5\|) = \frac{47}{2}$. -/
theorem clausenZ5_properties :
    clausenImageA2 (1 / Real.sqrt 3) = clausenZ5 ∧
      Complex.arg clausenZ5 = Real.pi / 3 ∧
      -2 * Real.log ‖clausenZ5‖ = Real.log ((47 + 21 * Real.sqrt 5) / 2) ∧
      Real.cosh (-2 * Real.log ‖clausenZ5‖) = 47 / 2 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr hs3_pos
  have harctan : Real.arctan (1 / (1 / Real.sqrt 3)) = Real.pi / 3 := by
    rw [one_div_one_div, ← Real.tan_pi_div_three]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrad_eq :
      (2 + (1 / Real.sqrt 3) ^ 2 - Real.sqrt (4 + 3 * (1 / Real.sqrt 3) ^ 2)) /
          ((1 / Real.sqrt 3) * Real.sqrt ((1 / Real.sqrt 3) ^ 2 + 1)) =
        (7 - 3 * Real.sqrt 5) / 2 := by
    have hk2 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hs3_sq]
    have hden : (1 / Real.sqrt 3) * Real.sqrt (1 / 3 + 1) = 2 / 3 := by
      rw [show (1 : ℝ) / 3 + 1 = 4 / 3 by norm_num, Real.sqrt_div (by norm_num),
        sqrt_four_eq_two, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [hk2, hden, show (4 : ℝ) + 3 * (1 / 3) = 5 by norm_num]; ring
  have ha2 : clausenImageA2 (1 / Real.sqrt 3) = clausenZ5 := by
    rw [clausenImageA2_polar hk, clausenZ5_def, harctan, hrad_eq]
  obtain ⟨hnorm, hmem, harg⟩ := norm_and_arg_clausenImageA2 hk
  rw [ha2] at hnorm hmem harg; rw [harctan] at harg; rw [hrad_eq] at hnorm
  have hc_pos : 0 < (47 + 21 * Real.sqrt 5) / 2 := by positivity
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hρ_sq : ((7 - 3 * Real.sqrt 5) / 2) ^ 2 = (47 - 21 * Real.sqrt 5) / 2 := by nlinarith
  have hprod : ((7 - 3 * Real.sqrt 5) / 2) ^ 2 * ((47 + 21 * Real.sqrt 5) / 2) = 1 := by
    rw [hρ_sq]; nlinarith
  obtain ⟨hlog, hcosh⟩ :=
    neg_two_mul_log_and_cosh_of_sq_mul_eq_one (hnorm ▸ hmem.1) hc_pos hprod
  rw [hρ_sq] at hcosh; rw [← hnorm] at hlog hcosh
  exact ⟨ha2, harg, hlog, by linarith⟩

/-- Relation over $\mathbb{Q}(\sqrt{5})$ returning $\mathrm{Cl}_2(\pi / 3)$ at $k = 1 / \sqrt{3}$:
$3\,\mathrm{Im}\,\mathrm{Li}_2(z_5) - \mathrm{Im}\,\mathrm{Li}_2(-z_5) =
\frac{3}{2}\,\mathrm{Cl}_2(\pi / 3) + \frac{\pi}{6}\,\log\|z_5\|$. -/
theorem clausen_relation_sqrt5 :
    3 * (polylog 2 clausenZ5).im - (polylog 2 (-clausenZ5)).im =
      (3 / 2 : ℝ) * Real.multipleClausen [2] (Real.pi / 3) +
        (Real.pi / 6) * Real.log ‖clausenZ5‖ := by
  have hk : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hm := clausen_master_identity hk
  have harctan : Real.arctan (1 / (1 / Real.sqrt 3)) = Real.pi / 3 := by
    rw [one_div_one_div, ← Real.tan_pi_div_three]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [clausenZ5_properties.1, harctan, show 2 * (Real.pi / 3) = 2 * Real.pi / 3 by ring,
    show 4 * (Real.pi / 3) = 4 * Real.pi / 3 by ring,
    multipleClausen_two_two_pi_div_three, multipleClausen_two_four_pi_div_three] at hm
  linarith

end Papers.arxiv_2608_23792
