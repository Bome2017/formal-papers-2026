module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v2),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.MMDLocalConvergence

/-!
# Counterexamples for Remaining Source Discrepancies (`arXiv:2606.27767v2`)

This module provides compiling machine-checked counterexamples for the two remaining source
discrepancies in `neurips_2026.tex` and `appendix.tex` of `arXiv:2606.27767v2` documented in
`Papers/arxiv_2606_27767/README.md` (`## Formalization Notes`), pairing each with the amended
statements in `WCCCP.lean`, `RadialHessianBounds.lean`, `RadialKernelExamples.lean`, and
`MMDConvergence.lean`:

1. `erratum_alpha_zero_indeterminate` (Appendix B, Proposition 10, `appendix.tex`, line 41):
   $0/0$ indeterminacy of $\alpha / ((1 - \alpha)^{-k} - 1)$ at $\alpha = 0$.
2. `erratum_radial_domain_endpoint` (`neurips_2026.tex`, lines 484, 531–537; `appendix.tex`,
   lines 131–175, 241–247, 306–308, 470, 1110–1124):
   (a) radial domain $[0, S_*]$ vs. $[0, S_*^2]$ on $\Omega = [-1, 1] \subset \mathbb{R}^1$;
   (b) omitted $S_*$ factor in Appendix F, Proof of Lemma 4 (`\label{lem:DCGaussian}`,
   `appendix.tex`, lines 1110–1124) strictly underestimating both $\Lambda_+$ and $\Lambda_-$ when
   $\alpha > 0$ and $S_* > 1$.
-/

public section

namespace Papers.arxiv_2606_27767

section ErrataCounterexamples

/-- **Counterexample for Source Note 1 (Appendix B, Proposition 10, `appendix.tex`, Line 41)**:
at $\alpha = 0$, the denominator $(1 - \alpha)^{-k} - 1$ at `appendix.tex:41` vanishes identically
for every $k \in \mathbb{N}$, making $\alpha / ((1 - \alpha)^{-k} - 1)$ an indeterminate $0/0$
quotient. -/
theorem erratum_alpha_zero_indeterminate (k : ℕ) :
    ((1 - (0 : ℝ)) ^ k)⁻¹ - 1 = 0 := by
  simp

/-- **Counterexample for Source Note 2 (`neurips_2026.tex`, Lines 484, 531–537; `appendix.tex`,
Lines 131–175, 241–247, 306–308, 470, 1110–1124)**:
1. On $\Omega = [-1, 1] \subset \mathbb{R}^1$, the diameter is $S_* = 2$ while
   $\sup_{z \in \Omega - \Omega} \|z\|_2^2 = S_*^2 = 4 > S_*$, so evaluating the radial
   $\cosh/\sinh$ upper Hessian eigenvalue on $[0, S_*] = [0, 2]$ instead of $[0, S_*^2] = [0, 4]$
   strictly underestimates $\overline{\Lambda}[q_+]$.
2. In Appendix F, Proof of Lemma 4 (`\label{lem:DCGaussian}`, `appendix.tex`, lines 1110–1124),
   for any $\alpha > 0$ and $S_* > 1$, omitting the factor $S_*$ strictly underestimates both
   $\Lambda_+ = 2\alpha\sinh(\alpha S_*) + 4\alpha^2 S_* \cosh(\alpha S_*)$ and
   $\Lambda_- = 2\alpha\cosh(\alpha S_*) + 4\alpha^2 S_* \sinh(\alpha S_*)$. -/
theorem erratum_radial_domain_endpoint {α S_star : ℝ} (hα : 0 < α) (hS : 1 < S_star) :
    radialUpperEigOn (fun s ↦ Real.sinh s) (fun s ↦ Real.cosh s) (Set.Icc 0 2) <
      radialUpperEigOn (fun s ↦ Real.sinh s) (fun s ↦ Real.cosh s) (Set.Icc 0 (2 ^ 2)) ∧
      2 * α * Real.sinh (α * S_star) + 4 * α ^ 2 * Real.cosh (α * S_star) <
        2 * α * Real.sinh (α * S_star) + 4 * α ^ 2 * S_star * Real.cosh (α * S_star) ∧
      2 * α * Real.cosh (α * S_star) + 4 * α ^ 2 * Real.sinh (α * S_star) <
        2 * α * Real.cosh (α * S_star) + 4 * α ^ 2 * S_star * Real.sinh (α * S_star) := by
  obtain ⟨_, _, _, _, _, _, hΛ2, _, _⟩ :=
    lem_DCGaussian (α := 1) (R := 2) zero_lt_one (by norm_num)
  obtain ⟨_, _, _, _, _, _, hΛ4, _, _⟩ :=
    lem_DCGaussian (α := 1) (R := 2 ^ 2) zero_lt_one (by norm_num)
  simp only [one_mul, one_pow] at hΛ2 hΛ4
  rw [hΛ2, hΛ4]
  have hfour : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [hfour]
  have hS_pos : 0 < S_star := by linarith
  have hαS_pos : 0 < α * S_star := mul_pos hα hS_pos
  have hcosh_pos : 0 < Real.cosh (α * S_star) := Real.cosh_pos _
  have hsinh_pos : 0 < Real.sinh (α * S_star) := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-(α * S_star)) < Real.exp (α * S_star) :=
      Real.exp_lt_exp.mpr (neg_lt_self_iff.mpr hαS_pos)
    linarith
  have h4α2_pos : 0 < 4 * α ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hsinh_lt : Real.sinh 2 < Real.sinh 4 := by
      rw [Real.sinh_eq, Real.sinh_eq]
      have h1 : Real.exp 2 < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
      have h2 : Real.exp (-4) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hcosh_lt : Real.cosh 2 < Real.cosh 4 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hexp4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      have hexp_neg2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hexp_neg4 : 0 < Real.exp (-4) := Real.exp_pos _
      nlinarith
    have hcosh2_pos : 0 < Real.cosh 2 := Real.cosh_pos 2
    nlinarith
  · have hlt : 4 * α ^ 2 * Real.cosh (α * S_star) <
        4 * α ^ 2 * S_star * Real.cosh (α * S_star) := by
      calc 4 * α ^ 2 * Real.cosh (α * S_star)
          = (4 * α ^ 2 * Real.cosh (α * S_star)) * 1 := (mul_one _).symm
        _ < (4 * α ^ 2 * Real.cosh (α * S_star)) * S_star :=
            mul_lt_mul_of_pos_left hS (mul_pos h4α2_pos hcosh_pos)
        _ = 4 * α ^ 2 * S_star * Real.cosh (α * S_star) := by ring
    linarith
  · have hlt : 4 * α ^ 2 * Real.sinh (α * S_star) <
        4 * α ^ 2 * S_star * Real.sinh (α * S_star) := by
      calc 4 * α ^ 2 * Real.sinh (α * S_star)
          = (4 * α ^ 2 * Real.sinh (α * S_star)) * 1 := (mul_one _).symm
        _ < (4 * α ^ 2 * Real.sinh (α * S_star)) * S_star :=
            mul_lt_mul_of_pos_left hS (mul_pos h4α2_pos hsinh_pos)
        _ = 4 * α ^ 2 * S_star * Real.sinh (α * S_star) := by ring
    linarith

end ErrataCounterexamples

end Papers.arxiv_2606_27767
