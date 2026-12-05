module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damir Shamuratov, "Integral representations
   and asymptotic behaviors of the Multivariate Mittag-Leffler function", arXiv:2607.19103,
   https://arxiv.org/abs/2607.19103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19103.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Formal Counterexamples for Source Discrepancies (`arXiv:2607.19103`)

Provides compiling Lean counterexamples on genuine carriers satisfying every standing and local
assumption of `arXiv:2607.19103` for the three discrepancies documented in
`README.md#formalization-notes`:

1. **Coincident transformed poles (`erratum_coincident_poles_counterexample`)**:
   In Lemma 2.2, Lemma 3.2, Lemma 5.2, Theorem 4.1(ii), and Theorem 5.3(ii), omitting the
   pairwise distinct transformed pole condition $z_l^{\alpha_i / \alpha_l} \ne z_i$ ($i \ne l$)
   causes double/triple poles to collapse into simple-pole formulas whose denominators vanish.
2. **Branch-cut crossing (`erratum_branch_cut_crossing_counterexample`)**:
   In Lemma 3.2, Lemma 5.2, Theorem 4.1(ii), and Theorem 5.3(ii), assuming
   $\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \eta \le \min(\pi, \pi \prod_{j=1}^n \alpha_j)$
   without $\eta \le \pi \min_{1 \le j \le n} \beta_j$ allows $\eta_{\alpha_l} > \pi$, so
   $\Omega^{(+)}(\varepsilon_{\alpha_l}; \eta_{\alpha_l})$ enters $(-\infty, 0]$.
3. **Asymptotic remainder order shift (`erratum_asymptotic_littleO_shift_counterexample`)**:
   In Lemma 2.3, Theorem 4.1, and Theorem 5.3, the $r$-term truncation remainder has magnitude
   $O(\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1})$ (equivalently
   $o(\sum_{j=1}^n |z_j|^{-(r_j - 1)} \prod_{p=1}^n |z_p|^{-1})$), rather than
   $o(\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1})$.

## Main declarations

- `Papers.arxiv_2607_19103.erratum_coincident_poles_counterexample`: counterexample to the
  unrestricted inner-sector residue and asymptotic formulas at $\alpha = \beta = \gamma = \mu = 1$,
  $x = y = z = R \to +\infty$.
- `Papers.arxiv_2607_19103.erratum_branch_cut_crossing_counterexample`: counterexample at
  $\alpha = \beta = 1/2$, $\gamma = 3/2$, $\eta = 3\pi/8$, showing $\eta_\gamma = 3\pi/2 > \pi$
  and $-2 \in \Omega^{(+)}(\varepsilon_\gamma; \eta_\gamma) \cap (-\infty, 0)$.
- `Papers.arxiv_2607_19103.erratum_asymptotic_littleO_shift_counterexample`: counterexample at
  $n = 1$, $\alpha_1 = 1$, $\mu = 1/2$, $r_1 = 1$, $z_1(t) = -t \to -\infty$.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-! ### Erratum 1: Coincident Transformed Poles -/

private lemma threeVarMittagLeffler_one_real_ge {R : ℝ} (hR : 0 ≤ R) :
    1 + R ≤ (threeVarMittagLeffler 1 1 1 (R : ℂ) (R : ℂ) (R : ℂ) 1).re := by
  rw [threeVarMittagLeffler_eq_multivariateMittagLeffler]
  have hsum := hasSum_multivariateMittagLeffler
    (fun j : Fin 3 ↦ by fin_cases j <;> norm_num : ∀ j : Fin 3, 0 < (![(1 : ℂ), 1, 1] j).re)
    1 ![(R : ℂ), (R : ℂ), (R : ℂ)]
  have hre : HasSum (fun k : Fin 3 → ℕ ↦
      ((∏ j : Fin 3, (![(R : ℂ), (R : ℂ), (R : ℂ)] j) ^ k j) /
        Complex.Gamma (1 + ∑ j : Fin 3, (![(1 : ℂ), 1, 1] j) * (k j : ℂ))).re)
      (multivariateMittagLeffler ![(1 : ℂ), 1, 1] 1 ![(R : ℂ), (R : ℂ), (R : ℂ)]).re :=
    Complex.hasSum_re hsum
  have hterm_eq : ∀ k : Fin 3 → ℕ,
      ((∏ j : Fin 3, (![(R : ℂ), (R : ℂ), (R : ℂ)] j) ^ k j) /
        Complex.Gamma (1 + ∑ j : Fin 3, (![(1 : ℂ), 1, 1] j) * (k j : ℂ))).re =
      (R ^ (k 0 + k 1 + k 2)) / ((k 0 + k 1 + k 2).factorial : ℝ) := by
    intro k
    have hprod : (∏ j : Fin 3, (![(R : ℂ), (R : ℂ), (R : ℂ)] j) ^ k j) =
        (((R ^ (k 0 + k 1 + k 2) : ℝ)) : ℂ) := by
      rw [Fin.prod_univ_three]
      change ((R : ℂ) ^ k 0) * ((R : ℂ) ^ k 1) * ((R : ℂ) ^ k 2) = _
      push_cast
      rw [← pow_add, ← pow_add]
    have hgam : Complex.Gamma (1 + ∑ j : Fin 3, (![(1 : ℂ), 1, 1] j) * (k j : ℂ)) =
        (((k 0 + k 1 + k 2).factorial : ℝ) : ℂ) := by
      rw [Fin.sum_univ_three]
      change Complex.Gamma (1 + (1 * (k 0 : ℂ) + 1 * (k 1 : ℂ) + 1 * (k 2 : ℂ))) = _
      have hnat : (1 : ℂ) + (1 * (k 0 : ℂ) + 1 * (k 1 : ℂ) + 1 * (k 2 : ℂ)) =
          (((k 0 + k 1 + k 2 : ℕ)) : ℂ) + 1 := by push_cast; ring
      rw [hnat, Complex.Gamma_nat_eq_factorial]
      push_cast
      rfl
    rw [hprod, hgam, ← Complex.ofReal_div, Complex.ofReal_re]
  have hnn : ∀ k : Fin 3 → ℕ, 0 ≤
      ((∏ j : Fin 3, (![(R : ℂ), (R : ℂ), (R : ℂ)] j) ^ k j) /
        Complex.Gamma (1 + ∑ j : Fin 3, (![(1 : ℂ), 1, 1] j) * (k j : ℂ))).re := by
    intro k; rw [hterm_eq]; positivity
  let k₀ : Fin 3 → ℕ := ![0, 0, 0]
  let k₁ : Fin 3 → ℕ := ![1, 0, 0]
  have hne : k₀ ≠ k₁ := by
    intro h
    have h0 := congrFun h 0
    simp [k₀, k₁] at h0
  have hfin := sum_le_hasSum {k₀, k₁} (fun k _ ↦ hnn k) hre
  rw [Finset.sum_pair hne, hterm_eq k₀, hterm_eq k₁] at hfin
  have hk₀_eval : (R ^ (k₀ 0 + k₀ 1 + k₀ 2)) / ((k₀ 0 + k₀ 1 + k₀ 2).factorial : ℝ) = 1 := by
    change (R ^ (0 + 0 + 0)) / ((0 + 0 + 0).factorial : ℝ) = 1
    norm_num
  have hk₁_eval : (R ^ (k₁ 0 + k₁ 1 + k₁ 2)) / ((k₁ 0 + k₁ 1 + k₁ 2).factorial : ℝ) = R := by
    change (R ^ (1 + 0 + 0)) / ((1 + 0 + 0).factorial : ℝ) = R
    norm_num
  rw [hk₀_eval, hk₁_eval] at hfin
  exact hfin

/-- **Counterexample to unrestricted inner-sector residue and asymptotic formulas (Erratum 1)**:
For $\alpha = \beta = \gamma = 1 \in (0, 2)$ ($\alpha\beta\gamma = 1 < 2$), $\mu = 1$,
$\varepsilon = 1/2$, $\tau = 3\pi/4 \in (\pi/2, \min(\pi, \pi))$, and
$x(R) = y(R) = z(R) = R \in \Omega^{(+)}(1/2; 3\pi/4)$ ($R \ge 1$):
1. All three formal simple-pole residue terms vanish identically (`= 0`) because their
   denominators $R^1 - R = 0$ totalize to $0$.
2. The principal $r = (1, 1, 1)$ asymptotic sum also vanishes identically (`= 0`) because
   $\Gamma(1 - k_1 - k_2 - k_3)^{-1} = 0$ for $k_1, k_2, k_3 \ge 1$.
3. Yet $E_{1,1,1}(R, R, R; 1) \ge 1 + R \to +\infty$ as $R \to +\infty$, so neither the
   unrestricted simple-pole residue representation nor the $O(R^{-4})$ inner asymptotic formula
   holds without the distinct-pole condition $z_l^{\alpha_i / \alpha_l} \ne z_i$. -/
theorem erratum_coincident_poles_counterexample :
    let α : Fin 3 → ℝ := ![1, 1, 1]
    let μ : ℂ := 1
    let ε : ℝ := 1 / 2
    let τ : ℝ := 3 * π / 4
    let r : Fin 3 → ℕ := ![1, 1, 1]
    (∀ j : Fin 3, 0 < α j ∧ α j < 2) ∧ (∏ j : Fin 3, α j) < 2 ∧
      0 < ε ∧ π * (∏ j : Fin 3, α j) / 2 < τ ∧ τ < min π (π * (∏ j : Fin 3, α j)) ∧
      (∀ j : Fin 3, τ < π * betaScale α j) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ j : Fin 3,
        (R : ℂ) ∈ hankelRightRegion (rescaledRadius ε (betaScale α j))
          (rescaledAngle τ (betaScale α j))) ∧
      (∀ R : ℝ, ∑ m : Fin 3, multivariateResidueTerm α μ ![(R : ℂ), (R : ℂ), (R : ℂ)] m = 0) ∧
      (∀ R : ℝ, asymptoticPrincipalSum α μ r ![(R : ℂ), (R : ℂ), (R : ℂ)] = 0) ∧
      ¬ ((fun R : ℝ ↦
          threeVarMittagLeffler 1 1 1 (R : ℂ) (R : ℂ) (R : ℂ) μ -
            (∑ m : Fin 3, multivariateResidueTerm α μ ![(R : ℂ), (R : ℂ), (R : ℂ)] m) -
            asymptoticPrincipalSum α μ r ![(R : ℂ), (R : ℂ), (R : ℂ)]) =O[atTop]
          (fun R : ℝ ↦ asymptoticRemainderGauge r ![(R : ℂ), (R : ℂ), (R : ℂ)])) := by
  dsimp only
  have hβ_one : ∀ j : Fin 3, betaScale ![1, 1, 1] j = 1 := by
    intro j; fin_cases j <;> simp [betaScale_def, Fin.prod_univ_three]
  have hprod1 : (∏ j : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) j) = 1 := by
    rw [Fin.prod_univ_three]
    change (1 : ℝ) * 1 * 1 = 1
    norm_num
  have hres_zero : ∀ R : ℝ,
      ∑ m : Fin 3, multivariateResidueTerm ![1, 1, 1] 1 ![(R : ℂ), (R : ℂ), (R : ℂ)] m = 0 := by
    intro R
    rw [Fin.sum_univ_three]
    have h0 : multivariateResidueTerm ![1, 1, 1] 1 ![(R : ℂ), (R : ℂ), (R : ℂ)] 0 = 0 := by
      have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
      simp [multivariateResidueTerm_def, herase]
    have h1 : multivariateResidueTerm ![1, 1, 1] 1 ![(R : ℂ), (R : ℂ), (R : ℂ)] 1 = 0 := by
      have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
      simp [multivariateResidueTerm_def, herase]
    have h2 : multivariateResidueTerm ![1, 1, 1] 1 ![(R : ℂ), (R : ℂ), (R : ℂ)] 2 = 0 := by
      have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      simp [multivariateResidueTerm_def, herase]
    rw [h0, h1, h2]; ring
  have hprin_zero : ∀ R : ℝ,
      asymptoticPrincipalSum ![1, 1, 1] 1 ![1, 1, 1] ![(R : ℂ), (R : ℂ), (R : ℂ)] = 0 := by
    intro R
    rw [asymptoticPrincipalSum_def]
    have hsum0 : ∑ k ∈ Finset.univ.pi (fun j : Fin 3 ↦ Finset.Icc 1 ((![1, 1, 1] : Fin 3 → ℕ) j)),
        (∏ j : Fin 3, ((![(R : ℂ), (R : ℂ), (R : ℂ)] j) ^ (k j (Finset.mem_univ j)))⁻¹) /
          Complex.Gamma (1 - ∑ j : Fin 3, ((![1, 1, 1] j : ℝ) : ℂ) *
            (k j (Finset.mem_univ j) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_mem := Finset.mem_pi.mp hk
      have hk0 : k 0 (Finset.mem_univ 0) = 1 := by
        have h : 1 ≤ k 0 (Finset.mem_univ 0) ∧ k 0 (Finset.mem_univ 0) ≤ 1 :=
          Finset.mem_Icc.mp (hk_mem 0 (Finset.mem_univ 0))
        omega
      have hk1 : k 1 (Finset.mem_univ 1) = 1 := by
        have h : 1 ≤ k 1 (Finset.mem_univ 1) ∧ k 1 (Finset.mem_univ 1) ≤ 1 :=
          Finset.mem_Icc.mp (hk_mem 1 (Finset.mem_univ 1))
        omega
      have hk2 : k 2 (Finset.mem_univ 2) = 1 := by
        have h : 1 ≤ k 2 (Finset.mem_univ 2) ∧ k 2 (Finset.mem_univ 2) ≤ 1 :=
          Finset.mem_Icc.mp (hk_mem 2 (Finset.mem_univ 2))
        omega
      rw [Fin.sum_univ_three]
      change (∏ j : Fin 3, ((![(R : ℂ), (R : ℂ), (R : ℂ)] j) ^ (k j (Finset.mem_univ j)))⁻¹) /
        Complex.Gamma (1 - (1 * (k 0 (Finset.mem_univ 0) : ℂ) +
          1 * (k 1 (Finset.mem_univ 1) : ℂ) + 1 * (k 2 (Finset.mem_univ 2) : ℂ))) = 0
      rw [hk0, hk1, hk2]
      have harg : (1 : ℂ) - (1 * (1 : ℕ) + 1 * (1 : ℕ) + 1 * (1 : ℕ)) = -((2 : ℕ) : ℂ) := by
        norm_num
      rw [harg, Complex.Gamma_neg_nat_eq_zero 2, div_zero]
    rw [hsum0, mul_zero]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, by rw [hprod1]; norm_num, by norm_num,
    ?_, ?_, ?_, ?_, hres_zero, hprin_zero, ?_⟩
  · rw [hprod1, mul_one]; linarith [Real.pi_pos]
  · rw [hprod1, mul_one]; refine lt_min ?_ ?_ <;> linarith [Real.pi_pos]
  · intro j; rw [hβ_one j]; linarith [Real.pi_pos]
  · intro R hR j
    rw [hβ_one j]
    apply mem_hankelRightRegion_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [rescaledRadius_def, div_self one_ne_zero, Real.rpow_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [Complex.arg_ofReal_of_nonneg (by linarith), abs_zero, rescaledAngle_def, div_one]
      positivity
  · intro hbigO
    obtain ⟨C, hC⟩ := hbigO.bound
    obtain ⟨T₀, hR₀⟩ := eventually_atTop.mp hC
    let R : ℝ := max 3 (max T₀ (max C 1))
    have hR_ge3 : 3 ≤ R := le_max_left _ _
    have hR1 : 1 ≤ R := by linarith
    have hT₀ : T₀ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hRC : C ≤ R :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hbound := hR₀ R hT₀
    rw [hres_zero R, hprin_zero R, sub_zero, sub_zero] at hbound
    have hgauge : asymptoticRemainderGauge ![1, 1, 1] ![(R : ℂ), (R : ℂ), (R : ℂ)] =
        3 * R⁻¹ ^ 4 := by
      rw [asymptoticRemainderGauge_def]
      rw [Fin.sum_univ_three, Fin.prod_univ_three]
      change (‖(R : ℂ)‖ ^ 1)⁻¹ * (‖(R : ℂ)‖⁻¹ * ‖(R : ℂ)‖⁻¹ * ‖(R : ℂ)‖⁻¹) +
        (‖(R : ℂ)‖ ^ 1)⁻¹ * (‖(R : ℂ)‖⁻¹ * ‖(R : ℂ)‖⁻¹ * ‖(R : ℂ)‖⁻¹) +
        (‖(R : ℂ)‖ ^ 1)⁻¹ * (‖(R : ℂ)‖⁻¹ * ‖(R : ℂ)‖⁻¹ * ‖(R : ℂ)‖⁻¹) = 3 * R⁻¹ ^ 4
      have hRnorm : ‖(R : ℂ)‖ = R := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [hRnorm]
      ring
    rw [hgauge, Real.norm_of_nonneg (by positivity)] at hbound
    have hre_le : 1 + R ≤ ‖threeVarMittagLeffler 1 1 1 (R : ℂ) (R : ℂ) (R : ℂ) 1‖ :=
      le_trans (threeVarMittagLeffler_one_real_ge (by linarith)) (Complex.re_le_norm _)
    have hR_pos : 0 < R := by linarith
    have hRinv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hRinv4 : R⁻¹ ^ 4 ≤ R⁻¹ := by
      calc R⁻¹ ^ 4 = R⁻¹ * R⁻¹ ^ 3 := by ring
        _ ≤ R⁻¹ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hRinv_le1)
            (by positivity)
        _ = R⁻¹ := mul_one _
    have hnorm_nn : 0 ≤ ‖threeVarMittagLeffler 1 1 1 (R : ℂ) (R : ℂ) (R : ℂ) 1‖ := norm_nonneg _
    have h3r_pos : 0 < 3 * R⁻¹ ^ 4 := by positivity
    have hC_pos : 0 ≤ C := by nlinarith
    have hstep2 : C * (3 * R⁻¹ ^ 4) ≤ 1 := by
      have hRinv3 : R⁻¹ ^ 3 ≤ 1 / 27 := by
        rw [← one_div]
        calc (1 / R) ^ 3 ≤ (1 / 3 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hR_ge3) 3
          _ = 1 / 27 := by norm_num
      calc C * (3 * R⁻¹ ^ 4) = 3 * (C * R⁻¹) * R⁻¹ ^ 3 := by ring
        _ ≤ 3 * (R * R⁻¹) * (1 / 27) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hRC (by positivity)) (by norm_num))
              hRinv3 (by positivity) (by positivity)
        _ = 1 / 9 := by rw [mul_inv_cancel₀ hR_pos.ne']; norm_num
        _ ≤ 1 := by norm_num
    linarith

/-! ### Erratum 2: Branch-Cut Crossing when $\max_j \alpha_j > 1$ -/

/-- **Counterexample to unrestricted $\eta \le \min(\pi, \pi \prod_{j=1}^n \alpha_j)$ (Erratum 2)**:
For $\alpha = 1/2, \beta = 1/2, \gamma = 3/2 \in (0, 2)$ ($\alpha\beta\gamma = 3/8 < 2$),
$\varepsilon = 1$, and $\eta = 3\pi/8$:
1. The paper's condition $\frac{\pi\alpha\beta\gamma}{2} < \eta \le \min(\pi, \pi\alpha\beta\gamma)$
   holds ($\frac{3\pi}{16} < \frac{3\pi}{8} \le \frac{3\pi}{8}$).
2. Yet $\eta_\gamma = \eta / (\alpha\beta) = 3\pi/2 > \pi$, so the negative real point $z = -2$
   lies in $\Omega^{(+)}(\varepsilon_\gamma; \eta_\gamma)$ on the branch cut $(-\infty, 0)$. -/
theorem erratum_branch_cut_crossing_counterexample :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let γ : ℝ := 3 / 2
    let ε : ℝ := 1
    let η : ℝ := 3 * π / 8
    0 < α ∧ α < 2 ∧ 0 < β ∧ β < 2 ∧ 0 < γ ∧ γ < 2 ∧ α * β * γ < 2 ∧
      0 < ε ∧ π * (α * β * γ) / 2 < η ∧ η ≤ min π (π * (α * β * γ)) ∧
      π < rescaledAngle η (α * β) ∧
      ((-2 : ℝ) : ℂ) ∈ hankelRightRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · linarith [Real.pi_pos]
  · refine le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · rw [rescaledAngle_def]
    have hval : 3 * π / 8 / (1 / 2 * (1 / 2)) = 3 * π / 2 := by ring
    rw [hval]
    linarith [Real.pi_pos]
  · apply mem_hankelRightRegion_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [rescaledRadius_def, Real.one_rpow, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
      norm_num
    · rw [Complex.arg_ofReal_of_neg (by norm_num), abs_of_pos Real.pi_pos, rescaledAngle_def]
      have hval : 3 * π / 8 / (1 / 2 * (1 / 2)) = 3 * π / 2 := by ring
      rw [hval]
      linarith [Real.pi_pos]

/-! ### Erratum 3: $O$ vs. $o$ Remainder Order in Asymptotic Expansions -/

/-- **Counterexample to $o(|z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1})$ remainder (Erratum 3)**:
For $n = 1$, $\alpha_1 = 1$, $\mu = 1/2$, $r_1 = 1$, and $z_1(t) = -t$ ($t \to +\infty$),
the $r_1 = 1$ truncation remainder has leading term $-\Gamma(-3/2)^{-1} t^{-2} \ne 0$, so it is
$O(t^{-2}) = O(\mathrm{asymptoticRemainderGauge}\ ![1]\ ![-t])$, not
$o(\mathrm{asymptoticRemainderGauge}\ ![1]\ ![-t])$. -/
theorem erratum_asymptotic_littleO_shift_counterexample :
    let α : Fin 1 → ℝ := ![1]
    let μ : ℂ := (1 / 2 : ℝ)
    let r : Fin 1 → ℕ := ![1]
    let z : ℝ → Fin 1 → ℂ := fun t ↦ ![((-t : ℝ) : ℂ)]
    ¬ ((fun t : ℝ ↦
        multivariateMittagLeffler (fun j : Fin 1 ↦ (α j : ℂ)) μ (z t) -
          asymptoticPrincipalSum α μ r (z t)) =o[atTop]
        (fun t : ℝ ↦ asymptoticRemainderGauge r (z t))) := by
  dsimp only
  intro hlittleO
  have hα : ∀ j : Fin 1, 0 < (![(1 : ℝ)] j) := fun j ↦ by fin_cases j; norm_num
  have hα₂ : ∀ j : Fin 1, (![(1 : ℝ)] j) < 2 := fun j ↦ by fin_cases j; norm_num
  have hprod : (∏ j : Fin 1, ![(1 : ℝ)] j) = 1 := by simp
  have hprod2 : (∏ j : Fin 1, ![(1 : ℝ)] j) < 2 := by rw [hprod]; norm_num
  have hτ₁ : π * (∏ j : Fin 1, ![(1 : ℝ)] j) / 2 < 3 * π / 4 := by
    rw [hprod, mul_one]; linarith [Real.pi_pos]
  have hτ₂ : 3 * π / 4 < min π (π * (∏ j : Fin 1, ![(1 : ℝ)] j)) := by
    rw [hprod, mul_one, min_self]; linarith [Real.pi_pos]
  have hz_top : ∀ j : Fin 1, Tendsto (fun t : ℝ ↦ ‖(![((-t : ℝ) : ℂ)] j)‖) atTop atTop := by
    intro j; fin_cases j
    refine tendsto_atTop_mono (fun t : ℝ ↦ ?_) tendsto_id
    simp [le_abs_self]
  have hz_arg : ∀ᶠ t : ℝ in atTop, ∀ j : Fin 1,
      (3 * π / 4) / betaScale ![1] j ≤ |((![((-t : ℝ) : ℂ)] j)).arg| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht j
    fin_cases j
    have hβ : betaScale ![1] 0 = 1 := by simp [betaScale_def]
    change (3 * π / 4) / betaScale ![1] 0 ≤ |((-t : ℝ) : ℂ).arg|
    rw [hβ, div_one, Complex.arg_ofReal_of_neg (by linarith), abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  have hbigO2 := multivariateMittagLeffler_asymptotic_outer hα hα₂ hprod2
    ((1 / 2 : ℝ) : ℂ) hτ₁ hτ₂ ![2] hz_top hz_arg
  have hgam_rel : Complex.Gamma (((1 / 2 : ℝ) : ℂ)) =
      (3 / 4 : ℂ) * Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 2) := by
    have h1 : Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 2 + 1) =
        (((1 / 2 : ℝ) : ℂ) - 2) * Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 2) :=
      Complex.Gamma_add_one _ (by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this)
    have h2 : Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 1 + 1) =
        (((1 / 2 : ℝ) : ℂ) - 1) * Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 1) :=
      Complex.Gamma_add_one _ (by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this)
    have ha : ((1 / 2 : ℝ) : ℂ) - 2 + 1 = ((1 / 2 : ℝ) : ℂ) - 1 := by push_cast; ring
    have hb : ((1 / 2 : ℝ) : ℂ) - 1 + 1 = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hb] at h2
    rw [ha] at h1
    rw [h2, h1]
    push_cast
    ring
  have hgam_half_ne : Complex.Gamma ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re)
  have hgam_ne : Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hgam_rel
    exact hgam_half_ne hgam_rel
  let c₀ : ℝ := ‖(Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 2))⁻¹‖
  have hc₀ : 0 < c₀ := norm_pos_iff.mpr (inv_ne_zero hgam_ne)
  obtain ⟨C₂, hC₂⟩ := hbigO2.bound
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlittleO.bound (by positivity : 0 < c₀ / 4))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hC₂
  let t : ℝ := max 1 (max T₁ (max T₂ (2 * (|C₂| + 1) / c₀ + 1)))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have h1 := hT₁ t (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 := hT₂ t (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hg1 : asymptoticRemainderGauge ![1] ![((-t : ℝ) : ℂ)] = t⁻¹ ^ 2 := by
    rw [asymptoticRemainderGauge_def]
    simp [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    ring
  have hg2 : asymptoticRemainderGauge ![2] ![((-t : ℝ) : ℂ)] = t⁻¹ ^ 3 := by
    rw [asymptoticRemainderGauge_def]
    simp [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    ring
  have hdiff_prin : asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![2] ![((-t : ℝ) : ℂ)] -
      asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![1] ![((-t : ℝ) : ℂ)] =
      -((((-t : ℝ) : ℂ) ^ 2)⁻¹ / Complex.Gamma (((1 / 2 : ℝ) : ℂ) - 2)) := by
    rw [asymptoticPrincipalSum_def, asymptoticPrincipalSum_def]
    have hpi1 : (Finset.univ : Finset (Fin 1)).pi (fun j : Fin 1 ↦ Finset.Icc 1 (![1] j)) =
        {fun _ _ ↦ 1} := by
      ext k
      simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left, Finset.mem_singleton]
      refine ⟨fun h ↦ funext fun j ↦ funext fun hj ↦ ?_, fun h j ↦ ?_⟩
      · fin_cases j
        have hb := Finset.mem_Icc.mp (h 0)
        simp at hb
        simpa using le_antisymm hb.2 hb.1
      · fin_cases j; rw [h]; simp
    have hpi2 : (Finset.univ : Finset (Fin 1)).pi (fun j : Fin 1 ↦ Finset.Icc 1 (![2] j)) =
        {fun _ _ ↦ 1, fun _ _ ↦ 2} := by
      ext k
      simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
      · have h0 : 1 ≤ k 0 (Finset.mem_univ 0) ∧ k 0 (Finset.mem_univ 0) ≤ 2 :=
          Finset.mem_Icc.mp (h 0)
        have hcase : k 0 (Finset.mem_univ 0) = 1 ∨ k 0 (Finset.mem_univ 0) = 2 := by omega
        rcases hcase with h1' | h2'
        · left; ext j hj; fin_cases j; exact h1'
        · right; ext j hj; fin_cases j; exact h2'
      · fin_cases j
        rcases h with rfl | rfl <;> simp
    have hnot : (fun (a : Fin 1) (_ : a ∈ Finset.univ) ↦ (1 : ℕ)) ∉
        ({fun (a : Fin 1) (_ : a ∈ Finset.univ) ↦ (2 : ℕ)} :
          Finset ((a : Fin 1) → a ∈ Finset.univ → ℕ)) := by
      rw [Finset.mem_singleton]
      intro h
      exact absurd (congrFun (congrFun h 0) (Finset.mem_univ 0)) (by decide)
    rw [hpi1, hpi2]
    rw [Finset.sum_insert hnot, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.cons_val_zero, pow_one, Nat.cast_one,
      Complex.ofReal_one, one_mul, Nat.cast_ofNat]
    ring
  rw [hg1, Real.norm_of_nonneg (by positivity)] at h1
  rw [hg2, Real.norm_of_nonneg (by positivity)] at h2
  have hnorm_diff : ‖asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![2] ![((-t : ℝ) : ℂ)] -
      asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![1] ![((-t : ℝ) : ℂ)]‖ =
      c₀ * t⁻¹ ^ 2 := by
    rw [hdiff_prin, norm_neg, norm_div, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonpos (by linarith), neg_neg, div_eq_mul_inv, mul_comm]
    dsimp only [c₀]
    rw [norm_inv, inv_pow]
  have htri : c₀ * t⁻¹ ^ 2 ≤
      ‖multivariateMittagLeffler (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
        ![((-t : ℝ) : ℂ)] -
        asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![1] ![((-t : ℝ) : ℂ)]‖ +
      ‖multivariateMittagLeffler (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
        ![((-t : ℝ) : ℂ)] -
        asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![2] ![((-t : ℝ) : ℂ)]‖ := by
    rw [← hnorm_diff]
    have heq : asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![2] ![((-t : ℝ) : ℂ)] -
        asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![1] ![((-t : ℝ) : ℂ)] =
        (multivariateMittagLeffler (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
          ![((-t : ℝ) : ℂ)] -
          asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![1] ![((-t : ℝ) : ℂ)]) -
        (multivariateMittagLeffler (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
          ![((-t : ℝ) : ℂ)] -
          asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![2] ![((-t : ℝ) : ℂ)]) := by ring
    rw [heq]
    exact norm_sub_le _ _
  have ht_big : 2 * (|C₂| + 1) / c₀ ≤ t := by
    have hmax : 2 * (|C₂| + 1) / c₀ + 1 ≤ t :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hC₂_bound : C₂ * t⁻¹ ^ 3 ≤ (c₀ / 2) * t⁻¹ ^ 2 := by
    have h1' : C₂ ≤ |C₂| + 1 := by linarith [le_abs_self C₂]
    have h2' : (|C₂| + 1) * t⁻¹ ≤ c₀ / 2 := by
      rw [div_eq_mul_inv] at ht_big
      have hinv := inv_anti₀ (by positivity) ht_big
      calc (|C₂| + 1) * t⁻¹ ≤ (|C₂| + 1) * (2 * (|C₂| + 1) * c₀⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = c₀ / 2 := by field_simp [hc₀.ne', show (|C₂| + 1) ≠ 0 by positivity]
    calc C₂ * t⁻¹ ^ 3 = (C₂ * t⁻¹) * t⁻¹ ^ 2 := by ring
      _ ≤ ((|C₂| + 1) * t⁻¹) * t⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1' (by positivity)) (by positivity)
      _ ≤ (c₀ / 2) * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h2' (by positivity)
  have hsum_le : c₀ * t⁻¹ ^ 2 ≤ (3 / 4) * (c₀ * t⁻¹ ^ 2) := by
    calc c₀ * t⁻¹ ^ 2 ≤
          ‖multivariateMittagLeffler (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
            ![((-t : ℝ) : ℂ)] -
            asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![1] ![((-t : ℝ) : ℂ)]‖ +
          ‖multivariateMittagLeffler (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ)
            ![((-t : ℝ) : ℂ)] -
            asymptoticPrincipalSum ![1] ((1 / 2 : ℝ) : ℂ) ![2] ![((-t : ℝ) : ℂ)]‖ := htri
      _ ≤ (c₀ / 4) * t⁻¹ ^ 2 + C₂ * t⁻¹ ^ 3 := add_le_add h1 h2
      _ ≤ (c₀ / 4) * t⁻¹ ^ 2 + (c₀ / 2) * t⁻¹ ^ 2 := add_le_add_right hC₂_bound _
      _ = (3 / 4) * (c₀ * t⁻¹ ^ 2) := by ring
  have hpos_full : 0 < c₀ * t⁻¹ ^ 2 := by positivity
  linarith

end Papers.arxiv_2607_19103
