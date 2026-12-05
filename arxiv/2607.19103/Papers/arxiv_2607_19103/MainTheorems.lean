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

public import Papers.arxiv_2607_19103.Asymptotics

import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sectorial Asymptotic Expansions (Theorem 5.3, Theorem 4.1, Lemma 2.3) and Non-Vacuity

Derives the effective remainder estimates and complete sectorial asymptotic expansions for:
- the $n$-variable Mittag-Leffler function **Theorem 5.3**,
- the three-variable Mittag-Leffler function **Theorem 4.1**,
- the two-variable Mittag-Leffler function **Lemma 2.3**,
together with concrete joint non-vacuity checks on non-degenerate parameter tuples.

## Main declarations

- `Papers.arxiv_2607_19103.multivariateMittagLeffler_outer_remainder_bound`,
  `Papers.arxiv_2607_19103.multivariateMittagLeffler_inner_remainder_bound`: effective uniform
  remainder constants for the multivariate asymptotic expansion.
- `Papers.arxiv_2607_19103.multivariateMittagLeffler_asymptotic_outer`,
  `Papers.arxiv_2607_19103.multivariateMittagLeffler_asymptotic_inner`,
  `Papers.arxiv_2607_19103.multivariateMittagLeffler_asymptotic_outer_littleO`,
  `Papers.arxiv_2607_19103.multivariateMittagLeffler_asymptotic_inner_littleO`:
  **Theorem 5.3** in Big-O and shifted little-o forms.
- `Papers.arxiv_2607_19103.threeVarMittagLeffler_asymptotic_outer`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_asymptotic_inner`: **Theorem 4.1**.
- `Papers.arxiv_2607_19103.twoVarMittagLeffler_asymptotic_outer`,
  `Papers.arxiv_2607_19103.twoVarMittagLeffler_asymptotic_inner`: **Lemma 2.3**.
- `Papers.arxiv_2607_19103.nonvacuity_lemma3_1_and_lemma5_1`,
  `Papers.arxiv_2607_19103.nonvacuity_lemma3_2_and_lemma5_2`: joint non-vacuity witnesses on
  non-degenerate parameter tuples.

## Source correspondence

* `main__3_.tex` (`arXiv:2607.19103`):
  - Section 2, Lemma 2.3.
  - Section 4, Theorem 4.1.
  - Section 5, Theorem 5.3.

## Formalization Notes

See `README.md#formalization-notes`: the inner-sector asymptotic expansions (Lemma 2.3(i),
Theorem 4.1(ii), and Theorem 5.3(ii)) require pairwise distinct transformed poles
$z_l^{\alpha_i / \alpha_l} \ne z_i$ ($i \ne l$) and $\tau < \pi \min_{1 \le j \le n} \beta_j$
(respectively $\tau < \pi \min(\alpha, \beta)$ in Lemma 2.3(i) and
$\tau < \pi \min(\beta\gamma, \alpha\gamma, \alpha\beta)$ in Theorem 4.1(ii)). Moreover, the
$r$-term truncation remainder is $O(\sum_j |z_j|^{-r_j} \prod_p |z_p|^{-1})$ (equivalently
$o(\sum_j |z_j|^{-(r_j - 1)} \prod_p |z_p|^{-1})$), rather than
$o(\sum_j |z_j|^{-r_j} \prod_p |z_p|^{-1})$.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-! ### Effective Quantitative Remainder Estimates -/

private lemma cos_lt_one_of_pos_of_lt_two_pi {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2 * π) :
    Real.cos x < 1 := by
  rcases le_total x π with hle | hge
  · calc Real.cos x < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, hle⟩ hx0
      _ = 1 := Real.cos_zero
  · have hpos : 0 < 2 * π - x := by linarith
    have hle' : 2 * π - x ≤ π := by linarith
    calc Real.cos x = Real.cos (2 * π - x) := (Real.cos_two_pi_sub x).symm
      _ < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle'⟩ hpos
      _ = 1 := Real.cos_zero

/-- Effective uniform outer-sector remainder bound in **Theorem 5.3(i)**: for
$\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \tau < \min(\pi, \pi \prod_{j=1}^n \alpha_j)$, there
exists $C > 0$ such that whenever $\|z_j\| \ge 2$ and $\tau / \beta_j \le |\arg z_j|$ for all
$j = 1, \dots, n$,
$$\left\|E_{\alpha_1, \dots, \alpha_n}(z; \mu) -
  (-1)^n \sum_{k_1=1}^{r_1} \cdots \sum_{k_n=1}^{r_n}
    \frac{\prod_{j=1}^n z_j^{-k_j}}{\Gamma(\mu - \sum_{j=1}^n k_j \alpha_j)}\right\|
  \le C \sum_{j=1}^n \|z_j\|^{-r_j} \prod_{p=1}^n \|z_p\|^{-1}.$$ -/
theorem multivariateMittagLeffler_outer_remainder_bound {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (hα₂ : ∀ j : Fin n, α j < 2)
    (hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {τ : ℝ}
    (hτ₁ : π * (∏ j : Fin n, α j) / 2 < τ)
    (hτ₂ : τ < min π (π * (∏ j : Fin n, α j))) (r : Fin n → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin n → ℂ,
      (∀ j : Fin n, 2 ≤ ‖z j‖) →
      (∀ j : Fin n, τ / betaScale α j ≤ |(z j).arg|) →
      ‖multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z -
          asymptoticPrincipalSum α μ r z‖ ≤
        C * asymptoticRemainderGauge r z := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  let θ : ℝ := (π * b / 2 + τ) / 2
  have hθ₁ : π * b / 2 < θ := by dsimp only [θ]; linarith
  have hθτ : θ < τ := by dsimp only [θ]; linarith
  have hθ₂ : θ ≤ min π (π * b) := le_trans hθτ.le hτ₂.le
  let c : Fin n → ℝ := fun j ↦ (1 - Real.cos ((τ - θ) / betaScale α j)) / 2
  have hc : ∀ j : Fin n, 0 < c j := by
    intro j
    have hβ : 0 < betaScale α j := betaScale_pos hα j
    have hβα : betaScale α j * α j = b := betaScale_mul_self α j (hα j).ne'
    have hpos : 0 < (τ - θ) / betaScale α j := div_pos (sub_pos.mpr hθτ) hβ
    have hlt2pi : (τ - θ) / betaScale α j < 2 * π := by
      rw [div_lt_iff₀ hβ]
      have hτ_b : τ < π * b := lt_of_lt_of_le hτ₂ (min_le_right _ _)
      have hθ_pos : 0 < θ := lt_trans (by positivity) hθ₁
      have hα_lt2 := hα₂ j
      have h1 : π * b < 2 * π * betaScale α j := by
        rw [← hβα]
        nlinarith [Real.pi_pos, mul_pos Real.pi_pos hβ]
      linarith
    have hcos := cos_lt_one_of_pos_of_lt_two_pi hpos hlt2pi
    dsimp only [c]; linarith
  obtain ⟨K, hK_pos, hK⟩ :=
    exists_kernel_decomp_constant hα μ hθ₁ (le_trans hθ₂ (min_le_right _ _)) r
  have hprod_c_pos : 0 < ∏ j : Fin n, (c j)⁻¹ :=
    Finset.prod_pos fun j _ ↦ inv_pos.mpr (hc j)
  refine ⟨K * (∏ j : Fin n, (c j)⁻¹) + 1, by positivity, fun z hz2 hz_arg ↦ ?_⟩
  have hz_left : ∀ j : Fin n,
      z j ∈ hankelLeftRegion (rescaledRadius 1 (betaScale α j))
        (rescaledAngle θ (betaScale α j)) := by
    intro j
    apply mem_hankelLeftRegion_iff.mpr
    right
    rw [rescaledAngle_def]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right hθτ (betaScale_pos hα j)) (hz_arg j)
  have hML := multivariateMittagLeffler_eq_hankelLogPolarIntegral hα hα₂ hprod μ zero_lt_one
    hθ₁ hθ₂ hz_left
  rw [Real.log_one] at hML
  rw [hML]
  have hbound := hK z c hc hz2 fun j w hw ↦ by
    have hw_re : 0 ≤ w.re := by rcases hw with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hw_im : |w.im| ≤ θ := by rcases hw with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    exact outer_sector_denom_lb (betaScale_pos hα j) hθτ (hz_arg j) hw_re hw_im
  have hgauge_nn : 0 ≤ asymptoticRemainderGauge r z :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  nlinarith

/-- Effective uniform inner-sector remainder bound in **Theorem 5.3(ii)**: for
$\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \tau < \min(\pi, \pi \prod_{j=1}^n \alpha_j)$ and
$\tau < \pi \min_{1 \le j \le n} \beta_j$, there exists $C > 0$ such that whenever $\|z_j\| \ge 2$,
$|\arg z_j| \le \tau / \beta_j$, and $z_l^{\alpha_i / \alpha_l} \ne z_i$ ($i \ne l$),
$$\left\|E_{\alpha_1, \dots, \alpha_n}(z; \mu) -
  \sum_{l=1}^n R_l(\alpha, \mu, z) -
  (-1)^n \sum_{k_1=1}^{r_1} \cdots \sum_{k_n=1}^{r_n}
    \frac{\prod_{j=1}^n z_j^{-k_j}}{\Gamma(\mu - \sum_{j=1}^n k_j \alpha_j)}\right\|
  \le C \sum_{j=1}^n \|z_j\|^{-r_j} \prod_{p=1}^n \|z_p\|^{-1}.$$ -/
theorem multivariateMittagLeffler_inner_remainder_bound {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (hα₂ : ∀ j : Fin n, α j < 2)
    (hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {τ : ℝ}
    (hτ₁ : π * (∏ j : Fin n, α j) / 2 < τ)
    (hτ₂ : τ < min π (π * (∏ j : Fin n, α j)))
    (hτ_min : ∀ j : Fin n, τ < π * betaScale α j) (r : Fin n → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Fin n → ℂ,
      (∀ j : Fin n, 2 ≤ ‖z j‖) →
      (∀ j : Fin n, |(z j).arg| ≤ τ / betaScale α j) →
      (∀ l i : Fin n, i ≠ l → z l ^ ((α i : ℂ) / (α l : ℂ)) ≠ z i) →
      ‖multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z -
          (∑ l : Fin n, multivariateResidueTerm α μ z l) -
          asymptoticPrincipalSum α μ r z‖ ≤
        C * asymptoticRemainderGauge r z := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hex_θ : ∃ θ : ℝ, τ < θ ∧ θ ≤ min π (π * b) ∧ ∀ j : Fin n, θ ≤ π * betaScale α j := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let m0 : ℝ := min π (π * b)
      have hm0 : τ < m0 := hτ₂
      refine ⟨(τ + m0) / 2, by linarith, ?_, fun j ↦ Fin.elim0 j⟩
      change (τ + m0) / 2 ≤ m0
      linarith
    · have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      let m_min : ℝ := Finset.univ.inf' huniv fun j : Fin n ↦ π * betaScale α j
      have hτ_m : τ < m_min := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦ hτ_min j
      refine ⟨(τ + min (min π (π * b)) m_min) / 2, ?_, ?_, fun j ↦ ?_⟩
      · have hlt : τ < min (min π (π * b)) m_min := lt_min hτ₂ hτ_m
        linarith
      · have hle : min (min π (π * b)) m_min ≤ min π (π * b) := min_le_left _ _
        have hlt : τ < min (min π (π * b)) m_min := lt_min hτ₂ hτ_m
        linarith
      · have hle1 : min (min π (π * b)) m_min ≤ m_min := min_le_right _ _
        have hle2 : m_min ≤ π * betaScale α j :=
          Finset.inf'_le (fun i : Fin n ↦ π * betaScale α i) (Finset.mem_univ j)
        have hlt : τ < min (min π (π * b)) m_min := lt_min hτ₂ hτ_m
        linarith
  obtain ⟨θ, hτθ, hθ₂, hθ_min⟩ := hex_θ
  have hθ₁ : π * b / 2 < θ := lt_trans hτ₁ hτθ
  let c : Fin n → ℝ := fun j ↦ min ((1 - Real.cos ((θ - τ) / betaScale α j)) / 2) (1 / 2)
  have hc : ∀ j : Fin n, 0 < c j := by
    intro j
    have hβ : 0 < betaScale α j := betaScale_pos hα j
    have hpos : 0 < (θ - τ) / betaScale α j := div_pos (sub_pos.mpr hτθ) hβ
    have hlt2pi : (θ - τ) / betaScale α j < 2 * π := by
      have hle_pi : (θ - τ) / betaScale α j ≤ π := by
        rw [div_le_iff₀ hβ]
        linarith [hθ_min j, show 0 < τ from lt_trans (by positivity) hτ₁]
      linarith [Real.pi_pos]
    have hcos := cos_lt_one_of_pos_of_lt_two_pi hpos hlt2pi
    dsimp only [c]
    exact lt_min (by linarith) (by norm_num)
  obtain ⟨K, hK_pos, hK⟩ :=
    exists_kernel_decomp_constant hα μ hθ₁ (le_trans hθ₂ (min_le_right _ _)) r
  have hprod_c_pos : 0 < ∏ j : Fin n, (c j)⁻¹ :=
    Finset.prod_pos fun j _ ↦ inv_pos.mpr (hc j)
  refine ⟨K * (∏ j : Fin n, (c j)⁻¹) + 1, by positivity, fun z hz2 hz_arg hpoles ↦ ?_⟩
  have hz_right : ∀ j : Fin n,
      z j ∈ hankelRightRegion (rescaledRadius 1 (betaScale α j))
        (rescaledAngle θ (betaScale α j)) := by
    intro j
    apply mem_hankelRightRegion_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [rescaledRadius_def, Real.one_rpow]
      linarith [hz2 j]
    · rw [rescaledAngle_def]
      exact lt_of_le_of_lt (hz_arg j) (div_lt_div_of_pos_right hτθ (betaScale_pos hα j))
  have hML := multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral_all
    hα hα₂ hprod μ zero_lt_one hθ₁ hθ₂ hθ_min hz_right hpoles
  rw [Real.log_one] at hML
  rw [hML, add_sub_cancel_left]
  have hbound := hK z c hc hz2 fun j w hw ↦
    inner_sector_denom_lb (betaScale_pos hα j) hτθ (hθ_min j) (hz_arg j) (hz2 j) hw
  have hgauge_nn : 0 ≤ asymptoticRemainderGauge r z :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  nlinarith

/-! ### Theorem 5.3: Multivariate Sectorial Asymptotic Expansions -/

private lemma asymptoticRemainderGauge_isLittleO_shift {n : ℕ} {r : Fin n → ℕ}
    (hr : ∀ j : Fin n, 1 ≤ r j) {ι : Type*} {l : Filter ι} {z : ι → Fin n → ℂ}
    (hz_top : ∀ j : Fin n, Tendsto (fun t ↦ ‖z t j‖) l atTop) :
    (fun t ↦ asymptoticRemainderGauge r (z t)) =o[l]
      (fun t ↦ asymptoticRemainderGauge (fun j ↦ r j - 1) (z t)) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hev_j : ∀ j : Fin n, ∀ᶠ t in l,
      (‖z t j‖ ^ r j)⁻¹ * (∏ p : Fin n, ‖z t p‖⁻¹) ≤
        c * ((‖z t j‖ ^ (r j - 1))⁻¹ * (∏ p : Fin n, ‖z t p‖⁻¹)) := by
    intro j
    filter_upwards [(hz_top j).eventually_ge_atTop (max 1 c⁻¹)] with t ht
    have hnorm_ge1 : 1 ≤ ‖z t j‖ := le_trans (le_max_left _ _) ht
    have hnorm_pos : 0 < ‖z t j‖ := lt_of_lt_of_le zero_lt_one hnorm_ge1
    have hcinv_le : c⁻¹ ≤ ‖z t j‖ := le_trans (le_max_right _ _) ht
    have hinv_le : ‖z t j‖⁻¹ ≤ c := by
      have h1 := inv_anti₀ (inv_pos.mpr hc) hcinv_le
      rwa [inv_inv] at h1
    have hr_eq : r j = (r j - 1) + 1 := (Nat.sub_add_cancel (hr j)).symm
    have hpow_eq : (‖z t j‖ ^ r j)⁻¹ = ‖z t j‖⁻¹ * (‖z t j‖ ^ (r j - 1))⁻¹ := by
      conv_lhs => rw [hr_eq, pow_succ', mul_inv]
    rw [hpow_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
  filter_upwards [eventually_all.mpr hev_j] with t ht
  have h1 : 0 ≤ asymptoticRemainderGauge r (z t) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have h2 : 0 ≤ asymptoticRemainderGauge (fun j ↦ r j - 1) (z t) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  rw [asymptoticRemainderGauge_def, asymptoticRemainderGauge_def]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ ht j

/-- **Theorem 5.3(i) (`\label{thm5.3}`, outer sector, Big-O remainder)**:
For $0 < \alpha_1, \dots, \alpha_n < 2$, $\prod_{j=1}^n \alpha_j < 2$,
$\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \tau < \min(\pi, \pi \prod_{j=1}^n \alpha_j)$, and
$\tau / \beta_j \le |\arg z_j| \le \pi$ ($j = 1, \dots, n$), as $|z_j| \to \infty$,
$$E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu) =
  (-1)^n \sum_{k_1=1}^{r_1} \cdots \sum_{k_n=1}^{r_n}
    \frac{\prod_{j=1}^n z_j^{-k_j}}{\Gamma(\mu - \sum_{j=1}^n k_j \alpha_j)} +
  O\!\left(\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1}\right).$$ -/
theorem multivariateMittagLeffler_asymptotic_outer {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (hα₂ : ∀ j : Fin n, α j < 2)
    (hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {τ : ℝ}
    (hτ₁ : π * (∏ j : Fin n, α j) / 2 < τ)
    (hτ₂ : τ < min π (π * (∏ j : Fin n, α j))) (r : Fin n → ℕ)
    {ι : Type*} {l : Filter ι} {z : ι → Fin n → ℂ}
    (hz_top : ∀ j : Fin n, Tendsto (fun t ↦ ‖z t j‖) l atTop)
    (hz_arg : ∀ᶠ t in l, ∀ j : Fin n, τ / betaScale α j ≤ |(z t j).arg|) :
    (fun t ↦ multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ (z t) -
      asymptoticPrincipalSum α μ r (z t)) =O[l]
      (fun t ↦ asymptoticRemainderGauge r (z t)) := by
  obtain ⟨C, _, hC⟩ := multivariateMittagLeffler_outer_remainder_bound hα hα₂ hprod μ hτ₁ hτ₂ r
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev_norm : ∀ᶠ t in l, ∀ j : Fin n, 2 ≤ ‖z t j‖ :=
    eventually_all.mpr fun j ↦ (hz_top j).eventually_ge_atTop 2
  filter_upwards [hev_norm, hz_arg] with t hn ha
  have hgauge_nn : 0 ≤ asymptoticRemainderGauge r (z t) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  rw [Real.norm_of_nonneg hgauge_nn]
  exact hC (z t) hn ha

/-- **Theorem 5.3(i) (`\label{thm5.3}`, outer sector, shifted little-o form)**:
For $r_j \ge 1$, the remainder after the $r$-term sum is
$o(\sum_{j=1}^n |z_j|^{-(r_j - 1)} \prod_{p=1}^n |z_p|^{-1})$. -/
theorem multivariateMittagLeffler_asymptotic_outer_littleO {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (hα₂ : ∀ j : Fin n, α j < 2)
    (hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {τ : ℝ}
    (hτ₁ : π * (∏ j : Fin n, α j) / 2 < τ)
    (hτ₂ : τ < min π (π * (∏ j : Fin n, α j))) {r : Fin n → ℕ}
    (hr : ∀ j : Fin n, 1 ≤ r j)
    {ι : Type*} {l : Filter ι} {z : ι → Fin n → ℂ}
    (hz_top : ∀ j : Fin n, Tendsto (fun t ↦ ‖z t j‖) l atTop)
    (hz_arg : ∀ᶠ t in l, ∀ j : Fin n, τ / betaScale α j ≤ |(z t j).arg|) :
    (fun t ↦ multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ (z t) -
      asymptoticPrincipalSum α μ r (z t)) =o[l]
      (fun t ↦ asymptoticRemainderGauge (fun j ↦ r j - 1) (z t)) :=
  (multivariateMittagLeffler_asymptotic_outer hα hα₂ hprod μ hτ₁ hτ₂ r
    hz_top hz_arg).trans_isLittleO (asymptoticRemainderGauge_isLittleO_shift hr hz_top)

/-- **Theorem 5.3(ii) (`\label{thm5.3}`, inner sector, Big-O remainder)**:
For $0 < \alpha_1, \dots, \alpha_n < 2$, $\prod_{j=1}^n \alpha_j < 2$,
$\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \tau < \min(\pi, \pi \prod_{j=1}^n \alpha_j)$,
$\tau < \pi \min_{1 \le j \le n} \beta_j$, $|\arg z_j| \le \tau / \beta_j$, and
$z_l^{\alpha_i / \alpha_l} \ne z_i$ ($i \ne l$), as $|z_j| \to \infty$,
$$E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu) =
  \sum_{l=1}^n \frac{1}{\alpha_l}
    \frac{\mathrm{e}^{z_l^{1/\alpha_l}} z_l^{\frac{\gamma_l + 1 - \mu}{\alpha_l}}}
         {\prod_{i \ne l} (z_l^{\alpha_i / \alpha_l} - z_i)} +
  (-1)^n \sum_{k_1=1}^{r_1} \cdots \sum_{k_n=1}^{r_n}
    \frac{\prod_{j=1}^n z_j^{-k_j}}{\Gamma(\mu - \sum_{j=1}^n k_j \alpha_j)} +
  O\!\left(\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1}\right).$$ -/
theorem multivariateMittagLeffler_asymptotic_inner {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (hα₂ : ∀ j : Fin n, α j < 2)
    (hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {τ : ℝ}
    (hτ₁ : π * (∏ j : Fin n, α j) / 2 < τ)
    (hτ₂ : τ < min π (π * (∏ j : Fin n, α j)))
    (hτ_min : ∀ j : Fin n, τ < π * betaScale α j) (r : Fin n → ℕ)
    {ι : Type*} {l : Filter ι} {z : ι → Fin n → ℂ}
    (hz_top : ∀ j : Fin n, Tendsto (fun t ↦ ‖z t j‖) l atTop)
    (hz_arg : ∀ᶠ t in l, ∀ j : Fin n, |(z t j).arg| ≤ τ / betaScale α j)
    (hpoles : ∀ᶠ t in l, ∀ m i : Fin n, i ≠ m →
      (z t m) ^ ((α i : ℂ) / (α m : ℂ)) ≠ z t i) :
    (fun t ↦ multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ (z t) -
      (∑ m : Fin n, multivariateResidueTerm α μ (z t) m) -
      asymptoticPrincipalSum α μ r (z t)) =O[l]
      (fun t ↦ asymptoticRemainderGauge r (z t)) := by
  obtain ⟨C, _, hC⟩ :=
    multivariateMittagLeffler_inner_remainder_bound hα hα₂ hprod μ hτ₁ hτ₂ hτ_min r
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev_norm : ∀ᶠ t in l, ∀ j : Fin n, 2 ≤ ‖z t j‖ :=
    eventually_all.mpr fun j ↦ (hz_top j).eventually_ge_atTop 2
  filter_upwards [hev_norm, hz_arg, hpoles] with t hn ha hp
  have hgauge_nn : 0 ≤ asymptoticRemainderGauge r (z t) :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  rw [Real.norm_of_nonneg hgauge_nn]
  exact hC (z t) hn ha hp

/-- **Theorem 5.3(ii) (`\label{thm5.3}`, inner sector, shifted little-o form)**:
For $r_j \ge 1$, the remainder after the residue and $r$-term sums is
$o(\sum_{j=1}^n |z_j|^{-(r_j - 1)} \prod_{p=1}^n |z_p|^{-1})$. -/
theorem multivariateMittagLeffler_asymptotic_inner_littleO {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (hα₂ : ∀ j : Fin n, α j < 2)
    (hprod : (∏ j : Fin n, α j) < 2) (μ : ℂ) {τ : ℝ}
    (hτ₁ : π * (∏ j : Fin n, α j) / 2 < τ)
    (hτ₂ : τ < min π (π * (∏ j : Fin n, α j)))
    (hτ_min : ∀ j : Fin n, τ < π * betaScale α j) {r : Fin n → ℕ}
    (hr : ∀ j : Fin n, 1 ≤ r j)
    {ι : Type*} {l : Filter ι} {z : ι → Fin n → ℂ}
    (hz_top : ∀ j : Fin n, Tendsto (fun t ↦ ‖z t j‖) l atTop)
    (hz_arg : ∀ᶠ t in l, ∀ j : Fin n, |(z t j).arg| ≤ τ / betaScale α j)
    (hpoles : ∀ᶠ t in l, ∀ m i : Fin n, i ≠ m →
      (z t m) ^ ((α i : ℂ) / (α m : ℂ)) ≠ z t i) :
    (fun t ↦ multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ (z t) -
      (∑ m : Fin n, multivariateResidueTerm α μ (z t) m) -
      asymptoticPrincipalSum α μ r (z t)) =o[l]
      (fun t ↦ asymptoticRemainderGauge (fun j ↦ r j - 1) (z t)) :=
  (multivariateMittagLeffler_asymptotic_inner hα hα₂ hprod μ hτ₁ hτ₂ hτ_min r
    hz_top hz_arg hpoles).trans_isLittleO
    (asymptoticRemainderGauge_isLittleO_shift hr hz_top)

/-! ### Theorem 4.1 (Three-Variable) and Lemma 2.3 (Two-Variable) Specializations -/

/-- **Theorem 4.1(i) (`\label{thm4.1}`, outer sector)**:
Three-variable specialization of Theorem 5.3(i) for
$\tau / (\beta\gamma) \le |\arg x| \le \pi$, $\tau / (\alpha\gamma) \le |\arg y| \le \pi$,
$\tau / (\alpha\beta) \le |\arg z| \le \pi$. -/
theorem threeVarMittagLeffler_asymptotic_outer {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {τ : ℝ} (hτ₁ : π * (α * β * γ) / 2 < τ)
    (hτ₂ : τ < min π (π * (α * β * γ)))
    (r_α r_β r_γ : ℕ)
    {ι : Type*} {l : Filter ι} {x y z : ι → ℂ}
    (hx_top : Tendsto (fun t ↦ ‖x t‖) l atTop)
    (hy_top : Tendsto (fun t ↦ ‖y t‖) l atTop)
    (hz_top : Tendsto (fun t ↦ ‖z t‖) l atTop)
    (hx_arg : ∀ᶠ t in l, τ / (β * γ) ≤ |(x t).arg|)
    (hy_arg : ∀ᶠ t in l, τ / (α * γ) ≤ |(y t).arg|)
    (hz_arg : ∀ᶠ t in l, τ / (α * β) ≤ |(z t).arg|) :
    (fun t ↦ threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) (x t) (y t) (z t) μ -
      asymptoticPrincipalSum ![α, β, γ] μ ![r_α, r_β, r_γ] ![x t, y t, z t]) =O[l]
      (fun t ↦ asymptoticRemainderGauge ![r_α, r_β, r_γ] ![x t, y t, z t]) := by
  have hvec_pos : ∀ j : Fin 3, 0 < ![α, β, γ] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 3, ![α, β, γ] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 3, ![α, β, γ] j) < 2 := by
    simpa [Fin.prod_univ_three, mul_assoc] using hαβγ
  have hβ0 : betaScale ![α, β, γ] 0 = β * γ := by
    rw [betaScale_def, Fin.prod_univ_three]
    change (α * β * γ) / α = β * γ; field_simp [hα₀.ne']
  have hβ1 : betaScale ![α, β, γ] 1 = α * γ := by
    rw [betaScale_def, Fin.prod_univ_three]
    change (α * β * γ) / β = α * γ; field_simp [hβ₀.ne']
  have hβ2 : betaScale ![α, β, γ] 2 = α * β := by
    rw [betaScale_def, Fin.prod_univ_three]
    change (α * β * γ) / γ = α * β; field_simp [hγ₀.ne']
  have hmain := multivariateMittagLeffler_asymptotic_outer (z := fun t ↦ ![x t, y t, z t])
    hvec_pos hvec_lt hprod_lt μ
    (by simpa [Fin.prod_univ_three, mul_assoc] using hτ₁)
    (by simpa [Fin.prod_univ_three, mul_assoc] using hτ₂)
    ![r_α, r_β, r_γ]
    (fun j ↦ by fin_cases j <;> assumption)
    (by
      filter_upwards [hx_arg, hy_arg, hz_arg] with t hxa hya hza j
      fin_cases j
      · simpa [hβ0] using hxa
      · simpa [hβ1] using hya
      · simpa [hβ2] using hza)
  refine hmain.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [threeVarMittagLeffler_eq_multivariateMittagLeffler]
  congr 2; ext j; fin_cases j <;> rfl

/-- **Theorem 4.1(ii) (`\label{thm4.1}`, inner sector)**:
Three-variable specialization of Theorem 5.3(ii) for
$|\arg x| \le \tau / (\beta\gamma)$, $|\arg y| \le \tau / (\alpha\gamma)$,
$|\arg z| \le \tau / (\alpha\beta)$ with $\tau < \pi \min(\beta\gamma, \alpha\gamma, \alpha\beta)$
and pairwise distinct transformed poles. -/
theorem threeVarMittagLeffler_asymptotic_inner {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hγ₀ : 0 < γ) (hγ₂ : γ < 2) (hαβγ : α * β * γ < 2)
    (μ : ℂ) {τ : ℝ} (hτ₁ : π * (α * β * γ) / 2 < τ)
    (hτ₂ : τ < min π (π * (α * β * γ)))
    (hτ_βγ : τ < π * (β * γ)) (hτ_αγ : τ < π * (α * γ)) (hτ_αβ : τ < π * (α * β))
    (r_α r_β r_γ : ℕ)
    {ι : Type*} {l : Filter ι} {x y z : ι → ℂ}
    (hx_top : Tendsto (fun t ↦ ‖x t‖) l atTop)
    (hy_top : Tendsto (fun t ↦ ‖y t‖) l atTop)
    (hz_top : Tendsto (fun t ↦ ‖z t‖) l atTop)
    (hx_arg : ∀ᶠ t in l, |(x t).arg| ≤ τ / (β * γ))
    (hy_arg : ∀ᶠ t in l, |(y t).arg| ≤ τ / (α * γ))
    (hz_arg : ∀ᶠ t in l, |(z t).arg| ≤ τ / (α * β))
    (hpoles : ∀ᶠ t in l, ∀ m i : Fin 3, i ≠ m →
      (![x t, y t, z t] m) ^ ((![α, β, γ] i : ℂ) / (![α, β, γ] m : ℂ)) ≠ ![x t, y t, z t] i) :
    (fun t ↦ threeVarMittagLeffler (α : ℂ) (β : ℂ) (γ : ℂ) (x t) (y t) (z t) μ -
      (∑ m : Fin 3, multivariateResidueTerm ![α, β, γ] μ ![x t, y t, z t] m) -
      asymptoticPrincipalSum ![α, β, γ] μ ![r_α, r_β, r_γ] ![x t, y t, z t]) =O[l]
      (fun t ↦ asymptoticRemainderGauge ![r_α, r_β, r_γ] ![x t, y t, z t]) := by
  have hvec_pos : ∀ j : Fin 3, 0 < ![α, β, γ] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 3, ![α, β, γ] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 3, ![α, β, γ] j) < 2 := by
    simpa [Fin.prod_univ_three, mul_assoc] using hαβγ
  have hβ0 : betaScale ![α, β, γ] 0 = β * γ := by
    rw [betaScale_def, Fin.prod_univ_three]
    change (α * β * γ) / α = β * γ; field_simp [hα₀.ne']
  have hβ1 : betaScale ![α, β, γ] 1 = α * γ := by
    rw [betaScale_def, Fin.prod_univ_three]
    change (α * β * γ) / β = α * γ; field_simp [hβ₀.ne']
  have hβ2 : betaScale ![α, β, γ] 2 = α * β := by
    rw [betaScale_def, Fin.prod_univ_three]
    change (α * β * γ) / γ = α * β; field_simp [hγ₀.ne']
  have hmain := multivariateMittagLeffler_asymptotic_inner (z := fun t ↦ ![x t, y t, z t])
    hvec_pos hvec_lt hprod_lt μ
    (by simpa [Fin.prod_univ_three, mul_assoc] using hτ₁)
    (by simpa [Fin.prod_univ_three, mul_assoc] using hτ₂)
    (fun j ↦ by fin_cases j <;> simp [hβ0, hβ1, hβ2, hτ_βγ, hτ_αγ, hτ_αβ])
    ![r_α, r_β, r_γ]
    (fun j ↦ by fin_cases j <;> assumption)
    (by
      filter_upwards [hx_arg, hy_arg, hz_arg] with t hxa hya hza j
      fin_cases j
      · simpa [hβ0] using hxa
      · simpa [hβ1] using hya
      · simpa [hβ2] using hza)
    hpoles
  refine hmain.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [threeVarMittagLeffler_eq_multivariateMittagLeffler]
  congr 3; ext j; fin_cases j <;> rfl

/-- **Lemma 2.3(ii) (`\label{l2.3}`, outer sector)**:
Two-variable specialization of Theorem 5.3(i) for
$\tau / \beta \le |\arg x| \le \pi$, $\tau / \alpha \le |\arg y| \le \pi$. -/
theorem twoVarMittagLeffler_asymptotic_outer {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαβ : α * β < 2)
    (μ : ℂ) {τ : ℝ} (hτ₁ : π * (α * β) / 2 < τ) (hτ₂ : τ < min π (π * (α * β)))
    (r_α r_β : ℕ)
    {ι : Type*} {l : Filter ι} {x y : ι → ℂ}
    (hx_top : Tendsto (fun t ↦ ‖x t‖) l atTop)
    (hy_top : Tendsto (fun t ↦ ‖y t‖) l atTop)
    (hx_arg : ∀ᶠ t in l, τ / β ≤ |(x t).arg|)
    (hy_arg : ∀ᶠ t in l, τ / α ≤ |(y t).arg|) :
    (fun t ↦ twoVarMittagLeffler (α : ℂ) (β : ℂ) (x t) (y t) μ -
      asymptoticPrincipalSum ![α, β] μ ![r_α, r_β] ![x t, y t]) =O[l]
      (fun t ↦ asymptoticRemainderGauge ![r_α, r_β] ![x t, y t]) := by
  have hvec_pos : ∀ j : Fin 2, 0 < ![α, β] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 2, ![α, β] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 2, ![α, β] j) < 2 := by simpa [Fin.prod_univ_two] using hαβ
  have hβ0 : betaScale ![α, β] 0 = β := by
    rw [betaScale_def, Fin.prod_univ_two]; simp [mul_div_cancel_left₀ _ hα₀.ne']
  have hβ1 : betaScale ![α, β] 1 = α := by
    rw [betaScale_def, Fin.prod_univ_two]; simp [mul_div_cancel_right₀ _ hβ₀.ne']
  have hmain := multivariateMittagLeffler_asymptotic_outer (z := fun t ↦ ![x t, y t])
    hvec_pos hvec_lt hprod_lt μ
    (by simpa [Fin.prod_univ_two] using hτ₁) (by simpa [Fin.prod_univ_two] using hτ₂)
    ![r_α, r_β] (fun j ↦ by fin_cases j <;> assumption)
    (by
      filter_upwards [hx_arg, hy_arg] with t hxa hya j
      fin_cases j
      · simpa [hβ0] using hxa
      · simpa [hβ1] using hya)
  refine hmain.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [twoVarMittagLeffler_eq_multivariateMittagLeffler]
  congr 2; ext j; fin_cases j <;> rfl

/-- **Lemma 2.3(i) (`\label{l2.3}`, inner sector)**:
Two-variable specialization of Theorem 5.3(ii) for
$|\arg x| \le \tau / \beta$, $|\arg y| \le \tau / \alpha$ with $\tau < \pi \min(\alpha, \beta)$
and pairwise distinct transformed poles. -/
theorem twoVarMittagLeffler_asymptotic_inner {α β : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαβ : α * β < 2)
    (μ : ℂ) {τ : ℝ} (hτ₁ : π * (α * β) / 2 < τ) (hτ₂ : τ < min π (π * (α * β)))
    (hτ_α : τ < π * α) (hτ_β : τ < π * β)
    (r_α r_β : ℕ)
    {ι : Type*} {l : Filter ι} {x y : ι → ℂ}
    (hx_top : Tendsto (fun t ↦ ‖x t‖) l atTop)
    (hy_top : Tendsto (fun t ↦ ‖y t‖) l atTop)
    (hx_arg : ∀ᶠ t in l, |(x t).arg| ≤ τ / β)
    (hy_arg : ∀ᶠ t in l, |(y t).arg| ≤ τ / α)
    (hpoles : ∀ᶠ t in l, ∀ m i : Fin 2, i ≠ m →
      (![x t, y t] m) ^ ((![α, β] i : ℂ) / (![α, β] m : ℂ)) ≠ ![x t, y t] i) :
    (fun t ↦ twoVarMittagLeffler (α : ℂ) (β : ℂ) (x t) (y t) μ -
      (∑ m : Fin 2, multivariateResidueTerm ![α, β] μ ![x t, y t] m) -
      asymptoticPrincipalSum ![α, β] μ ![r_α, r_β] ![x t, y t]) =O[l]
      (fun t ↦ asymptoticRemainderGauge ![r_α, r_β] ![x t, y t]) := by
  have hvec_pos : ∀ j : Fin 2, 0 < ![α, β] j := fun j ↦ by fin_cases j <;> assumption
  have hvec_lt : ∀ j : Fin 2, ![α, β] j < 2 := fun j ↦ by fin_cases j <;> assumption
  have hprod_lt : (∏ j : Fin 2, ![α, β] j) < 2 := by simpa [Fin.prod_univ_two] using hαβ
  have hβ0 : betaScale ![α, β] 0 = β := by
    rw [betaScale_def, Fin.prod_univ_two]; simp [mul_div_cancel_left₀ _ hα₀.ne']
  have hβ1 : betaScale ![α, β] 1 = α := by
    rw [betaScale_def, Fin.prod_univ_two]; simp [mul_div_cancel_right₀ _ hβ₀.ne']
  have hmain := multivariateMittagLeffler_asymptotic_inner (z := fun t ↦ ![x t, y t])
    hvec_pos hvec_lt hprod_lt μ
    (by simpa [Fin.prod_univ_two] using hτ₁) (by simpa [Fin.prod_univ_two] using hτ₂)
    (fun j ↦ by fin_cases j <;> simp [hβ0, hβ1, hτ_α, hτ_β])
    ![r_α, r_β] (fun j ↦ by fin_cases j <;> assumption)
    (by
      filter_upwards [hx_arg, hy_arg] with t hxa hya j
      fin_cases j
      · simpa [hβ0] using hxa
      · simpa [hβ1] using hya)
    hpoles
  refine hmain.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [twoVarMittagLeffler_eq_multivariateMittagLeffler]
  congr 3; ext j; fin_cases j <;> rfl

/-! ### Concrete Non-Vacuity Witnesses on Non-Degenerate Parameters -/

/-- Non-vacuity witness for **Lemma 3.1** and **Lemma 5.1**: the non-degenerate parameter tuple
$(\alpha, \beta, \gamma) = (1/2, 2/3, 3/4)$ ($\alpha\beta\gamma = 1/4$), $\varepsilon = 1/2$,
$\eta = \pi / 5$, and $(x, y, z) = (-4, -4, -4)$ simultaneously satisfies every hypothesis of
`threeVarMittagLeffler_eq_hankelLogPolarIntegral` and
`multivariateMittagLeffler_eq_hankelLogPolarIntegral`. -/
theorem nonvacuity_lemma3_1_and_lemma5_1 :
    let α : ℝ := 1 / 2
    let β : ℝ := 2 / 3
    let γ : ℝ := 3 / 4
    let ε : ℝ := 1 / 2
    let η : ℝ := π / 5
    let x : ℂ := (-4 : ℝ)
    let y : ℂ := (-4 : ℝ)
    let z : ℂ := (-4 : ℝ)
    0 < α ∧ α < 2 ∧ 0 < β ∧ β < 2 ∧ 0 < γ ∧ γ < 2 ∧ α * β * γ < 2 ∧
      0 < ε ∧ π * (α * β * γ) / 2 < η ∧ η ≤ min π (π * (α * β * γ)) ∧
      x ∈ hankelLeftRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)) ∧
      y ∈ hankelLeftRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)) ∧
      z ∈ hankelLeftRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [Real.pi_pos]
  · refine le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · apply mem_hankelLeftRegion_iff.mpr; right
    rw [Complex.arg_ofReal_of_neg (by norm_num), abs_of_pos Real.pi_pos, rescaledAngle_def]
    have h1 : π / 5 / (2 / 3 * (3 / 4)) = 2 / 5 * π := by ring
    linarith [Real.pi_pos]
  · apply mem_hankelLeftRegion_iff.mpr; right
    rw [Complex.arg_ofReal_of_neg (by norm_num), abs_of_pos Real.pi_pos, rescaledAngle_def]
    have h1 : π / 5 / (1 / 2 * (3 / 4)) = 8 / 15 * π := by ring
    linarith [Real.pi_pos]
  · apply mem_hankelLeftRegion_iff.mpr; right
    rw [Complex.arg_ofReal_of_neg (by norm_num), abs_of_pos Real.pi_pos, rescaledAngle_def]
    have h1 : π / 5 / (1 / 2 * (2 / 3)) = 3 / 5 * π := by ring
    linarith [Real.pi_pos]

/-- Non-vacuity witness for **Lemma 3.2** and **Lemma 5.2**: the non-degenerate parameter tuple
$(\alpha, \beta, \gamma) = (1/2, 2/3, 3/4)$, $\varepsilon = 1/2$, $\eta = \pi / 5$, and
$(x, y, z) = (4, 8, 16)$ simultaneously satisfies every hypothesis of
`threeVarMittagLeffler_eq_three_residues_add_hankelLogPolarIntegral` (including all $\eta$-bounds
and all six distinct-pole conditions $z_l^{\alpha_i / \alpha_l} \ne z_i$). -/
theorem nonvacuity_lemma3_2_and_lemma5_2 :
    let α : ℝ := 1 / 2
    let β : ℝ := 2 / 3
    let γ : ℝ := 3 / 4
    let ε : ℝ := 1 / 2
    let η : ℝ := π / 5
    let x : ℂ := (4 : ℝ)
    let y : ℂ := (8 : ℝ)
    let z : ℂ := (16 : ℝ)
    0 < α ∧ α < 2 ∧ 0 < β ∧ β < 2 ∧ 0 < γ ∧ γ < 2 ∧ α * β * γ < 2 ∧
      0 < ε ∧ π * (α * β * γ) / 2 < η ∧ η ≤ min π (π * (α * β * γ)) ∧
      η ≤ π * (β * γ) ∧ η ≤ π * (α * γ) ∧ η ≤ π * (α * β) ∧
      x ∈ hankelRightRegion (rescaledRadius ε (β * γ)) (rescaledAngle η (β * γ)) ∧
      y ∈ hankelRightRegion (rescaledRadius ε (α * γ)) (rescaledAngle η (α * γ)) ∧
      z ∈ hankelRightRegion (rescaledRadius ε (α * β)) (rescaledAngle η (α * β)) ∧
      x ^ ((β : ℂ) / (α : ℂ)) ≠ y ∧ x ^ ((γ : ℂ) / (α : ℂ)) ≠ z ∧
      y ^ ((α : ℂ) / (β : ℂ)) ≠ x ∧ y ^ ((γ : ℂ) / (β : ℂ)) ≠ z ∧
      z ^ ((α : ℂ) / (γ : ℂ)) ≠ x ∧ z ^ ((β : ℂ) / (γ : ℂ)) ≠ y := by
  dsimp only
  have hrad_le1 : ∀ b : ℝ, 0 < b → rescaledRadius (1 / 2 : ℝ) b ≤ 1 := fun b hb ↦ by
    rw [rescaledRadius_def]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (one_div_nonneg.mpr hb.le)
  have hreal_cpow_ne : ∀ (a b p q : ℝ), 0 < a → 0 < b →
      ((a : ℂ) ^ ((p : ℂ) / (q : ℂ)) = (b : ℂ)) → a ^ (p / q) = b := by
    intro a b p q ha hb heq
    have h1 : ((a : ℂ) ^ ((p : ℂ) / (q : ℂ))) = (((a ^ (p / q) : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_cpow ha.le]
    rw [h1] at heq
    exact Complex.ofReal_injective heq
  have hpow2 : ∀ (k : ℕ) (r : ℝ) (m : ℕ), (k : ℝ) * r = (m : ℝ) →
      ((2 : ℝ) ^ k) ^ r = (2 : ℝ) ^ m := by
    intro k r m hkr
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hkr, Real.rpow_natCast]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [Real.pi_pos]
  · refine le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · apply mem_hankelRightRegion_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [hrad_le1 (2 / 3 * (3 / 4)) (by norm_num)]
    · rw [Complex.arg_ofReal_of_nonneg (by norm_num), abs_zero, rescaledAngle_def]
      exact div_pos (by linarith [Real.pi_pos]) (by norm_num)
  · apply mem_hankelRightRegion_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [hrad_le1 (1 / 2 * (3 / 4)) (by norm_num)]
    · rw [Complex.arg_ofReal_of_nonneg (by norm_num), abs_zero, rescaledAngle_def]
      exact div_pos (by linarith [Real.pi_pos]) (by norm_num)
  · apply mem_hankelRightRegion_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [hrad_le1 (1 / 2 * (2 / 3)) (by norm_num)]
    · rw [Complex.arg_ofReal_of_nonneg (by norm_num), abs_zero, rescaledAngle_def]
      exact div_pos (by linarith [Real.pi_pos]) (by norm_num)
  · intro heq
    have h := hreal_cpow_ne 4 8 (2 / 3) (1 / 2) (by norm_num) (by norm_num) heq
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlt : (4 : ℝ) ^ ((2 / 3 : ℝ) / (1 / 2 : ℝ)) < 8 := by
      calc (4 : ℝ) ^ ((2 / 3 : ℝ) / (1 / 2 : ℝ)) < (4 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 8 := by rw [h4, hpow2 2 (3 / 2) 3 (by norm_num)]; norm_num
    linarith
  · intro heq
    have h := hreal_cpow_ne 4 16 (3 / 4) (1 / 2) (by norm_num) (by norm_num) heq
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlt : (4 : ℝ) ^ ((3 / 4 : ℝ) / (1 / 2 : ℝ)) < 16 := by
      calc (4 : ℝ) ^ ((3 / 4 : ℝ) / (1 / 2 : ℝ)) < (4 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 16 := by rw [h4, hpow2 2 2 4 (by norm_num)]; norm_num
    linarith
  · intro heq
    have h := hreal_cpow_ne 8 4 (1 / 2) (2 / 3) (by norm_num) (by norm_num) heq
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hgt : 4 < (8 : ℝ) ^ ((1 / 2 : ℝ) / (2 / 3 : ℝ)) := by
      calc (4 : ℝ) = (8 : ℝ) ^ (2 / 3 : ℝ) := by
            rw [h8, hpow2 3 (2 / 3) 2 (by norm_num)]; norm_num
        _ < (8 : ℝ) ^ ((1 / 2 : ℝ) / (2 / 3 : ℝ)) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    linarith
  · intro heq
    have h := hreal_cpow_ne 8 16 (3 / 4) (2 / 3) (by norm_num) (by norm_num) heq
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have hlt : (8 : ℝ) ^ ((3 / 4 : ℝ) / (2 / 3 : ℝ)) < 16 := by
      calc (8 : ℝ) ^ ((3 / 4 : ℝ) / (2 / 3 : ℝ)) < (8 : ℝ) ^ (4 / 3 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 16 := by rw [h8, hpow2 3 (4 / 3) 4 (by norm_num)]; norm_num
    linarith
  · intro heq
    have h := hreal_cpow_ne 16 4 (1 / 2) (3 / 4) (by norm_num) (by norm_num) heq
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hgt : 4 < (16 : ℝ) ^ ((1 / 2 : ℝ) / (3 / 4 : ℝ)) := by
      calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [h16, hpow2 4 (1 / 2) 2 (by norm_num)]; norm_num
        _ < (16 : ℝ) ^ ((1 / 2 : ℝ) / (3 / 4 : ℝ)) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    linarith
  · intro heq
    have h := hreal_cpow_ne 16 8 (2 / 3) (3 / 4) (by norm_num) (by norm_num) heq
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hgt : 8 < (16 : ℝ) ^ ((2 / 3 : ℝ) / (3 / 4 : ℝ)) := by
      calc (8 : ℝ) = (16 : ℝ) ^ (3 / 4 : ℝ) := by
            rw [h16, hpow2 4 (3 / 4) 3 (by norm_num)]; norm_num
        _ < (16 : ℝ) ^ ((2 / 3 : ℝ) / (3 / 4 : ℝ)) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    linarith

end Papers.arxiv_2607_19103
