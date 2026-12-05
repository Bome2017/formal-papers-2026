module

public import Papers.arxiv_2609_23923.Bathtub
public import Papers.arxiv_2609_23923.Constants

/-!
# Variational Moment Closure for Improved Individual Berezin–Li–Yau Bounds

This module establishes the variational moment-closure engine combining the radial-envelope bathtub
principle and polar moment formulas from `Papers.arxiv_2609_23923.Bathtub` with the dimension-
dependent root characterizations and capacity constants from `Papers.arxiv_2609_23923.Constants`
for Yifan Wang and Hehu Xie, *"Improved leading coefficient in the individual Berezin–Li–Yau bound
via energy orthogonality"* (`arXiv:2609.23923`).

Given an integrable density $f : \mathbb{R}^n \to \mathbb{R}$ of prescribed total mass
$\int_{\mathbb{R}^n} f(\xi)\,d\xi = M$ whose second moment satisfies the spectral upper bound
$\int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi \le M L$, the constant $L^2$ Bessel cap
$0 \le f(\xi) \le V / (2\pi)^n$ yields the classical Berezin–Li–Yau moment inequality with leading
coefficient $n / (n + 2)$, whereas imposing the combined energy-orthogonality radial cap
$0 \le f(\xi) \le h_L(\|\xi\|)$ reduces the extremal problem to the critical scalar equations in
dimensions $n \ge 3$ and $n = 2$ and strictly improves the universal leading coefficient to
$c_n \in (n / (n + 2), 1)$.

## Main declarations

* **Classical constant-envelope Berezin–Li–Yau closure ($n \ge 1$)**:
  * `Papers.arxiv_2609_23923.berezin_li_yau_second_moment_bound`,
    `Papers.arxiv_2609_23923.berezin_li_yau_second_moment_eq_iff`,
    `berezin_li_yau_variational_closure`: classical second-moment lower bound
    $\frac{n}{n+2} C_n V^{-2/n} M^{1+2/n} \le \int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi$,
    its ball-indicator equality characterization, and its individual closure under upper moment
    control.
* **Pólya sub-threshold regime and super-threshold envelope moment bounds**:
  * `Papers.arxiv_2609_23923.polya_bound_of_mass_le_volumeScaleFactor`: Pólya lower bound
    $C_n V^{-2/n} M^{2/n} \le L$ whenever $M \le \alpha_n(V) L^{n/2}$.
  * `Papers.arxiv_2609_23923.highDim_envelope_second_moment_bound`,
    `Papers.arxiv_2609_23923.twoDim_envelope_second_moment_bound`: super-threshold filling-radius
    existence and second-moment lower bounds in dimensions $n \ge 3$ and $n = 2$.
* **Improved individual Berezin–Li–Yau variational closure ($n \ge 3$, $n = 2$, and unified
  $n \ge 2$)**:
  * `Papers.arxiv_2609_23923.highDim_variational_closure`: improved lower bound
    $c_n C_n V^{-2/n} M^{2/n} \le L$ in dimensions $n \ge 3$.
  * `Papers.arxiv_2609_23923.twoDim_variational_closure`: improved two-dimensional lower bound
    $c_2 (4\pi M / V) \le L$.
  * `Papers.arxiv_2609_23923.improved_li_yau_variational_closure`: unified improved bound across all
    dimensions $n \ge 2$.
  * `Papers.arxiv_2609_23923.strict_moment_gap_at_liYau_bound`: strict second-moment gap
    $M L_{\mathrm{LY}} < \int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi$ at the classical individual
    Li–Yau level $L_{\mathrm{LY}} = \frac{n}{n+2} C_n V^{-2/n} M^{2/n}$.
  * `Papers.arxiv_2609_23923.improved_li_yau_variational_closure_sharp`: attainment of equality in
    the radial envelope variational problem by the critical ball-indicator density, witnessing joint
    inhabitation and optimality of $c_n$.

## Source correspondence

Corresponds to `arXiv:2609.23923v1`:
* Eq. (1.3), Eq. (1.4), Remark 2.3, and Remark 3.2:
  `Papers.arxiv_2609_23923.berezin_li_yau_second_moment_bound`,
  `Papers.arxiv_2609_23923.berezin_li_yau_second_moment_eq_iff`, and
  `Papers.arxiv_2609_23923.berezin_li_yau_variational_closure`.
* Eq. (1.2) and Eq. (4.6):
  `Papers.arxiv_2609_23923.polya_bound_of_mass_le_volumeScaleFactor`.
* Eqs. (4.7)–(4.10), and Theorem 4.1 (Eq. (4.4)):
  `Papers.arxiv_2609_23923.highDim_envelope_second_moment_bound` and
  `Papers.arxiv_2609_23923.highDim_variational_closure`.
* Eqs. (4.14)–(4.15), and Theorem 4.2 (Eq. (4.13)):
  `Papers.arxiv_2609_23923.twoDim_envelope_second_moment_bound` and
  `Papers.arxiv_2609_23923.twoDim_variational_closure`.
* Eq. (1.5), Theorem 4.1, and Theorem 4.2:
  `Papers.arxiv_2609_23923.improved_li_yau_variational_closure`,
  `Papers.arxiv_2609_23923.strict_moment_gap_at_liYau_bound`, and
  `Papers.arxiv_2609_23923.improved_li_yau_variational_closure_sharp`.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace Papers.arxiv_2609_23923

/-! ### Classical Constant-Envelope Berezin–Li–Yau Moment Closure -/

section ClassicalBerezinLiYau

/-- Exact ball mass and second moment of the constant Bessel cap $V / (2\pi)^n$ at the classical
filling radius $R = (M / \alpha_n(V))^{1/n}$. -/
private lemma const_ball_classicalRadius_mass_and_moment {n : ℕ} (hn : 1 ≤ n) {V M : ℝ}
    (hV : 0 < V) (hM : 0 ≤ M) :
    let R : ℝ := (M / volumeScaleFactor n V) ^ (1 / (n : ℝ))
    0 ≤ R ∧
      (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, (V / (2 * Real.pi) ^ n)) = M ∧
      (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
          ‖ξ‖ ^ 2 * (V / (2 * Real.pi) ^ n)) =
        ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
          M ^ (1 + (2 : ℝ) / (n : ℝ)) := by
  intro R
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hα : 0 < volumeScaleFactor n V := volumeScaleFactor_pos hn hV
  have hq : 0 ≤ M / volumeScaleFactor n V := div_nonneg hM hα.le
  have hR_nn : 0 ≤ R := Real.rpow_nonneg hq _
  have hRn : R ^ n = M / volumeScaleFactor n V := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq, one_div_mul_cancel hn_ne, Real.rpow_one]
  refine ⟨hR_nn, ?_, ?_⟩
  · rw [setIntegral_const_ball_mass hn hR_nn, hRn, mul_div_cancel₀ _ hα.ne']
  · rw [setIntegral_norm_sq_const_ball hn hR_nn]
    have hRn2 : R ^ (n + 2) = (M / volumeScaleFactor n V) ^ (1 + (2 : ℝ) / (n : ℝ)) := by
      dsimp [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
      congr 1
      push_cast
      field_simp
    have hα_cancel : volumeScaleFactor n V / (volumeScaleFactor n V) ^ (1 + (2 : ℝ) / (n : ℝ)) =
        weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) := by
      calc
        volumeScaleFactor n V / (volumeScaleFactor n V) ^ (1 + (2 : ℝ) / (n : ℝ))
          = (volumeScaleFactor n V) ^ (1 : ℝ) *
              (volumeScaleFactor n V) ^ (-(1 + (2 : ℝ) / (n : ℝ))) := by
            rw [Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hα.le]
        _ = (volumeScaleFactor n V) ^ (-(2 : ℝ) / (n : ℝ)) := by
            rw [← Real.rpow_add hα]
            congr 1
            ring
        _ = weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) :=
            volumeScaleFactor_rpow_neg_two_div hn hV
    rw [hRn2, Real.div_rpow hM hα.le]
    calc
      volumeScaleFactor n V * ((n : ℝ) / ((n : ℝ) + 2)) *
          (M ^ (1 + (2 : ℝ) / (n : ℝ)) / (volumeScaleFactor n V) ^ (1 + (2 : ℝ) / (n : ℝ)))
        = ((n : ℝ) / ((n : ℝ) + 2)) *
            (volumeScaleFactor n V / (volumeScaleFactor n V) ^ (1 + (2 : ℝ) / (n : ℝ))) *
            M ^ (1 + (2 : ℝ) / (n : ℝ)) := by ring
      _ = ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
            M ^ (1 + (2 : ℝ) / (n : ℝ)) := by
          rw [hα_cancel]
          ring

/-- Strict capacity dominance $\int_{\mathbb{R}^n} \frac{V}{(2\pi)^n}\,d\xi > M$ for any finite
$M \ge 0$ in dimension $n \ge 1$ when $V > 0$. -/
private lemma ofReal_lt_lintegral_const_cap {n : ℕ} (hn : 1 ≤ n) {V M : ℝ}
    (hV : 0 < V) (hM : 0 ≤ M) :
    ENNReal.ofReal M <
      ∫⁻ _ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (V / (2 * Real.pi) ^ n) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hM1 : 0 ≤ M + 1 := by linarith
  obtain ⟨_, hR1_mass, _⟩ := const_ball_classicalRadius_mass_and_moment hn hV hM1
  let R1 : ℝ := ((M + 1) / volumeScaleFactor n V) ^ (1 / (n : ℝ))
  have hint : IntegrableOn (fun _ : E ↦ V / (2 * Real.pi) ^ n) (Metric.ball 0 R1) volume :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 R1)).mono_set
      ball_subset_closedBall
  have hlt : ENNReal.ofReal M < ENNReal.ofReal (M + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM).mpr (by linarith)
  refine hlt.trans_le ?_
  rw [← hR1_mass, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  exact setLIntegral_le_lintegral _ _

/-- **Classical Berezin–Li–Yau second-moment inequality**: for $n \ge 1$, $V > 0$, $M \ge 0$, and
any integrable density $f : \mathbb{R}^n \to \mathbb{R}$ with integrable second moment satisfying
$0 \le f(\xi) \le V / (2\pi)^n$ almost everywhere and $\int_{\mathbb{R}^n} f(\xi)\,d\xi = M$,
$$\frac{n}{n + 2} C_n V^{-2/n} M^{1 + 2/n} \le \int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi.$$ -/
theorem berezin_li_yau_second_moment_bound {n : ℕ} (hn : 1 ≤ n) {V M : ℝ}
    (hV : 0 < V) (hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ V / (2 * Real.pi) ^ n)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
        M ^ (1 + (2 : ℝ) / (n : ℝ)) ≤
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ := by
  obtain ⟨R', hR'_nn, hR'_mass, hR'_mom⟩ :=
    bathtub_radial_envelope_finite_radius_of_antitoneOn hn
      (h := fun _ ↦ V / (2 * Real.pi) ^ n) (fun _ _ ↦ by positivity) antitoneOn_const
      hM (ofReal_lt_lintegral_const_cap hn hV hM) hf_int hf_mom hf_bounds hf_mass
  obtain ⟨hR_nn, hR_mass, hR_mom⟩ := const_ball_classicalRadius_mass_and_moment hn hV hM
  let R : ℝ := (M / volumeScaleFactor n V) ^ (1 / (n : ℝ))
  have hα : 0 < volumeScaleFactor n V := volumeScaleFactor_pos hn hV
  have hpow_eq : R' ^ n = R ^ n := by
    have h1 := setIntegral_const_ball_mass hn (V := V) hR'_nn
    have h2 := setIntegral_const_ball_mass hn (V := V) hR_nn
    have hm : volumeScaleFactor n V * R' ^ n = volumeScaleFactor n V * R ^ n := by
      linarith [hR'_mass, hR_mass]
    exact mul_left_cancel₀ hα.ne' hm
  have hR_eq : R' = R := (pow_left_inj₀ hR'_nn hR_nn (by omega : n ≠ 0)).mp hpow_eq
  rw [hR_eq, hR_mom] at hR'_mom
  exact hR'_mom

/-- **Equality characterization for the classical Berezin–Li–Yau moment bound**: equality holds in
`Papers.arxiv_2609_23923.berezin_li_yau_second_moment_bound` if and only if $f$ agrees almost
everywhere with
the ball-indicator density $(V / (2\pi)^n) \mathbf{1}_{B_R(0)}$ of radius
$R = (M / \alpha_n(V))^{1/n}$. -/
theorem berezin_li_yau_second_moment_eq_iff {n : ℕ} (hn : 1 ≤ n) {V M : ℝ}
    (hV : 0 < V) (hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ V / (2 * Real.pi) ^ n)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) =
        ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
          M ^ (1 + (2 : ℝ) / (n : ℝ)) ↔
      f =ᵐ[volume]
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n))
          ((M / volumeScaleFactor n V) ^ (1 / (n : ℝ)))).indicator
          (fun _ ↦ V / (2 * Real.pi) ^ n) := by
  obtain ⟨hR_nn, hR_mass, hR_mom⟩ := const_ball_classicalRadius_mass_and_moment hn hV hM
  rw [← hR_mom]
  exact bathtub_radial_envelope_eq_iff hn (h := fun _ ↦ V / (2 * Real.pi) ^ n)
    (fun _ _ ↦ by positivity) (locallyIntegrable_const _) hR_nn hf_int hf_bounds hf_mom
    (hR_mass.trans hf_mass.symm)

/-- **Classical individual Berezin–Li–Yau variational closure**: if an integrable density $f$ on
$\mathbb{R}^n$ ($n \ge 1$) of mass $M > 0$ satisfies $0 \le f(\xi) \le V / (2\pi)^n$ almost
everywhere and $\int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi \le M L$, then
$$\frac{n}{n + 2} C_n V^{-2/n} M^{2/n} \le L.$$ -/
theorem berezin_li_yau_variational_closure {n : ℕ} (hn : 1 ≤ n) {V L M : ℝ}
    (hV : 0 < V) (hM : 0 < M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ V / (2 * Real.pi) ^ n)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M)
    (hupper : (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) ≤ M * L) :
    ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
        M ^ ((2 : ℝ) / (n : ℝ)) ≤ L := by
  have hmom := berezin_li_yau_second_moment_bound hn hV hM.le hf_int hf_mom hf_bounds hf_mass
  have hcomb := hmom.trans hupper
  have hM_rpow : M ^ (1 + (2 : ℝ) / (n : ℝ)) = M * M ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_one_add' hM.le (by positivity)
  rw [hM_rpow] at hcomb
  have hrew : ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
      (M * M ^ ((2 : ℝ) / (n : ℝ))) =
      M * (((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
        M ^ ((2 : ℝ) / (n : ℝ))) := by ring
  rw [hrew] at hcomb
  exact le_of_mul_le_mul_left hcomb hM

end ClassicalBerezinLiYau

/-! ### Sub-Threshold Pólya Regime and Super-Threshold Envelope Moment Bounds -/

section EnvelopeMomentBounds

/-- Algebraic rearrangement from a dimensionless capacity bound
$M \le \alpha_n(V) L^{n/2} K$ ($K > 0$) to the Weyl-scale lower bound
$K^{-2/n} C_n V^{-2/n} M^{2/n} \le L$. -/
private lemma le_of_mass_le_volumeScaleFactor_mul {n : ℕ} (hn : 1 ≤ n) {V L M K : ℝ}
    (hV : 0 < V) (hL : 0 < L) (hM : 0 < M) (hK : 0 < K)
    (hMK : M ≤ volumeScaleFactor n V * L ^ ((n : ℝ) / 2) * K) :
    K ^ (-(2 : ℝ) / (n : ℝ)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
        M ^ ((2 : ℝ) / (n : ℝ)) ≤ L := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hα : 0 < volumeScaleFactor n V := volumeScaleFactor_pos hn hV
  have hαK : 0 < volumeScaleFactor n V * K := mul_pos hα hK
  have hdiv : M / (volumeScaleFactor n V * K) ≤ L ^ ((n : ℝ) / 2) := by
    rw [div_le_iff₀ hαK]
    linarith
  have hexp_nn : (0 : ℝ) ≤ (2 : ℝ) / (n : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (div_pos hM hαK).le hdiv hexp_nn
  have hrhs : (L ^ ((n : ℝ) / 2)) ^ ((2 : ℝ) / (n : ℝ)) = L := by
    rw [← Real.rpow_mul hL.le]
    have hmul : ((n : ℝ) / 2) * ((2 : ℝ) / (n : ℝ)) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hlhs : (M / (volumeScaleFactor n V * K)) ^ ((2 : ℝ) / (n : ℝ)) =
      K ^ (-(2 : ℝ) / (n : ℝ)) * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
        M ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [Real.div_rpow hM.le hαK.le, div_eq_mul_inv, ← Real.rpow_neg hαK.le, ← neg_div,
      Real.mul_rpow hα.le hK.le, volumeScaleFactor_rpow_neg_two_div hn hV]
    ring
  rwa [hlhs, hrhs] at hrpow

/-- **Sub-threshold Pólya bound**: for $n \ge 1$, $V > 0$, $L > 0$, and $M > 0$, if the
dimensionless filling parameter $\rho = M / (\alpha_n(V) L^{n/2})$ satisfies $\rho \le 1$, then the
Pólya lower bound $C_n V^{-2/n} M^{2/n} \le L$ holds. -/
theorem polya_bound_of_mass_le_volumeScaleFactor {n : ℕ} (hn : 1 ≤ n) {V L M : ℝ}
    (hV : 0 < V) (hL : 0 < L) (hM : 0 < M)
    (hsub : M ≤ volumeScaleFactor n V * L ^ ((n : ℝ) / 2)) :
    weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ)) ≤ L := by
  have h1 := le_of_mass_le_volumeScaleFactor_mul hn hV hL hM zero_lt_one (by simpa using hsub)
  simpa using h1

/-- When the prescribed mass $M$ exceeds the sub-threshold ball capacity
$\alpha_n(V) L^{n/2}$, any finite filling radius $R \ge 0$ of `radialFrequencyEnvelope n V L`
strictly exceeds $\sqrt{L}$. -/
private lemma sqrt_lt_of_setIntegral_radialFrequencyEnvelope_gt {n : ℕ} (hn : 1 ≤ n)
    {V L M R : ℝ} (hV : 0 < V) (hL : 0 < L) (hR : 0 ≤ R)
    (hR_mass : (∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
        radialFrequencyEnvelope n V L ‖ξ‖) = M)
    (hM_gt : volumeScaleFactor n V * L ^ ((n : ℝ) / 2) < M) :
    Real.sqrt L < R := by
  let E := EuclideanSpace ℝ (Fin n)
  by_contra! hR_le
  have hcap_le : ∀ ξ : E, radialFrequencyEnvelope n V L ‖ξ‖ ≤ V / (2 * Real.pi) ^ n := fun ξ ↦ by
    have h0 := antitoneOn_radialFrequencyEnvelope hV.le hL.le (n := n)
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (norm_nonneg ξ) (norm_nonneg ξ)
    rwa [radialFrequencyEnvelope_zero] at h0
  have hint_env : IntegrableOn (fun ξ : E ↦ radialFrequencyEnvelope n V L ‖ξ‖)
      (Metric.ball 0 R) volume :=
    (((continuous_radialFrequencyEnvelope hL).comp continuous_norm).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hint_const : IntegrableOn (fun _ : E ↦ V / (2 * Real.pi) ^ n) (Metric.ball 0 R) volume :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hM_le_const : M ≤ ∫ _ in Metric.ball (0 : E) R, (V / (2 * Real.pi) ^ n) := by
    rw [← hR_mass]
    exact setIntegral_mono_on hint_env hint_const measurableSet_ball fun ξ _ ↦ hcap_le ξ
  rw [setIntegral_const_ball_mass hn hR] at hM_le_const
  have hpow_le : R ^ n ≤ L ^ ((n : ℝ) / 2) := by
    calc
      R ^ n ≤ Real.sqrt L ^ n := pow_le_pow_left₀ hR hR_le n
      _ = L ^ ((n : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
          ring_nf
  have hα_nn : 0 ≤ volumeScaleFactor n V := (volumeScaleFactor_pos hn hV).le
  have hM_le : M ≤ volumeScaleFactor n V * L ^ ((n : ℝ) / 2) :=
    hM_le_const.trans (mul_le_mul_of_nonneg_left hpow_le hα_nn)
  linarith

/-- **Higher-dimensional super-threshold envelope moment bound** ($n \ge 3$): if
$\alpha_n(V) L^{n/2} < M$ and $f$ is an integrable density of mass $M$ with integrable second
moment satisfying $0 \le f(\xi) \le h_L(\|\xi\|)$ almost everywhere, there exists a normalized
filling ratio $x > 1$ such that
$$M = \alpha_n(V) L^{n/2} \frac{n x^{n-2} - 2}{n - 2}
\quad\text{and}\quad
\alpha_n(V) L^{1 + n/2} \Bigl(x^n - \frac{2}{n + 2}\Bigr)
  \le \int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi.$$ -/
theorem highDim_envelope_second_moment_bound {n : ℕ} (hn : 3 ≤ n) {V L M : ℝ}
    (hV : 0 < V) (hL : 0 < L) (hM_gt : volumeScaleFactor n V * L ^ ((n : ℝ) / 2) < M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ f ξ ∧ f ξ ≤ radialFrequencyEnvelope n V L ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    ∃ x : ℝ, 1 < x ∧
      M = volumeScaleFactor n V * L ^ ((n : ℝ) / 2) *
          (((n : ℝ) * x ^ (n - 2) - 2) / ((n : ℝ) - 2)) ∧
      volumeScaleFactor n V * L ^ (1 + (n : ℝ) / 2) * (x ^ n - 2 / ((n : ℝ) + 2)) ≤
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ := by
  have hn1 : 1 ≤ n := by omega
  have hα : 0 < volumeScaleFactor n V := volumeScaleFactor_pos hn1 hV
  have hLn2 : 0 < L ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hL _
  have hM_pos : 0 < M := lt_trans (mul_pos hα hLn2) hM_gt
  have hcap : ENNReal.ofReal M <
      ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (radialFrequencyEnvelope n V L ‖ξ‖) := by
    rw [lintegral_radialFrequencyEnvelope_eq_top (by omega : 2 ≤ n) hV hL]
    exact ENNReal.ofReal_lt_top
  obtain ⟨R, hR_nn, hR_mass, hR_mom⟩ :=
    bathtub_radial_envelope_finite_radius_of_antitoneOn hn1
      (fun r _ ↦ radialFrequencyEnvelope_nonneg hV.le hL.le r)
      (antitoneOn_radialFrequencyEnvelope hV.le hL.le)
      hM_pos.le hcap hf_int hf_mom hf_bounds hf_mass
  have hR_gt : Real.sqrt L < R :=
    sqrt_lt_of_setIntegral_radialFrequencyEnvelope_gt hn1 hV hL hR_nn hR_mass hM_gt
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  let x : ℝ := R / Real.sqrt L
  have hx_gt : 1 < x := (one_lt_div hsqrt_pos).mpr hR_gt
  have hR_eq : x * Real.sqrt L = R := div_mul_cancel₀ R hsqrt_pos.ne'
  rw [← hR_eq, setIntegral_radialFrequencyEnvelope_highDim hn hL hx_gt.le] at hR_mass
  rw [← hR_eq, setIntegral_norm_sq_radialFrequencyEnvelope_highDim hn hL hx_gt.le] at hR_mom
  exact ⟨x, hx_gt, hR_mass.symm, hR_mom⟩

/-- **Two-dimensional super-threshold envelope moment bound** ($n = 2$): if
$\alpha_2(V) L < M$ and $f$ is an integrable density on $\mathbb{R}^2$ of mass $M$ with integrable
second moment satisfying $0 \le f(\xi) \le h_L(\|\xi\|)$ almost everywhere, there exists a
squared-radius ratio $y > 1$ such that
$$M = \alpha_2(V) L (1 + \log y)
\quad\text{and}\quad
\alpha_2(V) L^2 \Bigl(y - \frac{1}{2}\Bigr)
  \le \int_{\mathbb{R}^2} \|\xi\|^2 f(\xi)\,d\xi.$$ -/
theorem twoDim_envelope_second_moment_bound {V L M : ℝ}
    (hV : 0 < V) (hL : 0 < L) (hM_gt : volumeScaleFactor 2 V * L < M)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2),
      0 ≤ f ξ ∧ f ξ ≤ radialFrequencyEnvelope 2 V L ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin 2), f ξ) = M) :
    ∃ y : ℝ, 1 < y ∧
      M = volumeScaleFactor 2 V * L * (1 + Real.log y) ∧
      volumeScaleFactor 2 V * L ^ 2 * (y - 1 / 2) ≤
        ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ 2 * f ξ := by
  have hα : 0 < volumeScaleFactor 2 V := volumeScaleFactor_pos (by omega) hV
  have hM_pos : 0 < M := lt_trans (mul_pos hα hL) hM_gt
  have hcap : ENNReal.ofReal M <
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (radialFrequencyEnvelope 2 V L ‖ξ‖) := by
    rw [lintegral_radialFrequencyEnvelope_eq_top le_rfl hV hL]
    exact ENNReal.ofReal_lt_top
  obtain ⟨R, hR_nn, hR_mass, hR_mom⟩ :=
    bathtub_radial_envelope_finite_radius_of_antitoneOn (by omega : 1 ≤ 2)
      (fun r _ ↦ radialFrequencyEnvelope_nonneg hV.le hL.le r)
      (antitoneOn_radialFrequencyEnvelope hV.le hL.le)
      hM_pos.le hcap hf_int hf_mom hf_bounds hf_mass
  have hM_gt_rpow : volumeScaleFactor 2 V * L ^ (((2 : ℕ) : ℝ) / 2) < M := by
    simpa [show ((2 : ℕ) : ℝ) / 2 = (1 : ℝ) by norm_num, Real.rpow_one] using hM_gt
  have hR_gt : Real.sqrt L < R :=
    sqrt_lt_of_setIntegral_radialFrequencyEnvelope_gt (by omega) hV hL hR_nn hR_mass hM_gt_rpow
  let y : ℝ := R ^ 2 / L
  have hy_gt : 1 < y := by
    dsimp [y]
    rw [one_lt_div hL, ← Real.sq_sqrt hL.le]
    exact sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hL]) hR_gt
  have hR_eq : Real.sqrt (y * L) = R := by
    dsimp [y]
    rw [div_mul_cancel₀ _ hL.ne', Real.sqrt_sq hR_nn]
  rw [← hR_eq, setIntegral_radialFrequencyEnvelope_twoDim hL hy_gt.le] at hR_mass
  rw [← hR_eq, setIntegral_norm_sq_radialFrequencyEnvelope_twoDim hL hy_gt.le] at hR_mom
  exact ⟨y, hy_gt, hR_mass.symm, hR_mom⟩

end EnvelopeMomentBounds

/-! ### Higher-Dimensional and Two-Dimensional Improved Variational Closure -/

section DimensionalClosure

/-- **Higher-dimensional improved Berezin–Li–Yau variational closure** ($n \ge 3$): for $V > 0$,
$L > 0$, $M > 0$, and any integrable density $f : \mathbb{R}^n \to \mathbb{R}$ with integrable
second moment satisfying $0 \le f(\xi) \le h_L(\|\xi\|)$ almost everywhere,
$\int_{\mathbb{R}^n} f(\xi)\,d\xi = M$, and $\int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi \le M L$,
$$c_n C_n V^{-2/n} M^{2/n} \le L.$$ -/
theorem highDim_variational_closure {n : ℕ} (hn : 3 ≤ n) {V L M : ℝ}
    (hV : 0 < V) (hL : 0 < L) (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ f ξ ∧ f ξ ≤ radialFrequencyEnvelope n V L ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M)
    (hupper : (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) ≤ M * L) :
    highDimCoeff n * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
        M ^ ((2 : ℝ) / (n : ℝ)) ≤ L := by
  have hn1 : 1 ≤ n := by omega
  by_cases hsub : M ≤ volumeScaleFactor n V * L ^ ((n : ℝ) / 2)
  · have hpolya := polya_bound_of_mass_le_volumeScaleFactor hn1 hV hL hM hsub
    have hc_lt : highDimCoeff n < 1 := (highDimCoeff_mem_Ioo hn).2
    have hW_nn : 0 ≤ weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ)) := by
      have hC : 0 < weylConstant n := weylConstant_pos hn1
      positivity
    calc
      highDimCoeff n * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))
        = highDimCoeff n *
            (weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))) := by ring
      _ ≤ 1 * (weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hc_lt.le hW_nn
      _ ≤ L := by simpa using hpolya
  · push Not at hsub
    obtain ⟨x, hx_gt, hM_eq, hmom_lo⟩ :=
      highDim_envelope_second_moment_bound hn hV hL hsub hf_int hf_mom hf_bounds hf_mass
    have hα : 0 < volumeScaleFactor n V := volumeScaleFactor_pos hn1 hV
    have hL_rpow : L ^ (1 + (n : ℝ) / 2) = L ^ ((n : ℝ) / 2) * L := by
      rw [add_comm, Real.rpow_add hL, Real.rpow_one]
    have hscale_pos : 0 < volumeScaleFactor n V * L ^ (1 + (n : ℝ) / 2) :=
      mul_pos hα (Real.rpow_pos_of_pos hL _)
    have hML_eq : M * L = volumeScaleFactor n V * L ^ (1 + (n : ℝ) / 2) *
        (((n : ℝ) * x ^ (n - 2) - 2) / ((n : ℝ) - 2)) := by
      rw [hM_eq, hL_rpow]
      ring
    have hineq : x ^ n - 2 / ((n : ℝ) + 2) ≤ ((n : ℝ) * x ^ (n - 2) - 2) / ((n : ℝ) - 2) :=
      le_of_mul_le_mul_left (hmom_lo.trans (hML_eq ▸ hupper)) hscale_pos
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have h3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hmul_le : (x ^ n - 2 / ((n : ℝ) + 2)) * ((n : ℝ) - 2) ≤
        (n : ℝ) * x ^ (n - 2) - 2 := (le_div_iff₀ hn2_pos).mp hineq
    have hpoly_le : highDimPoly n x ≤ 0 := by
      have hident : highDimPoly n x =
          (x ^ n - 2 / ((n : ℝ) + 2)) * ((n : ℝ) - 2) - ((n : ℝ) * x ^ (n - 2) - 2) := by
        rw [highDimPoly_def]
        have hn_add_ne : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    have hx_le : x ≤ highDimRoot n :=
      (highDimPoly_nonpos_iff_le_highDimRoot hn hx_gt.le).mp hpoly_le
    have hcap_le : ((n : ℝ) * x ^ (n - 2) - 2) / ((n : ℝ) - 2) ≤ highDimCapacityFactor n := by
      rw [highDimCapacityFactor_def]
      refine div_le_div_of_nonneg_right ?_ hn2_pos.le
      have hpow : x ^ (n - 2) ≤ (highDimRoot n) ^ (n - 2) :=
        pow_le_pow_left₀ (by linarith) hx_le (n - 2)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_le_K : M ≤ volumeScaleFactor n V * L ^ ((n : ℝ) / 2) * highDimCapacityFactor n := by
      rw [hM_eq]
      exact mul_le_mul_of_nonneg_left hcap_le
        (mul_nonneg hα.le (Real.rpow_pos_of_pos hL _).le)
    have hK_pos : 0 < highDimCapacityFactor n :=
      lt_trans zero_lt_one (one_lt_highDimCapacityFactor hn)
    rw [highDimCoeff_def]
    exact le_of_mass_le_volumeScaleFactor_mul hn1 hV hL hM hK_pos hM_le_K

/-- **Two-dimensional improved Berezin–Li–Yau variational closure** ($n = 2$): for $V > 0$,
$L > 0$, $M > 0$, and any integrable density $f : \mathbb{R}^2 \to \mathbb{R}$ with integrable
second moment satisfying $0 \le f(\xi) \le h_L(\|\xi\|)$ almost everywhere,
$\int_{\mathbb{R}^2} f(\xi)\,d\xi = M$, and $\int_{\mathbb{R}^2} \|\xi\|^2 f(\xi)\,d\xi \le M L$,
$$c_2 \frac{4\pi M}{V} \le L.$$ -/
theorem twoDim_variational_closure {V L M : ℝ}
    (hV : 0 < V) (hL : 0 < L) (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2),
      0 ≤ f ξ ∧ f ξ ≤ radialFrequencyEnvelope 2 V L ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin 2), f ξ) = M)
    (hupper : (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ 2 * f ξ) ≤ M * L) :
    twoDimCoeff * (4 * Real.pi * M / V) ≤ L := by
  have hpi : 0 < 4 * Real.pi := by positivity
  by_cases hsub : M ≤ volumeScaleFactor 2 V * L
  · rw [volumeScaleFactor_two] at hsub
    have hpolya : 4 * Real.pi * M / V ≤ L := by
      rw [div_le_iff₀ hV]
      have hmul := mul_le_mul_of_nonneg_left hsub hpi.le
      have hrhs : 4 * Real.pi * (V / (4 * Real.pi) * L) = L * V := by
        field_simp
      linarith
    have hc_lt : twoDimCoeff < 1 := twoDimCoeff_mem_Ioo.2
    calc
      twoDimCoeff * (4 * Real.pi * M / V) ≤ 1 * (4 * Real.pi * M / V) :=
        mul_le_mul_of_nonneg_right hc_lt.le (by positivity)
      _ ≤ L := by simpa using hpolya
  · push Not at hsub
    obtain ⟨y, hy_gt, hM_eq, hmom_lo⟩ :=
      twoDim_envelope_second_moment_bound hV hL hsub hf_int hf_mom hf_bounds hf_mass
    have hα : 0 < volumeScaleFactor 2 V := volumeScaleFactor_pos (by omega) hV
    have hscale_pos : 0 < volumeScaleFactor 2 V * L ^ 2 := mul_pos hα (sq_pos_of_pos hL)
    have hML_eq : M * L = volumeScaleFactor 2 V * L ^ 2 * (1 + Real.log y) := by
      rw [hM_eq]
      ring
    have hineq : y - 1 / 2 ≤ 1 + Real.log y :=
      le_of_mul_le_mul_left (hmom_lo.trans (hML_eq ▸ hupper)) hscale_pos
    have hsub_log : y - Real.log y ≤ 3 / 2 := by linarith
    have hy_le : y ≤ twoDimRoot := (sub_log_le_iff_le_twoDimRoot hy_gt.le).mp hsub_log
    have hlog_le : 1 + Real.log y ≤ twoDimCapacityFactor := by
      rw [twoDimCapacityFactor_def]
      linarith [Real.log_le_log (by linarith) hy_le]
    have hM_le_K : M ≤ volumeScaleFactor 2 V * L * twoDimCapacityFactor := by
      rw [hM_eq]
      exact mul_le_mul_of_nonneg_left hlog_le (mul_pos hα hL).le
    rw [volumeScaleFactor_two] at hM_le_K
    have hK_pos : 0 < twoDimCapacityFactor := lt_trans zero_lt_one one_lt_twoDimCapacityFactor
    have hdiv : 4 * Real.pi * M / V ≤ L * twoDimCapacityFactor := by
      rw [div_le_iff₀ hV]
      have hmul := mul_le_mul_of_nonneg_left hM_le_K hpi.le
      have hrhs : 4 * Real.pi * (V / (4 * Real.pi) * L * twoDimCapacityFactor) =
          L * twoDimCapacityFactor * V := by
        field_simp
      linarith
    rw [twoDimCoeff_def]
    calc
      twoDimCapacityFactor⁻¹ * (4 * Real.pi * M / V)
        ≤ twoDimCapacityFactor⁻¹ * (L * twoDimCapacityFactor) :=
          mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hK_pos.le)
      _ = L := by field_simp

end DimensionalClosure

/-! ### Unified Closure, Strict Classical Li–Yau Moment Gap, and Variational Sharpness -/

section UnifiedClosureAndGap

/-- **Unified improved Berezin–Li–Yau variational closure** ($n \ge 2$): for $V > 0$, $L > 0$,
$M > 0$, and any integrable density $f : \mathbb{R}^n \to \mathbb{R}$ with integrable second moment
satisfying $0 \le f(\xi) \le h_L(\|\xi\|)$ almost everywhere,
$\int_{\mathbb{R}^n} f(\xi)\,d\xi = M$, and $\int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi \le M L$,
$$c_n C_n V^{-2/n} M^{2/n} \le L.$$ -/
theorem improved_li_yau_variational_closure {n : ℕ} (hn : 2 ≤ n) {V L M : ℝ}
    (hV : 0 < V) (hL : 0 < L) (hM : 0 < M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ f ξ ∧ f ξ ≤ radialFrequencyEnvelope n V L ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M)
    (hupper : (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) ≤ M * L) :
    improvedLiYauCoeff n * weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) *
        M ^ ((2 : ℝ) / (n : ℝ)) ≤ L := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have h2d := twoDim_variational_closure hV hL hM hf_int hf_mom hf_bounds hf_mass hupper
    have hlhs : improvedLiYauCoeff 2 * weylConstant 2 *
        V ^ (-(2 : ℝ) / ((2 : ℕ) : ℝ)) * M ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) =
        twoDimCoeff * (4 * Real.pi * M / V) := by
      rw [improvedLiYauCoeff_two, weylConstant_two,
        show -(2 : ℝ) / ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num,
        show (2 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) by norm_num,
        Real.rpow_neg_one, Real.rpow_one]
      ring
    rwa [hlhs]
  · rw [improvedLiYauCoeff_of_three_le hn3]
    exact highDim_variational_closure hn3 hV hL hM hf_int hf_mom hf_bounds hf_mass hupper

/-- **Strict second-moment gap at the classical individual Li–Yau value**: in every dimension
$n \ge 2$, for $V > 0$, $M > 0$, and
$L_{\mathrm{LY}} = \frac{n}{n+2} C_n V^{-2/n} M^{2/n}$, any integrable density
$f : \mathbb{R}^n \to \mathbb{R}$ of mass $M$ with integrable second moment obeying the radial
frequency cap $0 \le f(\xi) \le h_{L_{\mathrm{LY}}}(\|\xi\|)$ almost everywhere satisfies the strict
inequality
$$M L_{\mathrm{LY}} < \int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi.$$ -/
theorem strict_moment_gap_at_liYau_bound {n : ℕ} (hn : 2 ≤ n) {V M : ℝ}
    (hV : 0 < V) (hM : 0 < M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_int : Integrable f volume)
    (hf_mom : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume)
    (hf_bounds : ∀ᵐ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ f ξ ∧
        f ξ ≤ radialFrequencyEnvelope n V
          (((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
            V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))) ‖ξ‖)
    (hf_mass : (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M) :
    M * (((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
        V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))) <
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ := by
  let W : ℝ := weylConstant n * V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))
  let L_LY : ℝ := ((n : ℝ) / ((n : ℝ) + 2)) * weylConstant n *
    V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))
  have hC_pos : 0 < weylConstant n := weylConstant_pos (by omega)
  have hW_pos : 0 < W := by
    dsimp [W]
    positivity
  have hcoeff_pos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 2) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hL_eq : L_LY = ((n : ℝ) / ((n : ℝ) + 2)) * W := by
    dsimp [L_LY, W]
    ring
  have hL_pos : 0 < L_LY := hL_eq ▸ mul_pos hcoeff_pos hW_pos
  change M * L_LY < ∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ
  by_contra! hle
  have hbound : improvedLiYauCoeff n * W ≤ L_LY := by
    have hcl :=
      improved_li_yau_variational_closure hn hV hL_pos hM hf_int hf_mom hf_bounds hf_mass hle
    calc
      improvedLiYauCoeff n * W
        = improvedLiYauCoeff n * weylConstant n *
            V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ)) := by
          dsimp [W]
          ring
      _ ≤ L_LY := hcl
  have hlt : L_LY < improvedLiYauCoeff n * W :=
    hL_eq ▸ mul_lt_mul_of_pos_right (improvedLiYauCoeff_mem_Ioo hn).1 hW_pos
  linarith

/-- **Variational sharpness of `improved_li_yau_variational_closure`**: for every $n \ge 2$,
$V > 0$, and $M > 0$, at the critical threshold
$L_* = c_n C_n V^{-2/n} M^{2/n}$ there exists an integrable radial ball-indicator density
$f : \mathbb{R}^n \to \mathbb{R}$ with integrable second moment satisfying
$0 \le f(\xi) \le h_{L_*}(\|\xi\|)$ everywhere, $\int_{\mathbb{R}^n} f(\xi)\,d\xi = M$, and
$\int_{\mathbb{R}^n} \|\xi\|^2 f(\xi)\,d\xi = M L_*$. -/
theorem improved_li_yau_variational_closure_sharp {n : ℕ} (hn : 2 ≤ n) {V M : ℝ}
    (hV : 0 < V) (hM : 0 < M) :
    let L : ℝ := improvedLiYauCoeff n * weylConstant n *
      V ^ (-(2 : ℝ) / (n : ℝ)) * M ^ ((2 : ℝ) / (n : ℝ))
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable f volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ) volume ∧
      (∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ f ξ ∧ f ξ ≤ radialFrequencyEnvelope n V L ‖ξ‖) ∧
      (∫ ξ : EuclideanSpace ℝ (Fin n), f ξ) = M ∧
      (∫ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ ^ 2 * f ξ) = M * L := by
  intro L
  let E := EuclideanSpace ℝ (Fin n)
  have hn1 : 1 ≤ n := by omega
  have hC_pos : 0 < weylConstant n := weylConstant_pos hn1
  have hc_pos : 0 < improvedLiYauCoeff n := improvedLiYauCoeff_pos hn
  have hL_pos : 0 < L := by
    dsimp [L]
    positivity
  have hball : ∀ R : ℝ,
      let g : E → ℝ := (Metric.ball (0 : E) R).indicator (fun ξ ↦ radialFrequencyEnvelope n V L ‖ξ‖)
      Integrable g volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * g ξ) volume ∧
      (∀ ξ : E, 0 ≤ g ξ ∧ g ξ ≤ radialFrequencyEnvelope n V L ‖ξ‖) ∧
      (∫ ξ : E, g ξ) = (∫ ξ in Metric.ball (0 : E) R, radialFrequencyEnvelope n V L ‖ξ‖) ∧
      (∫ ξ : E, ‖ξ‖ ^ 2 * g ξ) =
        (∫ ξ in Metric.ball (0 : E) R, ‖ξ‖ ^ 2 * radialFrequencyEnvelope n V L ‖ξ‖) := by
    intro R g
    have hcont : Continuous (fun ξ : E ↦ radialFrequencyEnvelope n V L ‖ξ‖) :=
      (continuous_radialFrequencyEnvelope hL_pos).comp continuous_norm
    have hg_int : Integrable g volume :=
      ((hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
        ball_subset_closedBall).integrable_indicator measurableSet_ball
    have hmom_eq : (fun ξ : E ↦ ‖ξ‖ ^ 2 * g ξ) =
        (Metric.ball (0 : E) R).indicator (fun ξ ↦ ‖ξ‖ ^ 2 * radialFrequencyEnvelope n V L ‖ξ‖) :=
      funext fun ξ ↦ by by_cases hξ : ξ ∈ Metric.ball (0 : E) R <;> simp [g, hξ]
    have hg_mom : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2 * g ξ) volume := by
      rw [hmom_eq]
      exact ((((continuous_norm.pow 2).mul hcont).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall).integrable_indicator
        measurableSet_ball
    refine ⟨hg_int, hg_mom, fun ξ ↦ ?_, integral_indicator measurableSet_ball, ?_⟩
    · by_cases hξ : ξ ∈ Metric.ball (0 : E) R
      · simp [g, indicator_of_mem hξ, radialFrequencyEnvelope_nonneg hV.le hL_pos.le ‖ξ‖]
      · simp [g, indicator_of_notMem hξ, radialFrequencyEnvelope_nonneg hV.le hL_pos.le ‖ξ‖]
    · rw [hmom_eq, integral_indicator measurableSet_ball]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨hg_int, hg_mom, hg_bds, hg_mass, hg_mom_eq⟩ := hball (Real.sqrt (twoDimRoot * L))
    have hL2 : V / (4 * Real.pi) * L * twoDimCapacityFactor = M := by
      have hL_eq : L = twoDimCapacityFactor⁻¹ * (4 * Real.pi * M / V) := by
        dsimp [L]
        rw [improvedLiYauCoeff_two, twoDimCoeff_def, weylConstant_two,
          show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num,
          show (2 : ℝ) / 2 = (1 : ℝ) by norm_num,
          Real.rpow_neg_one, Real.rpow_one]
        ring
      have hK_ne : twoDimCapacityFactor ≠ 0 :=
        (lt_trans zero_lt_one one_lt_twoDimCapacityFactor).ne'
      have hpi_ne : 4 * Real.pi ≠ 0 := by positivity
      have hV_ne : V ≠ 0 := hV.ne'
      rw [hL_eq]
      field_simp
    refine ⟨_, hg_int, hg_mom, hg_bds, ?_, ?_⟩
    · rw [hg_mass, setIntegral_radialFrequencyEnvelope_twoDim hL_pos one_lt_twoDimRoot.le,
        ← twoDimCapacityFactor_def, volumeScaleFactor_two]
      exact hL2
    · rw [hg_mom_eq, setIntegral_norm_sq_radialFrequencyEnvelope_twoDim hL_pos one_lt_twoDimRoot.le,
        ← twoDimCapacityFactor_eq_sub_half, volumeScaleFactor_two]
      calc
        V / (4 * Real.pi) * L ^ 2 * twoDimCapacityFactor
          = (V / (4 * Real.pi) * L * twoDimCapacityFactor) * L := by ring
        _ = M * L := by rw [hL2]
  · obtain ⟨hg_int, hg_mom, hg_bds, hg_mass, hg_mom_eq⟩ := hball (highDimRoot n * Real.sqrt L)
    have hα : 0 < volumeScaleFactor n V := volumeScaleFactor_pos hn1 hV
    have hK : 0 < highDimCapacityFactor n :=
      lt_trans zero_lt_one (one_lt_highDimCapacityFactor hn3)
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
    have hL_div : L =
        (M / (volumeScaleFactor n V * highDimCapacityFactor n)) ^ ((2 : ℝ) / (n : ℝ)) := by
      dsimp [L]
      rw [improvedLiYauCoeff_of_three_le hn3, highDimCoeff_def]
      conv_rhs =>
        rw [Real.div_rpow hM.le (mul_pos hα hK).le, div_eq_mul_inv,
          ← Real.rpow_neg (mul_pos hα hK).le, ← neg_div, Real.mul_rpow hα.le hK.le,
          volumeScaleFactor_rpow_neg_two_div hn1 hV]
      ring
    have hLn2 : volumeScaleFactor n V * L ^ ((n : ℝ) / 2) * highDimCapacityFactor n = M := by
      have hpow : L ^ ((n : ℝ) / 2) = M / (volumeScaleFactor n V * highDimCapacityFactor n) := by
        rw [hL_div, ← Real.rpow_mul (div_pos hM (mul_pos hα hK)).le]
        have hmul : ((2 : ℝ) / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by field_simp
        rw [hmul, Real.rpow_one]
      rw [hpow]
      have hαK_ne : volumeScaleFactor n V * highDimCapacityFactor n ≠ 0 := (mul_pos hα hK).ne'
      field_simp
    refine ⟨_, hg_int, hg_mom, hg_bds, ?_, ?_⟩
    · rw [hg_mass, setIntegral_radialFrequencyEnvelope_highDim hn3 hL_pos
        (one_lt_highDimRoot hn3).le, ← highDimCapacityFactor_def]
      exact hLn2
    · rw [hg_mom_eq, setIntegral_norm_sq_radialFrequencyEnvelope_highDim hn3 hL_pos
        (one_lt_highDimRoot hn3).le, ← highDimCapacityFactor_eq_pow_sub hn3,
        Real.rpow_one_add' hL_pos.le (by positivity)]
      calc
        volumeScaleFactor n V * (L * L ^ ((n : ℝ) / 2)) * highDimCapacityFactor n
          = (volumeScaleFactor n V * L ^ ((n : ℝ) / 2) * highDimCapacityFactor n) * L := by ring
        _ = M * L := by rw [hLn2]

end UnifiedClosureAndGap

end Papers.arxiv_2609_23923
