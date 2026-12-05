module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.JacobianSpectrum
public import Papers.arxiv_2602_05779.StabilitySynthesis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Fixed-Sparsity Edge-of-Chaos Stability, Slope Monotonicity, and Dead-Zone Specializations

This module connects the exact activation-sparsity thresholds (`Activations.lean`), the local
fixed-point convergence theorem (`EdgeOfChaos.lean`), the multi-layer Jacobian moment and trace
theory (`JacobianSpectrum.lean`), and the Edge-of-Chaos stability and finite-width bounds
(`StabilitySynthesis.lean`) for Emily Dent and Jared Tanner, *"How Controlling the Variance can
Improve Training Stability of Sparsely Activated DNNs and CNNs"* (`arXiv:2602.05779v2`) under
standard Lean axioms:

1. **Local fixed-point orbit convergence at Edge-of-Chaos initialization**:
   - Concrete specializations `exists_pos_tendsto_varianceMap_crelu_eoc` and
     `exists_pos_tendsto_varianceMap_cst_eoc` proving local orbit convergence
     $q^{(\ell)} \to q^*$ and $V(q^{(\ell)}) \to q^*$ for all $\tau \ge 0$, $m > 0$, $q^* > 0$.
2. **Sparsity-threshold positivity and fixed-sparsity Edge-of-Chaos stability**:
   - Sign characterizations `creluSparsityThreshold_nonneg` ($s \in [1/2, 1)$),
     `creluSparsityThreshold_pos` ($s \in (1/2, 1)$), `cstSparsityThreshold_nonneg`
     ($s \in [0, 1)$), and `cstSparsityThreshold_pos` ($s \in (0, 1)$).
   - Unified fixed-sparsity Edge-of-Chaos theorems `crelu_fixedSparsity_eoc_stability`,
     `cst_fixedSparsity_eoc_stability`, `abs_nloVarSeq_le_crelu_fixedSparsity_eoc`, and
     `abs_nloVarSeq_le_cst_fixedSparsity_eoc`.
   - Strict antitonicity `strictAntiOn_deriv_varianceMap_crelu_eoc_fixedSparsity` and
     `strictAntiOn_deriv_varianceMap_cst_eoc_fixedSparsity` for $q^* \mapsto V'(q^*)$, together
     with sensitivity monotonicity `deriv_chiOne_crelu_eoc_strictAntiOn_of_pos`,
     `deriv_chiOne_crelu_eoc_pos_and_strictAntiOn_of_highSparsity`,
     `deriv_chiOne_cst_eoc_strictAntiOn_of_pos`, and
     `deriv_chiOne_cst_eoc_pos_and_strictAntiOn_of_highSparsity` proving that increasing $q^*$
     strictly reduces $\chi'_1(q^*)$ and $|\chi'_1(q^*)|$ wherever $\chi'_1(q^*) > 0$ (and globally
     on $(0, \infty)$ at high sparsity), plus exact $1/c$ inverse scaling laws
     `eoc_fixedSparsity_scaling_crelu` and `eoc_fixedSparsity_scaling_cst` under
     $(q^*, m) \mapsto (c q^*, \sqrt{c}\,m)$ at fixed $s$ and $V'(q^*)$.
3. **Dead-zone Jacobian-moment and spectral-variance specializations**:
   - Specializations of the expected normalized Jacobian trace at Edge-of-Chaos initialization,
     the quantitative dead-zone lower bounds `one_lt_diagJacobianMoment_ratio_crelu`,
     `one_lt_diagJacobianMoment_ratio_cst`, tight fixed-sparsity strict bounds
     `one_div_one_sub_lt_diagJacobianMoment_ratio_crelu` and
     `one_div_one_sub_lt_diagJacobianMoment_ratio_cst` ($\mu_2 / \mu_1^2 > (1 - s)^{-1}$), and
     strict linear depth growth of the asymptotic $J J^T$ spectral variance.

## Main declarations

* `Papers.arxiv_2602_05779.exists_pos_tendsto_varianceMap_crelu_eoc`,
  `Papers.arxiv_2602_05779.exists_pos_tendsto_varianceMap_cst_eoc`
* `Papers.arxiv_2602_05779.creluSparsityThreshold_nonneg`,
  `Papers.arxiv_2602_05779.creluSparsityThreshold_pos`,
  `Papers.arxiv_2602_05779.cstSparsityThreshold_nonneg`,
  `Papers.arxiv_2602_05779.cstSparsityThreshold_pos`
* `Papers.arxiv_2602_05779.crelu_fixedSparsity_eoc_stability`,
  `Papers.arxiv_2602_05779.cst_fixedSparsity_eoc_stability`,
  `Papers.arxiv_2602_05779.abs_nloVarSeq_le_crelu_fixedSparsity_eoc`,
  `Papers.arxiv_2602_05779.abs_nloVarSeq_le_cst_fixedSparsity_eoc`
* `Papers.arxiv_2602_05779.strictAntiOn_deriv_varianceMap_crelu_eoc_fixedSparsity`,
  `Papers.arxiv_2602_05779.strictAntiOn_deriv_varianceMap_cst_eoc_fixedSparsity`,
  `Papers.arxiv_2602_05779.deriv_chiOne_crelu_eoc_strictAntiOn_of_pos`,
  `Papers.arxiv_2602_05779.deriv_chiOne_crelu_eoc_pos_and_strictAntiOn_of_highSparsity`,
  `Papers.arxiv_2602_05779.deriv_chiOne_cst_eoc_strictAntiOn_of_pos`,
  `Papers.arxiv_2602_05779.deriv_chiOne_cst_eoc_pos_and_strictAntiOn_of_highSparsity`,
  `Papers.arxiv_2602_05779.eoc_fixedSparsity_scaling_crelu`,
  `Papers.arxiv_2602_05779.eoc_fixedSparsity_scaling_cst`
* `Papers.arxiv_2602_05779.one_lt_diagJacobianMoment_ratio_crelu`,
  `Papers.arxiv_2602_05779.one_lt_diagJacobianMoment_ratio_cst`,
  `Papers.arxiv_2602_05779.one_div_one_sub_lt_diagJacobianMoment_ratio_crelu`,
  `Papers.arxiv_2602_05779.one_div_one_sub_lt_diagJacobianMoment_ratio_cst`,
  `Papers.arxiv_2602_05779.crelu_spectralVariance_pos_and_strictMono`,
  `Papers.arxiv_2602_05779.cst_spectralVariance_pos_and_strictMono`

## Source correspondence

* Section 2, Section 2.1 (`sec:reducing_vprimeprime`), Section 2.2 (`thm:finite_dim_nlo`),
  Section 2.3 (`fig:chiprime_crelu_heatmap_multi_s`), Appendix A (`app_further_on_chi`),
  Appendix C (`app:var_map_cst`), Appendix D (`app:further_sparsifying_activations`), &
  Appendix G.2.1.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2602_05779

/-! ### Local fixed-point convergence for $\mathrm{CReLU}_{\tau,m}$ and $\mathrm{CST}_{\tau,m}$ -/

/-- At Edge-of-Chaos initialization for $\mathrm{CReLU}_{\tau,m}$ ($\tau \ge 0$, $m > 0$,
$q^* > 0$), there exists $\delta > 0$ such that every variance orbit
$q^{(\ell+1)} = V_{\mathrm{CReLU}_{\tau,m}}(q^{(\ell)})$ with $|q^{(0)} - q^*| < \delta$ converges
to $q^*$ along with $V_{\mathrm{CReLU}_{\tau,m}}(q^{(\ell)}) \to q^*$. -/
theorem exists_pos_tendsto_varianceMap_crelu_eoc {τ m qStar : ℝ}
    (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar) :
    ∃ δ > 0, ∀ q : ℕ → ℝ,
      (∀ ℓ, q (ℓ + 1) = varianceMap (crelu τ m)
        (eocWeightVar (crelu τ m) qStar) (eocBiasVar (crelu τ m) qStar) (q ℓ)) →
      |q 0 - qStar| < δ →
        Tendsto q atTop (𝓝 qStar) ∧
          Tendsto (fun ℓ ↦ varianceMap (crelu τ m)
            (eocWeightVar (crelu τ m) qStar) (eocBiasVar (crelu τ m) qStar) (q ℓ))
            atTop (𝓝 qStar) := by
  obtain ⟨_, _, _, hfp, hv_pos, hv_lt⟩ := deriv_varianceMap_crelu_eoc_mem_Ioo hτ hm hq
  refine exists_pos_tendsto_of_abs_deriv_lt_one hfp
    (hasDerivAt_varianceMap_crelu hq hm.le _ _).differentiableAt ?_
  rwa [abs_of_pos hv_pos]

/-- At Edge-of-Chaos initialization for $\mathrm{CST}_{\tau,m}$ ($\tau \ge 0$, $m > 0$,
$q^* > 0$), there exists $\delta > 0$ such that every variance orbit
$q^{(\ell+1)} = V_{\mathrm{CST}_{\tau,m}}(q^{(\ell)})$ with $|q^{(0)} - q^*| < \delta$ converges
to $q^*$ along with $V_{\mathrm{CST}_{\tau,m}}(q^{(\ell)}) \to q^*$. -/
theorem exists_pos_tendsto_varianceMap_cst_eoc {τ m qStar : ℝ}
    (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar) :
    ∃ δ > 0, ∀ q : ℕ → ℝ,
      (∀ ℓ, q (ℓ + 1) = varianceMap (cst τ m)
        (eocWeightVar (cst τ m) qStar) (eocBiasVar (cst τ m) qStar) (q ℓ)) →
      |q 0 - qStar| < δ →
        Tendsto q atTop (𝓝 qStar) ∧
          Tendsto (fun ℓ ↦ varianceMap (cst τ m)
            (eocWeightVar (cst τ m) qStar) (eocBiasVar (cst τ m) qStar) (q ℓ))
            atTop (𝓝 qStar) := by
  obtain ⟨_, _, _, hfp, hv_pos, hv_lt⟩ := deriv_varianceMap_cst_eoc_mem_Ioo hτ hm hq
  have hdiff : DifferentiableAt ℝ
      (varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar) (eocBiasVar (cst τ m) qStar))
      qStar := by
    rw [funext (varianceMap_cst_eq hτ hm.le _ _)]
    exact ((hasDerivAt_varianceMap_crelu hq hm.le _ _).const_mul 2
      |>.sub_const _).differentiableAt
  refine exists_pos_tendsto_of_abs_deriv_lt_one hfp hdiff ?_
  rwa [abs_of_pos hv_pos]

/-! ### Sparsity-threshold sign lemmas and fixed-sparsity Edge-of-Chaos stability -/

private lemma erfInv_nonneg_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    0 ≤ Real.erfInv x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · have herf : TauCeti.Real.erf (Real.erfInv 0) = TauCeti.Real.erf 0 := by
      rw [Real.erf_erfInv ⟨by norm_num, by norm_num⟩, TauCeti.Real.erf_zero]
    exact (TauCeti.Real.strictMono_erf.injective herf).ge
  · exact (Real.erfInv_pos_iff.mpr ⟨hpos, hx.2⟩).le

/-- For $q^* \ge 0$ and target sparsity $s \in [1/2, 1)$, `creluSparsityThreshold qStar s` is
nonnegative. -/
theorem creluSparsityThreshold_nonneg {qStar s : ℝ} (hq : 0 ≤ qStar)
    (hs : s ∈ Set.Ico (1 / 2) 1) :
    0 ≤ creluSparsityThreshold qStar s := by
  rw [creluSparsityThreshold_eq_erfInv hq ⟨by linarith [hs.1], hs.2⟩]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (erfInv_nonneg_of_mem_Ico ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- For $q^* > 0$ and target sparsity $s \in (1/2, 1)$, `creluSparsityThreshold qStar s` is
strictly positive. -/
theorem creluSparsityThreshold_pos {qStar s : ℝ} (hq : 0 < qStar)
    (hs : s ∈ Set.Ioo (1 / 2) 1) :
    0 < creluSparsityThreshold qStar s := by
  rw [creluSparsityThreshold_eq_erfInv hq.le ⟨by linarith [hs.1], hs.2⟩]
  exact mul_pos (by positivity)
    (Real.erfInv_pos_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- For any $q^* \in \mathbb{R}$ and target sparsity $s \in [0, 1)$,
`cstSparsityThreshold qStar s` is nonnegative. -/
theorem cstSparsityThreshold_nonneg (qStar : ℝ) {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    0 ≤ cstSparsityThreshold qStar s := by
  rw [cstSparsityThreshold_def]
  exact mul_nonneg (Real.sqrt_nonneg _) (erfInv_nonneg_of_mem_Ico hs)

/-- For $q^* > 0$ and target sparsity $s \in (0, 1)$, `cstSparsityThreshold qStar s` is strictly
positive. -/
theorem cstSparsityThreshold_pos {qStar s : ℝ} (hq : 0 < qStar) (hs : s ∈ Set.Ioo 0 1) :
    0 < cstSparsityThreshold qStar s := by
  rw [cstSparsityThreshold_def]
  exact mul_pos (by positivity) (Real.erfInv_pos_iff.mpr hs)

/-- At any target sparsity $s \in [1/2, 1)$, clip height $m > 0$, and variance $q^* > 0$, setting
$\hat{\tau} = \mathrm{creluSparsityThreshold}\;q^*\;s$ simultaneously achieves exact Gaussian
activation sparsity $s$, positive Edge-of-Chaos weight and bias variances, $\chi_1(q^*) = 1$,
$V(q^*) = q^*$, $0 < V'(q^*) < 1$, and local orbit convergence $q^{(\ell)} \to q^*$. -/
theorem crelu_fixedSparsity_eoc_stability {qStar m s : ℝ} (hq : 0 < qStar) (hm : 0 < m)
    (hs : s ∈ Set.Ico (1 / 2) 1) :
    let τ := creluSparsityThreshold qStar s
    let φ := crelu τ m
    let σwSq := eocWeightVar φ qStar
    let σbSq := eocBiasVar φ qStar
    (gaussianReal 0 1).real {z : ℝ | φ (√qStar * z) = 0} = s ∧
      0 < σwSq ∧ 0 < σbSq ∧ chiOne φ σwSq qStar = 1 ∧ varianceMap φ σwSq σbSq qStar = qStar ∧
      deriv (varianceMap φ σwSq σbSq) qStar ∈ Set.Ioo 0 1 ∧
      ∃ δ > 0, ∀ q : ℕ → ℝ, (∀ ℓ, q (ℓ + 1) = varianceMap φ σwSq σbSq (q ℓ)) →
        |q 0 - qStar| < δ →
          Tendsto q atTop (𝓝 qStar) ∧
            Tendsto (fun ℓ ↦ varianceMap φ σwSq σbSq (q ℓ)) atTop (𝓝 qStar) := by
  have hτ : 0 ≤ creluSparsityThreshold qStar s := creluSparsityThreshold_nonneg hq.le hs
  obtain ⟨hw, hb, hchi, hfp, hv_pos, hv_lt⟩ := deriv_varianceMap_crelu_eoc_mem_Ioo hτ hm hq
  exact ⟨gaussianReal_crelu_eq_zero hq hm ⟨by linarith [hs.1], hs.2⟩,
    hw, hb, hchi, hfp, ⟨hv_pos, hv_lt⟩,
    exists_pos_tendsto_varianceMap_crelu_eoc hτ hm hq⟩

/-- At any target sparsity $s \in (0, 1)$, clip height $m > 0$, and variance $q^* > 0$, setting
$\hat{\tau} = \mathrm{cstSparsityThreshold}\;q^*\;s$ simultaneously achieves exact Gaussian
activation sparsity $s$, positive Edge-of-Chaos weight and bias variances, $\chi_1(q^*) = 1$,
$V(q^*) = q^*$, $0 < V'(q^*) < 1$, and local orbit convergence $q^{(\ell)} \to q^*$. -/
theorem cst_fixedSparsity_eoc_stability {qStar m s : ℝ} (hq : 0 < qStar) (hm : 0 < m)
    (hs : s ∈ Set.Ioo 0 1) :
    let τ := cstSparsityThreshold qStar s
    let φ := cst τ m
    let σwSq := eocWeightVar φ qStar
    let σbSq := eocBiasVar φ qStar
    (gaussianReal 0 1).real {z : ℝ | φ (√qStar * z) = 0} = s ∧
      0 < σwSq ∧ 0 < σbSq ∧ chiOne φ σwSq qStar = 1 ∧ varianceMap φ σwSq σbSq qStar = qStar ∧
      deriv (varianceMap φ σwSq σbSq) qStar ∈ Set.Ioo 0 1 ∧
      ∃ δ > 0, ∀ q : ℕ → ℝ, (∀ ℓ, q (ℓ + 1) = varianceMap φ σwSq σbSq (q ℓ)) →
        |q 0 - qStar| < δ →
          Tendsto q atTop (𝓝 qStar) ∧
            Tendsto (fun ℓ ↦ varianceMap φ σwSq σbSq (q ℓ)) atTop (𝓝 qStar) := by
  have hτ : 0 ≤ cstSparsityThreshold qStar s := (cstSparsityThreshold_pos hq hs).le
  obtain ⟨hw, hb, hchi, hfp, hv_pos, hv_lt⟩ := deriv_varianceMap_cst_eoc_mem_Ioo hτ hm hq
  exact ⟨gaussianReal_cst_eq_zero hq hm hs, hw, hb, hchi, hfp, ⟨hv_pos, hv_lt⟩,
    exists_pos_tendsto_varianceMap_cst_eoc hτ hm hq⟩

/-- Fixed-sparsity Edge-of-Chaos specialization of the finite-width next-leading-order variance
bound `abs_nloVarSeq_le` for $\mathrm{CReLU}_{\hat{\tau},m}$ ($s \in [1/2, 1)$, $m > 0$,
$q^* > 0$). -/
theorem abs_nloVarSeq_le_crelu_fixedSparsity_eoc {s m qStar : ℝ} {q r q1 : ℕ → ℝ}
    (hs : s ∈ Set.Ico (1 / 2) 1) (hm : 0 < m) (hq : 0 < qStar)
    (hq_rec : ∀ ℓ ≥ 1, q (ℓ + 1) = varianceMap (crelu (creluSparsityThreshold qStar s) m)
      (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)
      (eocBiasVar (crelu (creluSparsityThreshold qStar s) m) qStar) (q ℓ))
    (hr_rec : ∀ ℓ ≥ 1, r (ℓ + 1) =
      (deriv (varianceMap (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)
        (eocBiasVar (crelu (creluSparsityThreshold qStar s) m) qStar)) (q ℓ)) ^ 2 * r ℓ +
      (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar) ^ 2 *
        fourthMomentGap (crelu (creluSparsityThreshold qStar s) m) (q ℓ))
    (hq1_rec : ∀ ℓ ≥ 1, q1 (ℓ + 1) =
      deriv (varianceMap (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)
        (eocBiasVar (crelu (creluSparsityThreshold qStar s) m) qStar)) (q ℓ) * q1 ℓ +
      (1 / 2) * deriv (deriv (varianceMap (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)
        (eocBiasVar (crelu (creluSparsityThreshold qStar s) m) qStar))) (q ℓ) * r ℓ)
    (hq_init : q 1 = qStar) (hq1_init : q1 1 = 0) (hr_init : r 1 = 0) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    let τ := creluSparsityThreshold qStar s
    let V := varianceMap (crelu τ m) (eocWeightVar (crelu τ m) qStar)
      (eocBiasVar (crelu τ m) qStar)
    |q1 ℓ| ≤ ((eocWeightVar (crelu τ m) qStar) ^ 2 / 2) *
      (|deriv (deriv V) qStar| * |fourthMomentGap (crelu τ m) qStar| /
        ((1 - deriv V qStar) ^ 2 * (1 + deriv V qStar))) := by
  have hτ : 0 ≤ creluSparsityThreshold qStar s := creluSparsityThreshold_nonneg hq.le hs
  simpa only [fourthMomentGap_def] using abs_nloVarSeq_le_crelu_eoc hτ hm hq hq_rec
    (fun k hk ↦ by simpa only [fourthMomentGap_def] using hr_rec k hk)
    hq1_rec hq_init hq1_init hr_init hℓ

/-- Fixed-sparsity Edge-of-Chaos specialization of the finite-width next-leading-order variance
bound `abs_nloVarSeq_le` for $\mathrm{CST}_{\hat{\tau},m}$ ($s \in (0, 1)$, $m > 0$,
$q^* > 0$). -/
theorem abs_nloVarSeq_le_cst_fixedSparsity_eoc {s m qStar : ℝ} {q r q1 : ℕ → ℝ}
    (hs : s ∈ Set.Ioo 0 1) (hm : 0 < m) (hq : 0 < qStar)
    (hq_rec : ∀ ℓ ≥ 1, q (ℓ + 1) = varianceMap (cst (cstSparsityThreshold qStar s) m)
      (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)
      (eocBiasVar (cst (cstSparsityThreshold qStar s) m) qStar) (q ℓ))
    (hr_rec : ∀ ℓ ≥ 1, r (ℓ + 1) =
      (deriv (varianceMap (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)
        (eocBiasVar (cst (cstSparsityThreshold qStar s) m) qStar)) (q ℓ)) ^ 2 * r ℓ +
      (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar) ^ 2 *
        fourthMomentGap (cst (cstSparsityThreshold qStar s) m) (q ℓ))
    (hq1_rec : ∀ ℓ ≥ 1, q1 (ℓ + 1) =
      deriv (varianceMap (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)
        (eocBiasVar (cst (cstSparsityThreshold qStar s) m) qStar)) (q ℓ) * q1 ℓ +
      (1 / 2) * deriv (deriv (varianceMap (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)
        (eocBiasVar (cst (cstSparsityThreshold qStar s) m) qStar))) (q ℓ) * r ℓ)
    (hq_init : q 1 = qStar) (hq1_init : q1 1 = 0) (hr_init : r 1 = 0) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    let τ := cstSparsityThreshold qStar s
    let V := varianceMap (cst τ m) (eocWeightVar (cst τ m) qStar)
      (eocBiasVar (cst τ m) qStar)
    |q1 ℓ| ≤ ((eocWeightVar (cst τ m) qStar) ^ 2 / 2) *
      (|deriv (deriv V) qStar| * |fourthMomentGap (cst τ m) qStar| /
        ((1 - deriv V qStar) ^ 2 * (1 + deriv V qStar))) := by
  have hτ : 0 ≤ cstSparsityThreshold qStar s := (cstSparsityThreshold_pos hq hs).le
  simpa only [fourthMomentGap_def] using abs_nloVarSeq_le_cst_eoc hτ hm hq hq_rec
    (fun k hk ↦ by simpa only [fourthMomentGap_def] using hr_rec k hk)
    hq1_rec hq_init hq1_init hr_init hℓ

/-! ### Fixed-sparsity strict antitonicity of the Edge-of-Chaos variance slope $V'(q^*)$ -/

private lemma strictAntiOn_scaledMills_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    StrictAntiOn
      (fun u : ℝ ↦
        u / (Real.exp ((α + u) ^ 2) * (TauCeti.Real.erf (α + u) - TauCeti.Real.erf α)))
      (Set.Ioi 0) := by
  set N : ℝ → ℝ := fun u ↦
    Real.exp ((α + u) ^ 2) * (TauCeti.Real.erf (α + u) - TauCeti.Real.erf α)
  set dN : ℝ → ℝ := fun u ↦ 2 * (α + u) * N u + 2 / √Real.pi
  have hN_nonneg : ∀ u ≥ 0, 0 ≤ N u := fun u hu ↦
    mul_nonneg (Real.exp_nonneg _)
      (sub_nonneg.mpr (TauCeti.Real.strictMono_erf.monotone (by linarith)))
  have hN_pos : ∀ u > 0, 0 < N u := fun u hu ↦
    mul_pos (Real.exp_pos _)
      (sub_pos.mpr (TauCeti.Real.strictMono_erf (by linarith)))
  have hdN_pos : ∀ u ≥ 0, 0 < dN u := fun u hu ↦ by
    have h1 : 0 ≤ 2 * (α + u) * N u := mul_nonneg (by linarith) (hN_nonneg u hu)
    have h2 : (0 : ℝ) < 2 / √Real.pi := by positivity
    simp only [dN]; linarith
  have hN_deriv : ∀ u : ℝ, HasDerivAt N (dN u) u := fun u ↦ by
    have hshift : HasDerivAt (fun t : ℝ ↦ α + t) 1 u := by simpa using (hasDerivAt_id u).const_add α
    have hsq : HasDerivAt (fun t : ℝ ↦ (α + t) ^ 2) (2 * (α + u)) u :=
      ((hasDerivAt_pow 2 (α + u)).comp u hshift).congr_deriv (by simp)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((α + t) ^ 2))
        (Real.exp ((α + u) ^ 2) * (2 * (α + u))) u := hsq.exp
    have herf : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf (α + t) - TauCeti.Real.erf α)
        ((2 / √Real.pi) * Real.exp (-(α + u) ^ 2)) u :=
      (((TauCeti.Real.hasDerivAt_erf (α + u)).comp u hshift).sub_const _).congr_deriv
        (by simp)
    refine (hexp.mul herf).congr_deriv ?_
    have hexp_cancel : Real.exp ((α + u) ^ 2) * Real.exp (-(α + u) ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [dN, N]
    linear_combination (2 / √Real.pi) * hexp_cancel
  set K : ℝ → ℝ := fun u ↦ u * dN u - N u
  have hK_deriv : ∀ u : ℝ, HasDerivAt K (u * (2 * N u + 2 * (α + u) * dN u)) u := fun u ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (α + t)) 2 u := by
      simpa using ((hasDerivAt_id u).const_add α).const_mul 2
    have hdN_deriv : HasDerivAt dN (2 * N u + 2 * (α + u) * dN u) u :=
      ((hlin.mul (hN_deriv u)).add_const (2 / √Real.pi)).congr_deriv (by ring)
    exact (((hasDerivAt_id u).mul hdN_deriv).sub (hN_deriv u)).congr_deriv
      (by simp only [id]; ring)
  have hK_mono : StrictMonoOn K (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hK_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [(hK_deriv u).deriv]
    have hpos1 : 0 < 2 * N u + 2 * (α + u) * dN u := by
      have hn : 0 < N u := hN_pos u hu
      have hd : 0 < dN u := hdN_pos u hu.le
      have ha : 0 ≤ 2 * (α + u) * dN u := mul_nonneg (by linarith) hd.le
      linarith
    exact mul_pos hu hpos1
  have hK_pos : ∀ u > 0, 0 < K u := fun u hu ↦ by
    have h0 : K 0 = 0 := by simp [K, N]
    simpa [h0] using hK_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  have hQ_mono : StrictMonoOn (fun u ↦ N u / u) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun u hu ↦ ?_
    · intro u hu
      exact ((hN_deriv u).continuousAt.div continuousAt_id
        (Set.mem_Ioi.mp hu).ne').continuousWithinAt
    · rw [interior_Ioi] at hu
      have hd : HasDerivAt (fun t ↦ N t / t) (K u / u ^ 2) u := by
        refine ((hN_deriv u).div (hasDerivAt_id u) hu.ne').congr_deriv ?_
        simp only [K, id]; ring
      rw [hd.deriv]
      exact div_pos (hK_pos u hu) (sq_pos_of_pos hu)
  intro u1 hu1 u2 hu2 hlt
  have h1 : 0 < N u1 / u1 := div_pos (hN_pos u1 hu1) hu1
  have h2 : N u1 / u1 < N u2 / u2 := hQ_mono hu1 hu2 hlt
  have hinv := inv_strictAntiOn h1 (lt_trans h1 h2) h2
  simpa [inv_div] using hinv

private lemma eoc_slope_crelu_formula {α m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    let τ := √(2 * q) * α
    deriv (varianceMap (crelu τ m)
        (eocWeightVar (crelu τ m) q) (eocBiasVar (crelu τ m) q)) q =
      1 - (2 / √Real.pi) *
        ((m / √(2 * q)) /
          (Real.exp ((α + m / √(2 * q)) ^ 2) *
            (TauCeti.Real.erf (α + m / √(2 * q)) - TauCeti.Real.erf α))) := by
  dsimp only
  set τ := √(2 * q) * α
  set u := m / √(2 * q)
  have h2q : √(2 * q) ≠ 0 := by positivity
  have hpi : √Real.pi ≠ 0 := by positivity
  have hτ_div : τ / √(2 * q) = α := mul_div_cancel_left₀ α h2q
  have hτm_div : (τ + m) / √(2 * q) = α + u := by rw [add_div, hτ_div]
  have hτm_sq : -(τ + m) ^ 2 / (2 * q) = -(α + u) ^ 2 := by
    have hsq : (α + u) ^ 2 = (τ + m) ^ 2 / (2 * q) := by
      rw [← hτm_div, div_pow, Real.sq_sqrt (by positivity)]
    rw [neg_div, ← hsq]
  have hdiff_pos : 0 < TauCeti.Real.erf (α + u) - TauCeti.Real.erf α :=
    sub_pos.mpr (TauCeti.Real.strictMono_erf (lt_add_of_pos_right α (by positivity)))
  have hm_sqrt : m / √(2 * Real.pi * q) = u / √Real.pi := by
    simp only [u]
    rw [div_div, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * q)]
    congr 2; ring
  rw [deriv_varianceMap_crelu hq hm.le, eocWeightVar_def,
    diagJacobianMoment_crelu_eq le_rfl hq hm.le, hτ_div, hτm_div, hτm_sq, hm_sqrt, Real.exp_neg]
  have hexp_ne : Real.exp ((α + u) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hdiff_pos.ne', hexp_ne, hpi]

private lemma strictAntiOn_eoc_slope_of_nonneg {α m : ℝ} (hα : 0 ≤ α) (hm : 0 < m) :
    StrictAntiOn
      (fun q : ℝ ↦ deriv
        (varianceMap (crelu (√(2 * q) * α) m)
          (eocWeightVar (crelu (√(2 * q) * α) m) q)
          (eocBiasVar (crelu (√(2 * q) * α) m) q)) q)
      (Set.Ioi 0) := by
  intro q1 hq1 q2 hq2 hlt
  rw [Set.mem_Ioi] at hq1 hq2
  dsimp only
  rw [eoc_slope_crelu_formula hm hq1, eoc_slope_crelu_formula hm hq2]
  have hu2_pos : 0 < m / √(2 * q2) := by positivity
  have hu1_pos : 0 < m / √(2 * q1) := by positivity
  have hu_lt : m / √(2 * q2) < m / √(2 * q1) :=
    div_lt_div_of_pos_left hm (by positivity) (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  have hmills := strictAntiOn_scaledMills_of_nonneg hα hu2_pos hu1_pos hu_lt
  have h2pi : (0 : ℝ) < 2 / √Real.pi := by positivity
  linarith [mul_lt_mul_of_pos_left hmills h2pi]

/-- For any fixed target sparsity $s \in [1/2, 1)$ and clip height $m > 0$, the Edge-of-Chaos
variance-map slope $q^* \mapsto V'_{\mathrm{CReLU}_{\hat{\tau}(q^*,s),m}}(q^*)$ is strictly
decreasing (`StrictAntiOn`) on $(0, \infty)$. -/
theorem strictAntiOn_deriv_varianceMap_crelu_eoc_fixedSparsity {s m : ℝ}
    (hs : s ∈ Set.Ico (1 / 2) 1) (hm : 0 < m) :
    StrictAntiOn
      (fun qStar ↦ deriv
        (varianceMap (crelu (creluSparsityThreshold qStar s) m)
          (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)
          (eocBiasVar (crelu (creluSparsityThreshold qStar s) m) qStar))
        qStar)
      (Set.Ioi 0) := by
  have hs_open : s ∈ Set.Ioo 0 1 := ⟨by linarith [hs.1], hs.2⟩
  have hα : 0 ≤ Real.erfInv (2 * s - 1) :=
    erfInv_nonneg_of_mem_Ico ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine (strictAntiOn_eoc_slope_of_nonneg hα hm).congr fun q hq ↦ ?_
  dsimp only
  rw [creluSparsityThreshold_eq_erfInv (Set.mem_Ioi.mp hq).le hs_open]

/-- For any fixed target sparsity $s \in (0, 1)$ and clip height $m > 0$, the Edge-of-Chaos
variance-map slope $q^* \mapsto V'_{\mathrm{CST}_{\hat{\tau}(q^*,s),m}}(q^*)$ is strictly
decreasing (`StrictAntiOn`) on $(0, \infty)$. -/
theorem strictAntiOn_deriv_varianceMap_cst_eoc_fixedSparsity {s m : ℝ}
    (hs : s ∈ Set.Ioo 0 1) (hm : 0 < m) :
    StrictAntiOn
      (fun qStar ↦ deriv
        (varianceMap (cst (cstSparsityThreshold qStar s) m)
          (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)
          (eocBiasVar (cst (cstSparsityThreshold qStar s) m) qStar))
        qStar)
      (Set.Ioi 0) := by
  have hα : 0 ≤ Real.erfInv s := (Real.erfInv_pos_iff.mpr hs).le
  refine (strictAntiOn_eoc_slope_of_nonneg hα hm).congr fun q hq ↦ ?_
  have hq_pos : 0 < q := Set.mem_Ioi.mp hq
  have hτ_nonneg : 0 ≤ cstSparsityThreshold q s := (cstSparsityThreshold_pos hq_pos hs).le
  dsimp only
  rw [deriv_varianceMap_cst hτ_nonneg hm.le, eocWeightVar_cst_eq hτ_nonneg hm.le hq_pos,
    deriv_varianceMap_crelu hq_pos hm.le, deriv_varianceMap_crelu hq_pos hm.le,
    cstSparsityThreshold_def]
  ring

/-! ### Sensitivity monotonicity $\chi'_1(q^*)$ and $1/q^*$ scaling at fixed sparsity -/

private lemma strictMonoOn_chiOne_scaledRatio_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    StrictMonoOn
      (fun u : ℝ ↦
        (α * Real.exp (-α ^ 2) - (α + u) * Real.exp (-(α + u) ^ 2)) /
          (TauCeti.Real.erf (α + u) - TauCeti.Real.erf α))
      (Set.Ioi 0) := by
  set N : ℝ → ℝ := fun u ↦ α * Real.exp (-α ^ 2) - (α + u) * Real.exp (-(α + u) ^ 2)
  set D : ℝ → ℝ := fun u ↦ TauCeti.Real.erf (α + u) - TauCeti.Real.erf α
  have hD_pos : ∀ u > 0, 0 < D u := fun u hu ↦
    sub_pos.mpr (TauCeti.Real.strictMono_erf (by linarith))
  have hN_deriv : ∀ u : ℝ,
      HasDerivAt N ((2 * (α + u) ^ 2 - 1) * Real.exp (-(α + u) ^ 2)) u := fun u ↦ by
    have hshift : HasDerivAt (fun t : ℝ ↦ α + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add α
    have hneg_sq : HasDerivAt (fun t : ℝ ↦ -(α + t) ^ 2) (-2 * (α + u)) u :=
      (((hasDerivAt_pow 2 (α + u)).comp u hshift).neg).congr_deriv (by simp)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(α + t) ^ 2))
        (Real.exp (-(α + u) ^ 2) * (-2 * (α + u))) u := hneg_sq.exp
    have hprod : HasDerivAt (fun t : ℝ ↦ (α + t) * Real.exp (-(α + t) ^ 2))
        ((1 - 2 * (α + u) ^ 2) * Real.exp (-(α + u) ^ 2)) u :=
      (hshift.mul hexp).congr_deriv (by ring)
    exact ((hasDerivAt_const u (α * Real.exp (-α ^ 2))).sub hprod).congr_deriv (by ring)
  have hD_deriv : ∀ u : ℝ,
      HasDerivAt D ((2 / √Real.pi) * Real.exp (-(α + u) ^ 2)) u := fun u ↦ by
    have hshift : HasDerivAt (fun t : ℝ ↦ α + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add α
    exact (((TauCeti.Real.hasDerivAt_erf (α + u)).comp u hshift).sub_const _).congr_deriv
      (by simp)
  set M : ℝ → ℝ := fun u ↦ (2 * (α + u) ^ 2 - 1) * D u - (2 / √Real.pi) * N u
  have hM_deriv : ∀ u : ℝ, HasDerivAt M (4 * (α + u) * D u) u := fun u ↦ by
    have hshift : HasDerivAt (fun t : ℝ ↦ α + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add α
    have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * (α + t) ^ 2 - 1) (4 * (α + u)) u :=
      ((((hasDerivAt_pow 2 (α + u)).comp u hshift).const_mul 2).sub_const 1).congr_deriv
        (by simp; ring)
    exact ((hpoly.mul (hD_deriv u)).sub ((hN_deriv u).const_mul (2 / √Real.pi))).congr_deriv
      (by ring)
  have hM_mono : StrictMonoOn M (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hM_deriv u).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [(hM_deriv u).deriv]
    exact mul_pos (by linarith) (hD_pos u hu)
  have hM_pos : ∀ u > 0, 0 < M u := fun u hu ↦ by
    have h0 : M 0 = 0 := by simp [M, N, D]
    simpa [h0] using hM_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun u hu ↦ ?_
  · intro u hu
    exact ((hN_deriv u).continuousAt.div (hD_deriv u).continuousAt
      (hD_pos u (Set.mem_Ioi.mp hu)).ne').continuousWithinAt
  · rw [interior_Ioi, Set.mem_Ioi] at hu
    have hd : HasDerivAt (fun t ↦ N t / D t)
        ((Real.exp (-(α + u) ^ 2) * M u) / (D u) ^ 2) u := by
      refine ((hN_deriv u).div (hD_deriv u) (hD_pos u hu).ne').congr_deriv ?_
      simp only [M]; ring
    rw [hd.deriv]
    exact div_pos (mul_pos (Real.exp_pos _) (hM_pos u hu)) (sq_pos_of_pos (hD_pos u hu))

private lemma eoc_chiOne_deriv_crelu_formula {α m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    let τ := √(2 * q) * α
    deriv (chiOne (crelu τ m) (eocWeightVar (crelu τ m) q)) q =
      (1 / (√Real.pi * q)) *
        ((α * Real.exp (-α ^ 2) - (α + m / √(2 * q)) * Real.exp (-(α + m / √(2 * q)) ^ 2)) /
          (TauCeti.Real.erf (α + m / √(2 * q)) - TauCeti.Real.erf α)) := by
  dsimp only
  set τ := √(2 * q) * α
  set u := m / √(2 * q)
  have h2q : √(2 * q) ≠ 0 := by positivity
  have hpi : √Real.pi ≠ 0 := by positivity
  have hτ_div : τ / √(2 * q) = α := mul_div_cancel_left₀ α h2q
  have hτm_div : (τ + m) / √(2 * q) = α + u := by rw [add_div, hτ_div]
  have hτ_sq : -τ ^ 2 / (2 * q) = -α ^ 2 := by
    have hsq : τ ^ 2 / (2 * q) = α ^ 2 := by
      rw [← hτ_div, div_pow, Real.sq_sqrt (by positivity)]
    rw [neg_div, hsq]
  have hτm_sq : -(τ + m) ^ 2 / (2 * q) = -(α + u) ^ 2 := by
    have hsq : (α + u) ^ 2 = (τ + m) ^ 2 / (2 * q) := by
      rw [← hτm_div, div_pow, Real.sq_sqrt (by positivity)]
    rw [neg_div, ← hsq]
  have hdiff_pos : 0 < TauCeti.Real.erf (α + u) - TauCeti.Real.erf α :=
    sub_pos.mpr (TauCeti.Real.strictMono_erf (lt_add_of_pos_right α (by positivity)))
  have hsqrt8 : √(8 * Real.pi * q ^ 3) = 2 * q * √Real.pi * √(2 * q) := by
    rw [show 8 * Real.pi * q ^ 3 = (2 * q) ^ 2 * (Real.pi * (2 * q)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul Real.pi_pos.le]
    ring
  have hτm_eq : τ + m = √(2 * q) * (α + u) := by rw [← hτm_div, mul_div_cancel₀ _ h2q]
  rw [deriv_chiOne_crelu hq hm.le, eocWeightVar_def,
    diagJacobianMoment_crelu_eq le_rfl hq hm.le, hτ_div, hτm_div, hτ_sq, hτm_sq, hsqrt8]
  rw [show τ = √(2 * q) * α from rfl, hτm_eq, inv_div]
  field_simp [h2q, hpi, hq.ne', hdiff_pos.ne']

private lemma strictAntiOn_eoc_chiOne_deriv_of_pos {α m : ℝ} (hα : 0 ≤ α) (hm : 0 < m) :
    let f := fun q : ℝ ↦ deriv
      (chiOne (crelu (√(2 * q) * α) m) (eocWeightVar (crelu (√(2 * q) * α) m) q)) q
    let S := {q : ℝ | q ∈ Set.Ioi 0 ∧ 0 < f q}
    StrictAntiOn f S ∧ StrictAntiOn (fun q ↦ |f q|) S := by
  dsimp only
  set f := fun q : ℝ ↦ deriv
    (chiOne (crelu (√(2 * q) * α) m) (eocWeightVar (crelu (√(2 * q) * α) m) q)) q
  set Q : ℝ → ℝ := fun u ↦
    (α * Real.exp (-α ^ 2) - (α + u) * Real.exp (-(α + u) ^ 2)) /
      (TauCeti.Real.erf (α + u) - TauCeti.Real.erf α)
  set S := {q : ℝ | q ∈ Set.Ioi 0 ∧ 0 < f q}
  have hanti : StrictAntiOn f S := by
    intro q1 hq1 q2 hq2 hlt
    have hq1_pos : 0 < q1 := hq1.1
    have hq2_pos : 0 < q2 := hq2.1
    have hf1 : f q1 = (1 / (√Real.pi * q1)) * Q (m / √(2 * q1)) :=
      eoc_chiOne_deriv_crelu_formula hm hq1_pos
    have hf2 : f q2 = (1 / (√Real.pi * q2)) * Q (m / √(2 * q2)) :=
      eoc_chiOne_deriv_crelu_formula hm hq2_pos
    have hQ2_pos : 0 < Q (m / √(2 * q2)) := by
      have hpos2 : 0 < (1 / (√Real.pi * q2)) * Q (m / √(2 * q2)) := hf2 ▸ hq2.2
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hpos2
    have hu_lt : m / √(2 * q2) < m / √(2 * q1) :=
      div_lt_div_of_pos_left hm (by positivity) (Real.sqrt_lt_sqrt (by positivity) (by linarith))
    have hQ_lt : Q (m / √(2 * q2)) < Q (m / √(2 * q1)) :=
      strictMonoOn_chiOne_scaledRatio_of_nonneg hα
        (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hu_lt
    have hc_lt : 1 / (√Real.pi * q2) < 1 / (√Real.pi * q1) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by gcongr)
    rw [hf1, hf2]
    exact mul_lt_mul' hc_lt.le hQ_lt hQ2_pos.le (by positivity)
  refine ⟨hanti, fun q1 hq1 q2 hq2 hlt ↦ ?_⟩
  dsimp only
  rw [abs_of_pos hq1.2, abs_of_pos hq2.2]
  exact hanti hq1 hq2 hlt

private lemma eoc_chiOne_deriv_pos_of_inv_sqrt_two_le {α m q : ℝ}
    (hα : 1 / √2 ≤ α) (hm : 0 < m) (hq : 0 < q) :
    0 < deriv (chiOne (crelu (√(2 * q) * α) m) (eocWeightVar (crelu (√(2 * q) * α) m) q)) q := by
  set ψ : ℝ → ℝ := fun t ↦ t * Real.exp (-t ^ 2)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((1 - 2 * t ^ 2) * Real.exp (-t ^ 2)) t := fun t ↦ by
    have hneg_sq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * t) t :=
      (hasDerivAt_pow 2 t).neg.congr_deriv (by ring)
    exact ((hasDerivAt_id t).mul hneg_sq.exp).congr_deriv (by simp; ring)
  have hψ_anti : StrictAntiOn ψ (Set.Ici (1 / √2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici (1 / √2))
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hψ_deriv t).deriv]
    have hsq : (1 / √2 : ℝ) ^ 2 < t ^ 2 :=
      pow_lt_pow_left₀ ht (by positivity) (by norm_num)
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have hu_pos : 0 < m / √(2 * q) := by positivity
  have hnum : 0 < α * Real.exp (-α ^ 2) -
      (α + m / √(2 * q)) * Real.exp (-(α + m / √(2 * q)) ^ 2) :=
    sub_pos.mpr (hψ_anti hα (by linarith : 1 / √2 ≤ α + m / √(2 * q)) (by linarith))
  have hden : 0 < TauCeti.Real.erf (α + m / √(2 * q)) - TauCeti.Real.erf α :=
    sub_pos.mpr (TauCeti.Real.strictMono_erf (by linarith))
  rw [eoc_chiOne_deriv_crelu_formula hm hq]
  exact mul_pos (by positivity) (div_pos hnum hden)

/-- On the locus where $\chi'_{1,\mathrm{CReLU}_{\hat{\tau}(q^*,s),m}}(q^*) > 0$ (`main.tex:399`),
for any fixed target sparsity $s \in [1/2, 1)$ and clip height $m > 0$, both $\chi'_1(q^*)$ and
$|\chi'_1(q^*)|$ are strictly decreasing (`StrictAntiOn`) in $q^*$. -/
theorem deriv_chiOne_crelu_eoc_strictAntiOn_of_pos {s m : ℝ}
    (hs : s ∈ Set.Ico (1 / 2) 1) (hm : 0 < m) :
    let S := {qStar : ℝ | qStar ∈ Set.Ioi 0 ∧
      0 < deriv (chiOne (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)) qStar}
    StrictAntiOn (fun qStar ↦ deriv (chiOne (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)) qStar) S ∧
      StrictAntiOn (fun qStar ↦ |deriv (chiOne (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)) qStar|) S := by
  have hs_open : s ∈ Set.Ioo 0 1 := ⟨by linarith [hs.1], hs.2⟩
  have hα : 0 ≤ Real.erfInv (2 * s - 1) :=
    erfInv_nonneg_of_mem_Ico ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hanti, habs⟩ := strictAntiOn_eoc_chiOne_deriv_of_pos hα hm
  have hcongr : ∀ q ∈ Set.Ioi (0 : ℝ),
      deriv (chiOne (crelu (creluSparsityThreshold q s) m)
        (eocWeightVar (crelu (creluSparsityThreshold q s) m) q)) q =
      deriv (chiOne (crelu (√(2 * q) * Real.erfInv (2 * s - 1)) m)
        (eocWeightVar (crelu (√(2 * q) * Real.erfInv (2 * s - 1)) m) q)) q := fun q hq ↦ by
    rw [creluSparsityThreshold_eq_erfInv (Set.mem_Ioi.mp hq).le hs_open]
  refine ⟨fun q1 hq1 q2 hq2 hlt ↦ ?_, fun q1 hq1 q2 hq2 hlt ↦ ?_⟩
  · dsimp only
    have hq1' := hq1.2; rw [hcongr q1 hq1.1] at hq1'
    have hq2' := hq2.2; rw [hcongr q2 hq2.1] at hq2'
    rw [hcongr q1 hq1.1, hcongr q2 hq2.1]
    exact hanti ⟨hq1.1, hq1'⟩ ⟨hq2.1, hq2'⟩ hlt
  · dsimp only
    have hq1' := hq1.2; rw [hcongr q1 hq1.1] at hq1'
    have hq2' := hq2.2; rw [hcongr q2 hq2.1] at hq2'
    rw [hcongr q1 hq1.1, hcongr q2 hq2.1]
    exact habs ⟨hq1.1, hq1'⟩ ⟨hq2.1, hq2'⟩ hlt

/-- At high sparsity $\mathrm{erf}(1/\sqrt{2}) \le 2s - 1$ ($s < 1$, i.e. $\hat{\tau} \ge
\sqrt{q^*}$) and clip height $m > 0$, $\chi'_{1,\mathrm{CReLU}_{\hat{\tau}(q^*,s),m}}(q^*) > 0$
for all $q^* > 0$, and both $\chi'_1(q^*)$ and $|\chi'_1(q^*)|$ are strictly decreasing
(`StrictAntiOn`) on the entire half-line $(0, \infty)$. -/
theorem deriv_chiOne_crelu_eoc_pos_and_strictAntiOn_of_highSparsity {s m : ℝ}
    (hs_low : TauCeti.Real.erf (1 / √2) ≤ 2 * s - 1) (hs_lt : s < 1) (hm : 0 < m) :
    (∀ qStar ∈ Set.Ioi 0,
      0 < deriv (chiOne (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)) qStar) ∧
      StrictAntiOn (fun qStar ↦ deriv (chiOne (crelu (creluSparsityThreshold qStar s) m)
          (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)) qStar)
        (Set.Ioi 0) ∧
      StrictAntiOn (fun qStar ↦ |deriv (chiOne (crelu (creluSparsityThreshold qStar s) m)
          (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)) qStar|)
        (Set.Ioi 0) := by
  have herf_pos : 0 < TauCeti.Real.erf (1 / √2) := TauCeti.Real.erf_pos (by positivity)
  have hs_half : 1 / 2 ≤ s := by linarith
  have hs_open : s ∈ Set.Ioo 0 1 := ⟨by linarith, hs_lt⟩
  have herf_eq : TauCeti.Real.erf (Real.erfInv (2 * s - 1)) = 2 * s - 1 :=
    Real.erf_erfInv ⟨by linarith, by linarith⟩
  have hα : 1 / √2 ≤ Real.erfInv (2 * s - 1) :=
    TauCeti.Real.strictMono_erf.le_iff_le.mp (herf_eq.symm ▸ hs_low)
  have hpos : ∀ qStar ∈ Set.Ioi 0,
      0 < deriv (chiOne (crelu (creluSparsityThreshold qStar s) m)
        (eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar)) qStar :=
    fun q hq ↦ by
      rw [creluSparsityThreshold_eq_erfInv (Set.mem_Ioi.mp hq).le hs_open]
      exact eoc_chiOne_deriv_pos_of_inv_sqrt_two_le hα hm hq
  obtain ⟨hanti, habs⟩ := deriv_chiOne_crelu_eoc_strictAntiOn_of_pos ⟨hs_half, hs_lt⟩ hm
  refine ⟨hpos,
    fun q1 hq1 q2 hq2 hlt ↦ hanti ⟨hq1, hpos q1 hq1⟩ ⟨hq2, hpos q2 hq2⟩ hlt,
    fun q1 hq1 q2 hq2 hlt ↦ habs ⟨hq1, hpos q1 hq1⟩ ⟨hq2, hpos q2 hq2⟩ hlt⟩

private lemma deriv_chiOne_cst_eoc_eq_crelu {τ m q : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m)
    (hq : 0 < q) :
    deriv (chiOne (cst τ m) (eocWeightVar (cst τ m) q)) q =
      deriv (chiOne (crelu τ m) (eocWeightVar (crelu τ m) q)) q := by
  rw [deriv_chiOne_cst hτ hm.le hq, eocWeightVar_cst_eq hτ hm.le hq,
    deriv_chiOne_crelu hq hm.le, deriv_chiOne_crelu hq hm.le]
  ring

/-- On the locus where $\chi'_{1,\mathrm{CST}_{\hat{\tau}(q^*,s),m}}(q^*) > 0$, for any fixed
target sparsity $s \in [0, 1)$ and clip height $m > 0$, both $\chi'_1(q^*)$ and $|\chi'_1(q^*)|$
are strictly decreasing (`StrictAntiOn`) in $q^*$. -/
theorem deriv_chiOne_cst_eoc_strictAntiOn_of_pos {s m : ℝ}
    (hs : s ∈ Set.Ico 0 1) (hm : 0 < m) :
    let S := {qStar : ℝ | qStar ∈ Set.Ioi 0 ∧
      0 < deriv (chiOne (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)) qStar}
    StrictAntiOn (fun qStar ↦ deriv (chiOne (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)) qStar) S ∧
      StrictAntiOn (fun qStar ↦ |deriv (chiOne (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)) qStar|) S := by
  have hα : 0 ≤ Real.erfInv s := erfInv_nonneg_of_mem_Ico hs
  obtain ⟨hanti, habs⟩ := strictAntiOn_eoc_chiOne_deriv_of_pos hα hm
  have hcongr : ∀ q ∈ Set.Ioi (0 : ℝ),
      deriv (chiOne (cst (cstSparsityThreshold q s) m)
        (eocWeightVar (cst (cstSparsityThreshold q s) m) q)) q =
      deriv (chiOne (crelu (√(2 * q) * Real.erfInv s) m)
        (eocWeightVar (crelu (√(2 * q) * Real.erfInv s) m) q)) q := fun q hq ↦ by
    rw [deriv_chiOne_cst_eoc_eq_crelu (cstSparsityThreshold_nonneg q hs) hm hq,
      cstSparsityThreshold_def]
  refine ⟨fun q1 hq1 q2 hq2 hlt ↦ ?_, fun q1 hq1 q2 hq2 hlt ↦ ?_⟩
  · dsimp only
    have hq1' := hq1.2; rw [hcongr q1 hq1.1] at hq1'
    have hq2' := hq2.2; rw [hcongr q2 hq2.1] at hq2'
    rw [hcongr q1 hq1.1, hcongr q2 hq2.1]
    exact hanti ⟨hq1.1, hq1'⟩ ⟨hq2.1, hq2'⟩ hlt
  · dsimp only
    have hq1' := hq1.2; rw [hcongr q1 hq1.1] at hq1'
    have hq2' := hq2.2; rw [hcongr q2 hq2.1] at hq2'
    rw [hcongr q1 hq1.1, hcongr q2 hq2.1]
    exact habs ⟨hq1.1, hq1'⟩ ⟨hq2.1, hq2'⟩ hlt

/-- At high sparsity $\mathrm{erf}(1/\sqrt{2}) \le s$ ($s < 1$) and clip height $m > 0$,
$\chi'_{1,\mathrm{CST}_{\hat{\tau}(q^*,s),m}}(q^*) > 0$ for all $q^* > 0$, and both $\chi'_1(q^*)$
and $|\chi'_1(q^*)|$ are strictly decreasing (`StrictAntiOn`) on $(0, \infty)$. -/
theorem deriv_chiOne_cst_eoc_pos_and_strictAntiOn_of_highSparsity {s m : ℝ}
    (hs_low : TauCeti.Real.erf (1 / √2) ≤ s) (hs_lt : s < 1) (hm : 0 < m) :
    (∀ qStar ∈ Set.Ioi 0,
      0 < deriv (chiOne (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)) qStar) ∧
      StrictAntiOn (fun qStar ↦ deriv (chiOne (cst (cstSparsityThreshold qStar s) m)
          (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)) qStar)
        (Set.Ioi 0) ∧
      StrictAntiOn (fun qStar ↦ |deriv (chiOne (cst (cstSparsityThreshold qStar s) m)
          (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)) qStar|)
        (Set.Ioi 0) := by
  have herf_pos : 0 < TauCeti.Real.erf (1 / √2) := TauCeti.Real.erf_pos (by positivity)
  have hs_nonneg : 0 ≤ s := herf_pos.le.trans hs_low
  have herf_eq : TauCeti.Real.erf (Real.erfInv s) = s := Real.erf_erfInv ⟨by linarith, hs_lt⟩
  have hα : 1 / √2 ≤ Real.erfInv s :=
    TauCeti.Real.strictMono_erf.le_iff_le.mp (herf_eq.symm ▸ hs_low)
  have hpos : ∀ qStar ∈ Set.Ioi 0,
      0 < deriv (chiOne (cst (cstSparsityThreshold qStar s) m)
        (eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar)) qStar :=
    fun q hq ↦ by
      rw [deriv_chiOne_cst_eoc_eq_crelu (cstSparsityThreshold_nonneg q ⟨hs_nonneg, hs_lt⟩) hm hq,
        cstSparsityThreshold_def]
      exact eoc_chiOne_deriv_pos_of_inv_sqrt_two_le hα hm hq
  obtain ⟨hanti, habs⟩ := deriv_chiOne_cst_eoc_strictAntiOn_of_pos ⟨hs_nonneg, hs_lt⟩ hm
  refine ⟨hpos,
    fun q1 hq1 q2 hq2 hlt ↦ hanti ⟨hq1, hpos q1 hq1⟩ ⟨hq2, hpos q2 hq2⟩ hlt,
    fun q1 hq1 q2 hq2 hlt ↦ habs ⟨hq1, hpos q1 hq1⟩ ⟨hq2, hpos q2 hq2⟩ hlt⟩

private lemma crelu_scale {a τ m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (x : ℝ) :
    crelu (a * τ) (a * m) (a * x) = a * crelu τ m x := by
  have ham : 0 ≤ a * m := mul_nonneg ha hm
  rcases le_total x τ with hx1 | hx1
  · rw [crelu_of_le hm hx1, crelu_of_le ham (mul_le_mul_of_nonneg_left hx1 ha), mul_zero]
  · rcases le_total x (τ + m) with hx2 | hx2
    · have hx2' : a * x ≤ a * τ + a * m := by
        simpa only [mul_add] using mul_le_mul_of_nonneg_left hx2 ha
      rw [crelu_of_mem_Icc hx1 hx2, crelu_of_mem_Icc (mul_le_mul_of_nonneg_left hx1 ha) hx2',
        mul_sub]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp [crelu_of_le le_rfl le_rfl]
      · rcases eq_or_lt_of_le hx2 with rfl | hlt
        · rw [crelu_of_mem_Icc hx1 le_rfl,
            crelu_of_mem_Icc (mul_le_mul_of_nonneg_left hx1 ha) (by rw [← mul_add]), mul_sub]
        · rw [crelu_of_gt hm hlt,
            crelu_of_gt ham (by simpa only [mul_add] using mul_lt_mul_of_pos_left hlt ha_pos)]

private lemma gaussianReal_cst_eq_zero_of_Ico {q m s : ℝ} (hq : 0 < q) (hm : 0 < m)
    (hs : s ∈ Set.Ico 0 1) :
    (gaussianReal 0 1).real {z : ℝ | cst (cstSparsityThreshold q s) m (√q * z) = 0} = s := by
  have hsqrt_pos : 0 < √q := Real.sqrt_pos.mpr hq
  have hτ : 0 ≤ cstSparsityThreshold q s := cstSparsityThreshold_nonneg q hs
  set b := cstSparsityThreshold q s / √q
  have hset :
      {z : ℝ | cst (cstSparsityThreshold q s) m (√q * z) = 0} = Set.Icc (-b) b := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, cst_eq_zero_iff hτ hm]
    rw [abs_mul, abs_of_pos hsqrt_pos, mul_comm, ← le_div_iff₀ hsqrt_pos, abs_le]
  rw [hset, Measure.real_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      (fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [div_nonneg hτ hsqrt_pos.le] : -b ≤ b)]
  simp only [b, ← neg_div]
  exact intervalIntegral_gaussianPDFReal_cstSparsityThreshold hq ⟨by linarith [hs.1], hs.2⟩

/-- Exact Edge-of-Chaos scaling law (`main.tex:394, 426`) for $\mathrm{CReLU}_{\hat{\tau},m}$ at
fixed target sparsity $s \in (0, 1)$ and $m > 0$: rescaling $(q^*, m) \mapsto (c q^*, \sqrt{c}\,m)$
($c > 0$) preserves activation sparsity $s$, keeps $\sigma_{w,1}^2 > 0$ and $V'(q^*)$ invariant,
rescales $\hat{\tau}$ by $\sqrt{c}$ and $\sigma_b^2$ by $c$, and rescales both $V''(q^*)$ and
$\chi'_1(q^*)$ by $c^{-1}$. -/
theorem eoc_fixedSparsity_scaling_crelu {s m qStar c : ℝ}
    (hs : s ∈ Set.Ioo 0 1) (hm : 0 < m) (hq : 0 < qStar) (hc : 0 < c) :
    let τ₁ := creluSparsityThreshold qStar s
    let τ₂ := creluSparsityThreshold (c * qStar) s
    let φ₁ := crelu τ₁ m
    let φ₂ := crelu τ₂ (√c * m)
    let σw₁ := eocWeightVar φ₁ qStar
    let σw₂ := eocWeightVar φ₂ (c * qStar)
    let σb₁ := eocBiasVar φ₁ qStar
    let σb₂ := eocBiasVar φ₂ (c * qStar)
    (gaussianReal 0 1).real {z : ℝ | φ₁ (√qStar * z) = 0} = s ∧
      (gaussianReal 0 1).real {z : ℝ | φ₂ (√(c * qStar) * z) = 0} = s ∧
      0 < σw₁ ∧
      τ₂ = √c * τ₁ ∧
      σw₂ = σw₁ ∧
      σb₂ = c * σb₁ ∧
      deriv (varianceMap φ₂ σw₂ σb₂) (c * qStar) = deriv (varianceMap φ₁ σw₁ σb₁) qStar ∧
      deriv (deriv (varianceMap φ₂ σw₂ σb₂)) (c * qStar) =
        c⁻¹ * deriv (deriv (varianceMap φ₁ σw₁ σb₁)) qStar ∧
      deriv (chiOne φ₂ σw₂) (c * qStar) = c⁻¹ * deriv (chiOne φ₁ σw₁) qStar := by
  dsimp only
  have hcq : 0 < c * qStar := mul_pos hc hq
  have hm2_pos : 0 < √c * m := mul_pos (Real.sqrt_pos.mpr hc) hm
  have hm2 : 0 ≤ √c * m := hm2_pos.le
  have hτ : creluSparsityThreshold (c * qStar) s = √c * creluSparsityThreshold qStar s := by
    rw [creluSparsityThreshold_def, creluSparsityThreshold_def, Real.sqrt_mul hc.le, mul_assoc]
  have hsc : (√c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsqrt_cq : √(2 * (c * qStar)) = √c * √(2 * qStar) := by
    rw [show 2 * (c * qStar) = c * (2 * qStar) by ring, Real.sqrt_mul hc.le]
  have hr1 : creluSparsityThreshold (c * qStar) s / √(2 * (c * qStar)) =
      creluSparsityThreshold qStar s / √(2 * qStar) := by
    rw [hτ, hsqrt_cq, mul_div_mul_left _ _ hsc]
  have hr2 : (creluSparsityThreshold (c * qStar) s + √c * m) / √(2 * (c * qStar)) =
      (creluSparsityThreshold qStar s + m) / √(2 * qStar) := by
    rw [hτ, hsqrt_cq, ← mul_add, mul_div_mul_left _ _ hsc]
  have hsq1 : -(creluSparsityThreshold (c * qStar) s) ^ 2 / (2 * (c * qStar)) =
      -(creluSparsityThreshold qStar s) ^ 2 / (2 * qStar) := by
    rw [hτ, mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hq.ne']
  have hsq2 : -(creluSparsityThreshold (c * qStar) s + √c * m) ^ 2 / (2 * (c * qStar)) =
      -(creluSparsityThreshold qStar s + m) ^ 2 / (2 * qStar) := by
    rw [hτ, ← mul_add, mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hq.ne']
  have hσw₁_pos : 0 < eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar := by
    rw [eocWeightVar_def]
    exact inv_pos.mpr (diagJacobianMoment_crelu_pos le_rfl hq hm)
  have hμ : diagJacobianMoment (crelu (creluSparsityThreshold (c * qStar) s) (√c * m))
      (c * qStar) 1 =
      diagJacobianMoment (crelu (creluSparsityThreshold qStar s) m) qStar 1 := by
    rw [diagJacobianMoment_crelu_eq le_rfl hcq hm2, diagJacobianMoment_crelu_eq le_rfl hq hm.le,
      hr1, hr2]
  have hσw : eocWeightVar (crelu (creluSparsityThreshold (c * qStar) s) (√c * m)) (c * qStar) =
      eocWeightVar (crelu (creluSparsityThreshold qStar s) m) qStar := by
    rw [eocWeightVar_def, eocWeightVar_def, hμ]
  have hint : (∫ z : ℝ, (crelu (creluSparsityThreshold (c * qStar) s) (√c * m)
        (√(c * qStar) * z)) ^ 2 * gaussianPDFReal 0 1 z) =
      c * ∫ z : ℝ, (crelu (creluSparsityThreshold qStar s) m (√qStar * z)) ^ 2 *
        gaussianPDFReal 0 1 z := by
    have hpt : (fun z : ℝ ↦ (crelu (creluSparsityThreshold (c * qStar) s) (√c * m)
        (√(c * qStar) * z)) ^ 2 * gaussianPDFReal 0 1 z) =
        fun z ↦ c * ((crelu (creluSparsityThreshold qStar s) m (√qStar * z)) ^ 2 *
          gaussianPDFReal 0 1 z) := by
      ext z
      rw [hτ, Real.sqrt_mul hc.le, mul_assoc, crelu_scale (Real.sqrt_nonneg c) hm.le, mul_pow,
        Real.sq_sqrt hc.le, mul_assoc]
    rw [hpt, MeasureTheory.integral_const_mul]
  have hσb : eocBiasVar (crelu (creluSparsityThreshold (c * qStar) s) (√c * m)) (c * qStar) =
      c * eocBiasVar (crelu (creluSparsityThreshold qStar s) m) qStar := by
    rw [eocBiasVar_def, eocBiasVar_def, hσw, hint]; ring
  have hm_den : √c * m / √(2 * Real.pi * (c * qStar)) = m / √(2 * Real.pi * qStar) := by
    rw [show 2 * Real.pi * (c * qStar) = c * (2 * Real.pi * qStar) by ring,
      Real.sqrt_mul hc.le, mul_div_mul_left _ _ hsc]
  have hcc : (c * √c) ^ 2 = c ^ 3 := by rw [mul_pow, Real.sq_sqrt hc.le]; ring
  have hsqrt8 : √(8 * Real.pi * (c * qStar) ^ 3) = c * √c * √(8 * Real.pi * qStar ^ 3) := by
    rw [show 8 * Real.pi * (c * qStar) ^ 3 = (c * √c) ^ 2 * (8 * Real.pi * qStar ^ 3) by
        rw [hcc]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine ⟨gaussianReal_crelu_eq_zero hq hm hs, gaussianReal_crelu_eq_zero hcq hm2_pos hs,
    hσw₁_pos, hτ, hσw, hσb, ?_, ?_, ?_⟩
  · rw [deriv_varianceMap_crelu hcq hm2, deriv_varianceMap_crelu hq hm.le,
      hσw, hr1, hr2, hm_den, hsq2]
  · rw [deriv_deriv_varianceMap_crelu hcq hm2, deriv_deriv_varianceMap_crelu hq hm.le, hσw,
      hsq1, hsq2, hτ, hsqrt8]
    have hq2 : (√c * (creluSparsityThreshold qStar s + m)) ^ 2 / (c * qStar) =
        (creluSparsityThreshold qStar s + m) ^ 2 / qStar := by
      rw [mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hq.ne']
    rw [← mul_add (√c) _ m, hq2]
    have hden : √(8 * Real.pi * qStar ^ 3) ≠ 0 := by positivity
    field_simp [hc.ne', hsc, hden]
  · rw [deriv_chiOne_crelu hcq hm2, deriv_chiOne_crelu hq hm.le, hσw, hsq1, hsq2, hτ, hsqrt8]
    rw [← mul_add (√c) _ m]
    have hden : √(8 * Real.pi * qStar ^ 3) ≠ 0 := by positivity
    field_simp [hc.ne', hsc, hden]

/-- Exact Edge-of-Chaos scaling law (`main.tex:394, 426`) for $\mathrm{CST}_{\hat{\tau},m}$ at
fixed target sparsity $s \in [0, 1)$ and $m > 0$: rescaling $(q^*, m) \mapsto (c q^*, \sqrt{c}\,m)$
($c > 0$) preserves activation sparsity $s$, keeps $\sigma_{w,1}^2 > 0$ and $V'(q^*)$ invariant,
rescales $\hat{\tau}$ by $\sqrt{c}$ and $\sigma_b^2$ by $c$, and rescales both $V''(q^*)$ and
$\chi'_1(q^*)$ by $c^{-1}$. -/
theorem eoc_fixedSparsity_scaling_cst {s m qStar c : ℝ}
    (hs : s ∈ Set.Ico 0 1) (hm : 0 < m) (hq : 0 < qStar) (hc : 0 < c) :
    let τ₁ := cstSparsityThreshold qStar s
    let τ₂ := cstSparsityThreshold (c * qStar) s
    let φ₁ := cst τ₁ m
    let φ₂ := cst τ₂ (√c * m)
    let σw₁ := eocWeightVar φ₁ qStar
    let σw₂ := eocWeightVar φ₂ (c * qStar)
    let σb₁ := eocBiasVar φ₁ qStar
    let σb₂ := eocBiasVar φ₂ (c * qStar)
    (gaussianReal 0 1).real {z : ℝ | φ₁ (√qStar * z) = 0} = s ∧
      (gaussianReal 0 1).real {z : ℝ | φ₂ (√(c * qStar) * z) = 0} = s ∧
      0 < σw₁ ∧
      τ₂ = √c * τ₁ ∧
      σw₂ = σw₁ ∧
      σb₂ = c * σb₁ ∧
      deriv (varianceMap φ₂ σw₂ σb₂) (c * qStar) = deriv (varianceMap φ₁ σw₁ σb₁) qStar ∧
      deriv (deriv (varianceMap φ₂ σw₂ σb₂)) (c * qStar) =
        c⁻¹ * deriv (deriv (varianceMap φ₁ σw₁ σb₁)) qStar ∧
      deriv (chiOne φ₂ σw₂) (c * qStar) = c⁻¹ * deriv (chiOne φ₁ σw₁) qStar := by
  dsimp only
  have hcq : 0 < c * qStar := mul_pos hc hq
  have hm2_pos : 0 < √c * m := mul_pos (Real.sqrt_pos.mpr hc) hm
  have hm2 : 0 ≤ √c * m := hm2_pos.le
  have hτ₁ : 0 ≤ cstSparsityThreshold qStar s := cstSparsityThreshold_nonneg qStar hs
  have hτ₂ : 0 ≤ cstSparsityThreshold (c * qStar) s := cstSparsityThreshold_nonneg (c * qStar) hs
  have hτ : cstSparsityThreshold (c * qStar) s = √c * cstSparsityThreshold qStar s := by
    rw [cstSparsityThreshold_def, cstSparsityThreshold_def,
      show 2 * (c * qStar) = c * (2 * qStar) by ring, Real.sqrt_mul hc.le, mul_assoc]
  have hsc : (√c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hsqrt_cq : √(2 * (c * qStar)) = √c * √(2 * qStar) := by
    rw [show 2 * (c * qStar) = c * (2 * qStar) by ring, Real.sqrt_mul hc.le]
  have hr1 : cstSparsityThreshold (c * qStar) s / √(2 * (c * qStar)) =
      cstSparsityThreshold qStar s / √(2 * qStar) := by
    rw [hτ, hsqrt_cq, mul_div_mul_left _ _ hsc]
  have hr2 : (cstSparsityThreshold (c * qStar) s + √c * m) / √(2 * (c * qStar)) =
      (cstSparsityThreshold qStar s + m) / √(2 * qStar) := by
    rw [hτ, hsqrt_cq, ← mul_add, mul_div_mul_left _ _ hsc]
  have hsq1 : -(cstSparsityThreshold (c * qStar) s) ^ 2 / (2 * (c * qStar)) =
      -(cstSparsityThreshold qStar s) ^ 2 / (2 * qStar) := by
    rw [hτ, mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hq.ne']
  have hsq2 : -(cstSparsityThreshold (c * qStar) s + √c * m) ^ 2 / (2 * (c * qStar)) =
      -(cstSparsityThreshold qStar s + m) ^ 2 / (2 * qStar) := by
    rw [hτ, ← mul_add, mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hq.ne']
  have hμ₁_pos : 0 < diagJacobianMoment (cst (cstSparsityThreshold qStar s) m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq le_rfl hτ₁ hm.le hq]
    linarith [diagJacobianMoment_crelu_pos (τ := cstSparsityThreshold qStar s) (k := 1)
      le_rfl hq hm]
  have hσw₁_pos : 0 < eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar := by
    rw [eocWeightVar_def]
    exact inv_pos.mpr hμ₁_pos
  have hσw_crelu : eocWeightVar (crelu (cstSparsityThreshold (c * qStar) s) (√c * m))
      (c * qStar) =
      eocWeightVar (crelu (cstSparsityThreshold qStar s) m) qStar := by
    rw [eocWeightVar_def, eocWeightVar_def, diagJacobianMoment_crelu_eq le_rfl hcq hm2,
      diagJacobianMoment_crelu_eq le_rfl hq hm.le, hr1, hr2]
  have hσw : eocWeightVar (cst (cstSparsityThreshold (c * qStar) s) (√c * m)) (c * qStar) =
      eocWeightVar (cst (cstSparsityThreshold qStar s) m) qStar := by
    rw [eocWeightVar_cst_eq hτ₂ hm2 hcq, eocWeightVar_cst_eq hτ₁ hm.le hq, hσw_crelu]
  have hint_crelu : (∫ z : ℝ, (crelu (cstSparsityThreshold (c * qStar) s) (√c * m)
        (√(c * qStar) * z)) ^ 2 * gaussianPDFReal 0 1 z) =
      c * ∫ z : ℝ, (crelu (cstSparsityThreshold qStar s) m (√qStar * z)) ^ 2 *
        gaussianPDFReal 0 1 z := by
    have hpt : (fun z : ℝ ↦ (crelu (cstSparsityThreshold (c * qStar) s) (√c * m)
        (√(c * qStar) * z)) ^ 2 * gaussianPDFReal 0 1 z) =
        fun z ↦ c * ((crelu (cstSparsityThreshold qStar s) m (√qStar * z)) ^ 2 *
          gaussianPDFReal 0 1 z) := by
      ext z
      rw [hτ, Real.sqrt_mul hc.le, mul_assoc, crelu_scale (Real.sqrt_nonneg c) hm.le, mul_pow,
        Real.sq_sqrt hc.le, mul_assoc]
    rw [hpt, MeasureTheory.integral_const_mul]
  have hσb : eocBiasVar (cst (cstSparsityThreshold (c * qStar) s) (√c * m)) (c * qStar) =
      c * eocBiasVar (cst (cstSparsityThreshold qStar s) m) qStar := by
    rw [eocBiasVar_cst_eq hτ₂ hm2 hcq, eocBiasVar_cst_eq hτ₁ hm.le hq,
      eocBiasVar_def, eocBiasVar_def, hσw_crelu, hint_crelu]
    ring
  have hm_den : √c * m / √(2 * Real.pi * (c * qStar)) = m / √(2 * Real.pi * qStar) := by
    rw [show 2 * Real.pi * (c * qStar) = c * (2 * Real.pi * qStar) by ring,
      Real.sqrt_mul hc.le, mul_div_mul_left _ _ hsc]
  have hcc : (c * √c) ^ 2 = c ^ 3 := by rw [mul_pow, Real.sq_sqrt hc.le]; ring
  have hsqrt8 : √(8 * Real.pi * (c * qStar) ^ 3) = c * √c * √(8 * Real.pi * qStar ^ 3) := by
    rw [show 8 * Real.pi * (c * qStar) ^ 3 = (c * √c) ^ 2 * (8 * Real.pi * qStar ^ 3) by
        rw [hcc]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine ⟨gaussianReal_cst_eq_zero_of_Ico hq hm hs,
    gaussianReal_cst_eq_zero_of_Ico hcq hm2_pos hs, hσw₁_pos, hτ, hσw, hσb, ?_, ?_, ?_⟩
  · rw [deriv_varianceMap_cst hτ₂ hm2, deriv_varianceMap_cst hτ₁ hm.le,
      deriv_varianceMap_crelu hcq hm2, deriv_varianceMap_crelu hq hm.le,
      hσw, hr1, hr2, hm_den, hsq2]
  · rw [deriv_deriv_varianceMap_cst hτ₂ hm2, deriv_deriv_varianceMap_cst hτ₁ hm.le,
      deriv_deriv_varianceMap_crelu hcq hm2, deriv_deriv_varianceMap_crelu hq hm.le,
      hσw, hsq1, hsq2, hτ, hsqrt8]
    have hq2 : (√c * (cstSparsityThreshold qStar s + m)) ^ 2 / (c * qStar) =
        (cstSparsityThreshold qStar s + m) ^ 2 / qStar := by
      rw [mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hq.ne']
    rw [← mul_add (√c) _ m, hq2]
    have hden : √(8 * Real.pi * qStar ^ 3) ≠ 0 := by positivity
    field_simp [hc.ne', hsc, hden]
  · rw [deriv_chiOne_cst hτ₂ hm2 hcq, deriv_chiOne_cst hτ₁ hm.le hq,
      deriv_chiOne_crelu hcq hm2, deriv_chiOne_crelu hq hm.le, hσw, hsq1, hsq2, hτ, hsqrt8]
    rw [← mul_add (√c) _ m]
    have hden : √(8 * Real.pi * qStar ^ 3) ≠ 0 := by positivity
    field_simp [hc.ne', hsc, hden]

/-! ### Dead-zone Jacobian-moment and $J J^T$ spectral-variance specializations -/

/-- At Edge-of-Chaos weight variance for $\mathrm{CReLU}_{\tau,m}$ ($n \ne 0$, $\tau \ge 0$,
$m > 0$, $q^* > 0$), the expected normalized trace $\mathbb{E}[\frac{1}{n}\mathrm{tr}(J_L J_L^T)]$
equals $1$ for every depth $L$. -/
theorem integral_normalizedTrace_inputOutputJacobian_crelu_eoc {τ m qStar : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hm : 0 < m) (hq : 0 < qStar) (L : ℕ) :
    (∫ z : Fin L → Fin n → ℝ,
      (∫ W : Fin L → Fin n × Fin n → ℝ,
        ((1 : ℝ) / (n : ℝ)) *
          Matrix.trace
            (inputOutputJacobian (crelu τ m) L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)) *
              (inputOutputJacobian (crelu τ m) L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)))ᵀ)
        ∂Measure.pi (fun _ : Fin L ↦
          Measure.pi (fun _ : Fin n × Fin n ↦
            gaussianReal 0 (Real.toNNReal (eocWeightVar (crelu τ m) qStar / n)))))
      ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))) = 1 :=
  integral_normalizedTrace_inputOutputJacobian_eoc hn
    (diagJacobianMoment_crelu_pos le_rfl hq hm) L

/-- At Edge-of-Chaos weight variance for $\mathrm{CST}_{\tau,m}$ ($n \ne 0$, $\tau \ge 0$,
$m > 0$, $q^* > 0$), the expected normalized trace $\mathbb{E}[\frac{1}{n}\mathrm{tr}(J_L J_L^T)]$
equals $1$ for every depth $L$. -/
theorem integral_normalizedTrace_inputOutputJacobian_cst_eoc {τ m qStar : ℝ} {n : ℕ}
    (hn : n ≠ 0) (hτ : 0 ≤ τ) (hm : 0 < m) (hq : 0 < qStar) (L : ℕ) :
    (∫ z : Fin L → Fin n → ℝ,
      (∫ W : Fin L → Fin n × Fin n → ℝ,
        ((1 : ℝ) / (n : ℝ)) *
          Matrix.trace
            (inputOutputJacobian (cst τ m) L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)) *
              (inputOutputJacobian (cst τ m) L (fun ℓ i ↦ √qStar * z ℓ i)
                (fun ℓ ↦ Matrix.of fun a b ↦ W ℓ (a, b)))ᵀ)
        ∂Measure.pi (fun _ : Fin L ↦
          Measure.pi (fun _ : Fin n × Fin n ↦
            gaussianReal 0 (Real.toNNReal (eocWeightVar (cst τ m) qStar / n)))))
      ∂Measure.pi (fun _ : Fin L ↦ Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1))) = 1 := by
  have hμ1 : 0 < diagJacobianMoment (cst τ m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq le_rfl hτ hm.le hq]
    linarith [diagJacobianMoment_crelu_pos (τ := τ) (k := 1) le_rfl hq hm]
  exact integral_normalizedTrace_inputOutputJacobian_eoc hn hμ1 L

/-- Specialization of `one_lt_diagJacobianMoment_ratio_of_deadZone` to $\mathrm{CReLU}_{\tau,m}$
for $\tau > 0$, $m > 0$, and $q^* > 0$, together with the exact identification
$\mu_2 / \mu_1^2 = \mathrm{eocWeightVar}\;(\mathrm{crelu}\;\tau\;m)\;q^*$. -/
theorem one_lt_diagJacobianMoment_ratio_crelu {τ m qStar : ℝ}
    (hτ : 0 < τ) (hm : 0 < m) (hq : 0 < qStar) :
    diagJacobianMoment (crelu τ m) qStar 2 / (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 =
      eocWeightVar (crelu τ m) qStar ∧
    1 / (1 - TauCeti.Real.erf (τ / √(2 * qStar))) ≤
      diagJacobianMoment (crelu τ m) qStar 2 / (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 ∧
    1 < diagJacobianMoment (crelu τ m) qStar 2 / (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 := by
  have hμ1_pos := diagJacobianMoment_crelu_pos (τ := τ) (k := 1) le_rfl hq hm
  have heq12 : diagJacobianMoment (crelu τ m) qStar 2 = diagJacobianMoment (crelu τ m) qStar 1 := by
    rw [diagJacobianMoment_crelu_eq (by omega) hq hm.le,
      diagJacobianMoment_crelu_eq le_rfl hq hm.le]
  have hratio : diagJacobianMoment (crelu τ m) qStar 2 /
      (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 = eocWeightVar (crelu τ m) qStar := by
    rw [heq12, eocWeightVar_def, sq, div_mul_eq_div_div, div_self hμ1_pos.ne', one_div]
  have hint2 : Integrable (fun z ↦ (deriv (crelu τ m) (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z) :=
    integrable_deriv_crelu_pow_mul_gaussianPDFReal (k := 2) (by omega) hq hm.le
  exact ⟨hratio, one_lt_diagJacobianMoment_ratio_of_deadZone hq hτ
    (fun _ hy ↦ crelu_eq_zero_of_abs_le hm.le hy) hμ1_pos.ne' hint2⟩

/-- Specialization of `one_lt_diagJacobianMoment_ratio_of_deadZone` to $\mathrm{CST}_{\tau,m}$
for $\tau > 0$, $m > 0$, and $q^* > 0$, together with the exact identification
$\mu_2 / \mu_1^2 = \mathrm{eocWeightVar}\;(\mathrm{cst}\;\tau\;m)\;q^*$. -/
theorem one_lt_diagJacobianMoment_ratio_cst {τ m qStar : ℝ}
    (hτ : 0 < τ) (hm : 0 < m) (hq : 0 < qStar) :
    diagJacobianMoment (cst τ m) qStar 2 / (diagJacobianMoment (cst τ m) qStar 1) ^ 2 =
      eocWeightVar (cst τ m) qStar ∧
    1 / (1 - TauCeti.Real.erf (τ / √(2 * qStar))) ≤
      diagJacobianMoment (cst τ m) qStar 2 / (diagJacobianMoment (cst τ m) qStar 1) ^ 2 ∧
    1 < diagJacobianMoment (cst τ m) qStar 2 / (diagJacobianMoment (cst τ m) qStar 1) ^ 2 := by
  have hμ1_crelu := diagJacobianMoment_crelu_pos (τ := τ) (k := 1) le_rfl hq hm
  have hμ1_pos : 0 < diagJacobianMoment (cst τ m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq le_rfl hτ.le hm.le hq]; linarith
  have hμ2_pos : 0 < diagJacobianMoment (cst τ m) qStar 2 := by
    rw [diagJacobianMoment_cst_eq (by omega) hτ.le hm.le hq]
    linarith [diagJacobianMoment_crelu_pos (τ := τ) (k := 2) (by omega) hq hm]
  have heq12 : diagJacobianMoment (cst τ m) qStar 2 = diagJacobianMoment (cst τ m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq (by omega) hτ.le hm.le hq,
      diagJacobianMoment_cst_eq le_rfl hτ.le hm.le hq,
      diagJacobianMoment_crelu_eq (by omega) hq hm.le,
      diagJacobianMoment_crelu_eq le_rfl hq hm.le]
  have hratio : diagJacobianMoment (cst τ m) qStar 2 /
      (diagJacobianMoment (cst τ m) qStar 1) ^ 2 = eocWeightVar (cst τ m) qStar := by
    rw [heq12, eocWeightVar_def, sq, div_mul_eq_div_div, div_self hμ1_pos.ne', one_div]
  have hint2 : Integrable (fun z ↦ (deriv (cst τ m) (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z) := by
    by_contra hni
    exact hμ2_pos.ne' (by simpa [diagJacobianMoment_def] using integral_undef hni)
  exact ⟨hratio, one_lt_diagJacobianMoment_ratio_of_deadZone hq hτ
    (fun _ hy ↦ cst_eq_zero_of_abs_le hτ.le hm.le hy) hμ1_pos.ne' hint2⟩

/-- Tight fixed-sparsity strict bound $\mu_2 / \mu_1^2 > (1 - s)^{-1}$ for
$\mathrm{CReLU}_{\hat{\tau}(q^*,s),m}$ ($s \in (0, 1)$, $m > 0$, $q^* > 0$), together with
$\mu_2 / \mu_1^2 = \mathrm{eocWeightVar}\;(\mathrm{crelu}\;\hat{\tau}\;m)\;q^*$. -/
theorem one_div_one_sub_lt_diagJacobianMoment_ratio_crelu {s m qStar : ℝ}
    (hs : s ∈ Set.Ioo 0 1) (hm : 0 < m) (hq : 0 < qStar) :
    let τ := creluSparsityThreshold qStar s
    diagJacobianMoment (crelu τ m) qStar 2 / (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 =
      eocWeightVar (crelu τ m) qStar ∧
    1 / (1 - s) <
      diagJacobianMoment (crelu τ m) qStar 2 / (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 := by
  dsimp only
  set τ := creluSparsityThreshold qStar s
  have hμ1_pos : 0 < diagJacobianMoment (crelu τ m) qStar 1 :=
    diagJacobianMoment_crelu_pos le_rfl hq hm
  have heq12 : diagJacobianMoment (crelu τ m) qStar 2 = diagJacobianMoment (crelu τ m) qStar 1 := by
    rw [diagJacobianMoment_crelu_eq (by omega) hq hm.le,
      diagJacobianMoment_crelu_eq le_rfl hq hm.le]
  have hratio : diagJacobianMoment (crelu τ m) qStar 2 /
      (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 = eocWeightVar (crelu τ m) qStar := by
    rw [heq12, eocWeightVar_def, sq, div_mul_eq_div_div, div_self hμ1_pos.ne', one_div]
  have h2q : √(2 * qStar) ≠ 0 := by positivity
  have herf_tau : TauCeti.Real.erf (τ / √(2 * qStar)) = 2 * s - 1 := by
    rw [show τ = creluSparsityThreshold qStar s from rfl,
      creluSparsityThreshold_eq_erfInv hq.le hs, mul_div_cancel_left₀ _ h2q,
      Real.erf_erfInv ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have hμ1_lt : diagJacobianMoment (crelu τ m) qStar 1 < 1 - s := by
    rw [diagJacobianMoment_crelu_eq le_rfl hq hm.le, herf_tau]
    linarith [TauCeti.Real.erf_lt_one ((τ + m) / √(2 * qStar))]
  have hlt : 1 / (1 - s) < 1 / diagJacobianMoment (crelu τ m) qStar 1 :=
    div_lt_div_of_pos_left zero_lt_one hμ1_pos hμ1_lt
  refine ⟨hratio, ?_⟩
  rwa [heq12, sq, div_mul_eq_div_div, div_self hμ1_pos.ne']

/-- Tight fixed-sparsity strict bound $\mu_2 / \mu_1^2 > (1 - s)^{-1}$ for
$\mathrm{CST}_{\hat{\tau}(q^*,s),m}$ ($s \in [0, 1)$, $m > 0$, $q^* > 0$), together with
$\mu_2 / \mu_1^2 = \mathrm{eocWeightVar}\;(\mathrm{cst}\;\hat{\tau}\;m)\;q^*$. -/
theorem one_div_one_sub_lt_diagJacobianMoment_ratio_cst {s m qStar : ℝ}
    (hs : s ∈ Set.Ico 0 1) (hm : 0 < m) (hq : 0 < qStar) :
    let τ := cstSparsityThreshold qStar s
    diagJacobianMoment (cst τ m) qStar 2 / (diagJacobianMoment (cst τ m) qStar 1) ^ 2 =
      eocWeightVar (cst τ m) qStar ∧
    1 / (1 - s) <
      diagJacobianMoment (cst τ m) qStar 2 / (diagJacobianMoment (cst τ m) qStar 1) ^ 2 := by
  dsimp only
  set τ := cstSparsityThreshold qStar s
  have hτ : 0 ≤ τ := cstSparsityThreshold_nonneg qStar hs
  have hμ1_pos : 0 < diagJacobianMoment (cst τ m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq le_rfl hτ hm.le hq]
    linarith [diagJacobianMoment_crelu_pos (τ := τ) (k := 1) le_rfl hq hm]
  have heq12 : diagJacobianMoment (cst τ m) qStar 2 = diagJacobianMoment (cst τ m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq (by omega) hτ hm.le hq,
      diagJacobianMoment_cst_eq le_rfl hτ hm.le hq,
      diagJacobianMoment_crelu_eq (by omega) hq hm.le,
      diagJacobianMoment_crelu_eq le_rfl hq hm.le]
  have hratio : diagJacobianMoment (cst τ m) qStar 2 /
      (diagJacobianMoment (cst τ m) qStar 1) ^ 2 = eocWeightVar (cst τ m) qStar := by
    rw [heq12, eocWeightVar_def, sq, div_mul_eq_div_div, div_self hμ1_pos.ne', one_div]
  have herf_tau : TauCeti.Real.erf (τ / √(2 * qStar)) = s :=
    erf_cstSparsityThreshold hq ⟨by linarith [hs.1], hs.2⟩
  have hμ1_lt : diagJacobianMoment (cst τ m) qStar 1 < 1 - s := by
    rw [diagJacobianMoment_cst_eq le_rfl hτ hm.le hq,
      diagJacobianMoment_crelu_eq le_rfl hq hm.le, herf_tau]
    linarith [TauCeti.Real.erf_lt_one ((τ + m) / √(2 * qStar))]
  have hlt : 1 / (1 - s) < 1 / diagJacobianMoment (cst τ m) qStar 1 :=
    div_lt_div_of_pos_left zero_lt_one hμ1_pos hμ1_lt
  refine ⟨hratio, ?_⟩
  rwa [heq12, sq, div_mul_eq_div_div, div_self hμ1_pos.ne']

/-- Strict positivity and strict linear depth growth of the Edge-of-Chaos asymptotic $J J^T$
spectral variance $L (\mu_2 / \mu_1^2 - 1 - s_1)$ for $\mathrm{CReLU}_{\tau,m}$ ($\tau > 0$,
$m > 0$, $q^* > 0$, $s_1 \le 0$). -/
theorem crelu_spectralVariance_pos_and_strictMono {τ m qStar s1 : ℝ}
    (hτ : 0 < τ) (hm : 0 < m) (hq : 0 < qStar) (hs1 : s1 ≤ 0) :
    (∀ L : ℕ, 0 < L →
      0 < (L : ℝ) * (diagJacobianMoment (crelu τ m) qStar 2 /
        (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 - 1 - s1)) ∧
    StrictMono (fun L : ℕ ↦ (L : ℝ) * (diagJacobianMoment (crelu τ m) qStar 2 /
      (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 - 1 - s1)) ∧
    Tendsto (fun L : ℕ ↦ (L : ℝ) * (diagJacobianMoment (crelu τ m) qStar 2 /
      (diagJacobianMoment (crelu τ m) qStar 1) ^ 2 - 1 - s1)) atTop atTop :=
  deadZone_spectralVariance_pos_and_strictMono hq hτ
    (fun _ hy ↦ crelu_eq_zero_of_abs_le hm.le hy)
    (diagJacobianMoment_crelu_pos le_rfl hq hm).ne'
    (integrable_deriv_crelu_pow_mul_gaussianPDFReal (k := 2) (by omega) hq hm.le) hs1

/-- Strict positivity and strict linear depth growth of the Edge-of-Chaos asymptotic $J J^T$
spectral variance $L (\mu_2 / \mu_1^2 - 1 - s_1)$ for $\mathrm{CST}_{\tau,m}$ ($\tau > 0$,
$m > 0$, $q^* > 0$, $s_1 \le 0$). -/
theorem cst_spectralVariance_pos_and_strictMono {τ m qStar s1 : ℝ}
    (hτ : 0 < τ) (hm : 0 < m) (hq : 0 < qStar) (hs1 : s1 ≤ 0) :
    (∀ L : ℕ, 0 < L →
      0 < (L : ℝ) * (diagJacobianMoment (cst τ m) qStar 2 /
        (diagJacobianMoment (cst τ m) qStar 1) ^ 2 - 1 - s1)) ∧
    StrictMono (fun L : ℕ ↦ (L : ℝ) * (diagJacobianMoment (cst τ m) qStar 2 /
      (diagJacobianMoment (cst τ m) qStar 1) ^ 2 - 1 - s1)) ∧
    Tendsto (fun L : ℕ ↦ (L : ℝ) * (diagJacobianMoment (cst τ m) qStar 2 /
      (diagJacobianMoment (cst τ m) qStar 1) ^ 2 - 1 - s1)) atTop atTop := by
  have hμ1_pos : 0 < diagJacobianMoment (cst τ m) qStar 1 := by
    rw [diagJacobianMoment_cst_eq le_rfl hτ.le hm.le hq]
    linarith [diagJacobianMoment_crelu_pos (τ := τ) (k := 1) le_rfl hq hm]
  have hμ2_pos : 0 < diagJacobianMoment (cst τ m) qStar 2 := by
    rw [diagJacobianMoment_cst_eq (by omega) hτ.le hm.le hq]
    linarith [diagJacobianMoment_crelu_pos (τ := τ) (k := 2) (by omega) hq hm]
  have hint2 : Integrable (fun z ↦ (deriv (cst τ m) (√qStar * z)) ^ 4 * gaussianPDFReal 0 1 z) := by
    by_contra hni
    exact hμ2_pos.ne' (by simpa [diagJacobianMoment_def] using integral_undef hni)
  exact deadZone_spectralVariance_pos_and_strictMono hq hτ
    (fun _ hy ↦ cst_eq_zero_of_abs_le hτ.le hm.le hy) hμ1_pos.ne' hint2 hs1

end Papers.arxiv_2602_05779

end

end
