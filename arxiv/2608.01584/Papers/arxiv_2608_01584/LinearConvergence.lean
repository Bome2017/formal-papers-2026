module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Convergence and Stability Analysis of a Generalized Proximal Point Algorithm and
   Its Inexact Version", arXiv:2608.01584, https://arxiv.org/abs/2608.01584v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01584.AdaptiveMonotonicity

/-!
# Linear Convergence of the Generalized Proximal Point Algorithm

This module formalizes Section 3 of `arXiv:2608.01584` (*Convergence and Stability
Analysis of a Generalized Proximal Point Algorithm and Its Inexact Version* by Ba Khiet Le, Boris
S. Mordukhovich, and Michel A. Théra) on canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_01584.tendsto_norm_v_sub_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.mem_zeroSet_of_weakSeqClusterPt_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.tendsto_infDist_zeroSet_of_isRContinuousAt_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.exists_isGPPASeq_and_convergence`:
  asymptotic regularity $\|v(x_{k+1}) - v(x_k)\| \to 0$, weak cluster-point optimality under a
  strongly-weakly sequentially closed graph, convergence $d(x_k, \mathrm{zer}(F)) \to 0$ under
  $R$-continuity of $F^{-1}$ at $0$, and existence from any initial state $x_0$ in the
  pair-monotone setting.
- `Papers.arxiv_2608_01584.gppaContractionFactor`:
  the contraction factor $q(\gamma, \varepsilon) = 1 / \sqrt{1 + 2 \gamma \varepsilon}$ governing
  linear convergence under $\varepsilon$-adaptive strong monotonicity.
- `Papers.arxiv_2608_01584.inner_v_sub_le_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.one_add_two_mul_norm_v_sub_sq_le_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.norm_v_sub_zeroSet_sq_le_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.norm_v_step_sq_le_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.norm_v_sub_zeroSet_le_geom_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.norm_v_step_le_geom_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.tendsto_norm_v_sub_zeroSet_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.tendsto_norm_v_step_of_isAdaptivelyStronglyMonotoneWith`:
  one-step inner-product and polarization inequalities, squared contraction estimates, and
  iterated geometric decay of $\|v(x_k) - v(x^*)\|$ and $\|v(x_{k+1}) - v(x_k)\|$.
- `Papers.arxiv_2608_01584.infDist_zeroSet_le_of_isGloballyRContinuousAtWith`,
  `Papers.arxiv_2608_01584.eventually_infDist_zeroSet_le_of_isRLipschitzAt`,
  `Papers.arxiv_2608_01584.linear_convergence_of_isRLipschitzAt_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.exists_isGPPASeq_and_linear_convergence`:
  $R$-linear convergence of $d(x_k, \mathrm{zer}(F))$ under $R$-Lipschitz continuity of $F^{-1}$
  at $0$.
- `Papers.arxiv_2608_01584.linear_convergence_of_isCompactlyRLipschitzAt_of_isGPPASeq`,
  `Papers.arxiv_2608_01584.linear_convergence_euclideanSpace_of_isCompactlyRLipschitzAt`:
  replacement of $R$-Lipschitz continuity by compact $R$-Lipschitz continuity of $F^{-1}$ at $0$
  for bounded iterates in proper spaces and $\mathbb{R}^n$.
- `Papers.arxiv_2608_01584.planarOscillatingGPPASeq_witness`:
  intended-domain non-vacuity witness on $\mathbb{R}^2$ with a non-bijective projection kernel, an
  infinite zero line, and a bounded non-convergent oscillating **(GPPA)** trajectory whose
  distance to $\mathrm{zer}(F)$ converges linearly to $0$.

## Source correspondence

Anchored to `Inexact_GPPA.tex` (`arXiv:2608.01584`, Section 3
`\label{s3}`, `L574–748`):
- First theorem of Section 3 (`L578–604`): `norm_v_sub_sq_add_sq_le_of_isGPPASeq`,
  `antitone_norm_v_sub_of_isGPPASeq`, `summable_norm_v_sub_sq_of_isGPPASeq`,
  `tendsto_norm_v_sub_of_isGPPASeq`, `mem_zeroSet_of_weakSeqClusterPt_of_isGPPASeq`,
  `tendsto_infDist_zeroSet_of_isRContinuousAt_of_isGPPASeq`,
  `exists_isGPPASeq_and_convergence`.
- Linear convergence theorem `\label{lin}` (`L608–743`) and equation `\label{chagp}` (`L645`):
  `gppaContractionFactor`, `inner_v_sub_le_of_isGPPASeq`,
  `two_mul_one_add_norm_v_sub_sq_le_of_isGPPASeq`,
  `one_add_two_mul_norm_v_sub_sq_le_of_isGPPASeq`,
  `norm_v_sub_zeroSet_sq_le_of_isGPPASeq`, `norm_v_step_sq_le_of_isGPPASeq`,
  `norm_v_sub_zeroSet_le_geom_of_isGPPASeq`, `norm_v_step_le_geom_of_isGPPASeq`,
  `tendsto_norm_v_sub_zeroSet_of_isGPPASeq`,
  `tendsto_norm_v_step_of_isAdaptivelyStronglyMonotoneWith`,
  `infDist_zeroSet_le_of_isGloballyRContinuousAtWith`,
  `eventually_infDist_zeroSet_le_of_isRLipschitzAt`,
  `linear_convergence_of_isRLipschitzAt_of_isGPPASeq`,
  `exists_isGPPASeq_and_linear_convergence`.
- Concluding remark of Section 3 (`L745–747`):
  `linear_convergence_of_isCompactlyRLipschitzAt_of_isGPPASeq`,
  `linear_convergence_euclideanSpace_of_isCompactlyRLipschitzAt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_01584

open Bornology Filter Metric MonotoneOperator Set Topology
open PaperLib.MonotoneOperator hiding mem_setWarpedResolvent_iff_sub
  isSeqWeakToStrongClosed_of_isMaximalMonotone
  injective_of_isSetPairStronglyMonotone
open scoped InnerProductSpace

/-! ### Convergence of (GPPA) in the Pair-Monotone Case -/

section MonotoneConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fejér-type inequality along a **(GPPA)** sequence in the pair-monotone setting:
$\|v(x_{k+1}) - v(x^*)\|^2 + \|v(x_{k+1}) - v(x_k)\|^2 \le \|v(x_k) - v(x^*)\|^2$ for every
$x^* \in \mathrm{zer}(F)$. -/
theorem norm_v_sub_sq_add_sq_le_of_isGPPASeq {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ) (hx : IsGPPASeq F v γ x)
    {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    ‖v (x (k + 1)) - v xStar‖ ^ 2 + ‖v (x (k + 1)) - v (x k)‖ ^ 2 ≤
      ‖v (x k) - v xStar‖ ^ 2 :=
  norm_v_sub_sq_add_sq_le_of_gppa hF hγ (isGPPASeq_iff.mp hx) hxStar k

/-- Along a **(GPPA)** sequence for a pair-monotone pair $(F, v)$, the residual norms
$k \mapsto \|v(x_k) - v(x^*)\|$ are antitone for every $x^* \in \mathrm{zer}(F)$. -/
theorem antitone_norm_v_sub_of_isGPPASeq {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ) (hx : IsGPPASeq F v γ x)
    {xStar : H} (hxStar : xStar ∈ zeroSet F) :
    Antitone (fun k : ℕ ↦ ‖v (x k) - v xStar‖) :=
  antitone_norm_v_sub_of_gppa hF hγ (isGPPASeq_iff.mp hx) hxStar

/-- Square-summability $\sum_{k=0}^\infty \|v(x_{k+1}) - v(x_k)\|^2 < \infty$ along **(GPPA)**
when $(F, v)$ is pair monotone and $\mathrm{zer}(F) \neq \varnothing$. -/
theorem summable_norm_v_sub_sq_of_isGPPASeq {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ) (hzer : (zeroSet F).Nonempty)
    (hx : IsGPPASeq F v γ x) :
    Summable (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖ ^ 2) :=
  summable_norm_v_succ_sub_sq_of_gppa hF hγ (isGPPASeq_iff.mp hx) hzer

/-- Asymptotic regularity of **(GPPA)** in the pair-monotone case: if $(F, v)$ is pair monotone,
$\gamma > 0$, and $\mathrm{zer}(F) \neq \varnothing$, then $\|v(x_{k+1}) - v(x_k)\| \to 0$ as
$k \to \infty$. -/
theorem tendsto_norm_v_sub_of_isGPPASeq {F : H → Set H} {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ) (hzer : (zeroSet F).Nonempty)
    (hx : IsGPPASeq F v γ x) :
    Tendsto (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_v_succ_sub_zero_of_gppa hF hγ (isGPPASeq_iff.mp hx) hzer

/-- Weak cluster-point optimality for **(GPPA)** in the pair-monotone case: if $(F, v)$ is pair
monotone, $\gamma > 0$, $\mathrm{zer}(F) \neq \varnothing$, and $F$ has a strongly-weakly
sequentially closed graph, then every weak sequential cluster point $\bar{x}$ of $(x_k)$ belongs
to $\mathrm{zer}(F)$. -/
theorem mem_zeroSet_of_weakSeqClusterPt_of_isGPPASeq {F : H → Set H} {v : H → H} {γ : ℝ}
    {x : ℕ → H} (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ) (hzer : (zeroSet F).Nonempty)
    (hx : IsGPPASeq F v γ x) (hclosed : IsSeqWeakToStrongClosed F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : H}
    (hwk : Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j))) atTop (𝓝 (toWeakSpace ℝ H xBar))) :
    xBar ∈ zeroSet F :=
  mem_zeroSet_of_tendsto_toWeakSpace_of_gppa hF hzer hclosed hγ (isGPPASeq_iff.mp hx) hφ hwk

private lemma tendsto_neg_inv_smul_v_sub {v : H → H} {γ : ℝ} {x : ℕ → H}
    (hstep : Tendsto (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ -(γ⁻¹ • (v (x (k + 1)) - v (x k)))) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hmul : Tendsto (fun k : ℕ ↦ ‖γ⁻¹‖ * ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0) := by
    simpa using hstep.const_mul ‖γ⁻¹‖
  exact hmul.congr fun k ↦ by rw [norm_neg, norm_smul]

/-- Distance convergence $d(x_k, \mathrm{zer}(F)) \to 0$ along **(GPPA)** in the pair-monotone
case when $F^{-1}$ is $R$-continuous at $0$. -/
theorem tendsto_infDist_zeroSet_of_isRContinuousAt_of_isGPPASeq {F : H → Set H} {v : H → H}
    {γ : ℝ} {x : ℕ → H} (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hzer : (zeroSet F).Nonempty) (hx : IsGPPASeq F v γ x) (hR : IsRContinuousAt (opInv F) 0) :
    Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (zeroSet F)) atTop (𝓝 0) := by
  have hstep := tendsto_norm_v_sub_of_isGPPASeq hF hγ hzer hx
  have hu := tendsto_neg_inv_smul_v_sub (γ := γ) hstep
  have hshift : Tendsto (fun k : ℕ ↦ Metric.infDist (x (k + 1)) (zeroSet F)) atTop (𝓝 0) :=
    hR.tendsto_infDist_zero hu (fun k ↦ hx.mem_opInv_neg_inv_smul hγ.ne' k)
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Complete pair-monotone convergence theorem for **(GPPA)**: if $\mathrm{zer}(F) \neq
\varnothing$, $(F, v)$ is pair monotone, and
$\mathrm{ran}(v) \subseteq \mathrm{ran}(\gamma F + v)$ for $\gamma > 0$, then from any initial
state $x_0 \in H$ there exists a **(GPPA)** sequence satisfying asymptotic regularity, weak
cluster-point optimality, and distance convergence under $R$-continuity of $F^{-1}$ at $0$. -/
theorem exists_isGPPASeq_and_convergence {F : H → Set H} {v : H → H} {γ : ℝ}
    (hzer : (zeroSet F).Nonempty) (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hran : Set.range v ⊆ operatorRange (opAdd (opSmul γ F) (ofFun v))) (x₀ : H) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ IsGPPASeq F v γ x ∧
      Tendsto (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0) ∧
      (IsSeqWeakToStrongClosed F →
        ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ xBar : H,
          Tendsto (fun j ↦ toWeakSpace ℝ H (x (φ j))) atTop (𝓝 (toWeakSpace ℝ H xBar)) →
          xBar ∈ zeroSet F) ∧
      (IsRContinuousAt (opInv F) 0 →
        Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (zeroSet F)) atTop (𝓝 0)) := by
  obtain ⟨x, hx0, hx⟩ := exists_isGPPASeq_of_range_subset hran x₀
  exact ⟨x, hx0, hx,
    tendsto_norm_v_sub_of_isGPPASeq hF hγ hzer hx,
    fun hclosed _ hφ _ hwk ↦
      mem_zeroSet_of_weakSeqClusterPt_of_isGPPASeq hF hγ hzer hx hclosed hφ hwk,
    fun hR ↦ tendsto_infDist_zeroSet_of_isRContinuousAt_of_isGPPASeq hF hγ hzer hx hR⟩

end MonotoneConvergence

/-! ### Contraction Factor and Adaptive Strong Monotonicity Estimates -/

section ContractionAndEstimates

/-- Geometric contraction factor $q(\gamma, \varepsilon) = 1 / \sqrt{1 + 2 \gamma \varepsilon}$
governing **(GPPA)** under $\varepsilon$-adaptive strong monotonicity with stepsize $\gamma$. -/
noncomputable def gppaContractionFactor (γ ε : ℝ) : ℝ :=
  1 / √(1 + 2 * γ * ε)

/-- Definitional unfolding of `gppaContractionFactor`. -/
theorem gppaContractionFactor_def (γ ε : ℝ) :
    gppaContractionFactor γ ε = 1 / √(1 + 2 * γ * ε) := by
  rfl

/-- Square of `gppaContractionFactor` for $\gamma \ge 0$ and $\varepsilon \ge 0$. -/
theorem gppaContractionFactor_sq {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    gppaContractionFactor γ ε ^ 2 = 1 / (1 + 2 * γ * ε) := by
  rw [gppaContractionFactor_def, div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- `gppaContractionFactor γ ε` is strictly positive whenever $\gamma \ge 0$ and
$\varepsilon \ge 0$. -/
theorem gppaContractionFactor_pos {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    0 < gppaContractionFactor γ ε := by
  rw [gppaContractionFactor_def]
  have hpos : 0 < 1 + 2 * γ * ε := by positivity
  exact div_pos zero_lt_one (Real.sqrt_pos_of_pos hpos)

/-- `gppaContractionFactor γ ε ≤ 1` whenever $\gamma \ge 0$ and $\varepsilon \ge 0$. -/
theorem gppaContractionFactor_le_one {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    gppaContractionFactor γ ε ≤ 1 := by
  rw [gppaContractionFactor_def]
  have hge : 1 ≤ √(1 + 2 * γ * ε) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact div_le_one_of_le₀ hge (by positivity)

/-- Strict contraction `gppaContractionFactor γ ε < 1` when $\gamma > 0$ and $\varepsilon > 0$. -/
theorem gppaContractionFactor_lt_one {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    gppaContractionFactor γ ε < 1 := by
  rw [gppaContractionFactor_def]
  have hgt : 1 < √(1 + 2 * γ * ε) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  exact (div_lt_one (lt_trans zero_lt_one hgt)).mpr hgt

/-- Powers of `gppaContractionFactor γ ε` converge to $0$ when $\gamma > 0$ and
$\varepsilon > 0$. -/
theorem tendsto_gppaContractionFactor_pow {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ gppaContractionFactor γ ε ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (gppaContractionFactor_pos hγ.le hε.le).le
    (gppaContractionFactor_lt_one hγ hε)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-product step along **(GPPA)** under $\varepsilon$-adaptive strong monotonicity:
$\langle v(x_{k+1}) - v(x_k), v(x_{k+1}) - v(x^*) \rangle \le
-\gamma \varepsilon \|v(x_{k+1}) - v(x^*)\|^2$ for every $x^* \in \mathrm{zer}(F)$. -/
theorem inner_v_sub_le_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H} {x : ℕ → H}
    (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ) (hx : IsGPPASeq F v γ x)
    {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    ⟪v (x (k + 1)) - v (x k), v (x (k + 1)) - v xStar⟫_ℝ ≤
      -(γ * ε) * ‖v (x (k + 1)) - v xStar‖ ^ 2 := by
  obtain ⟨a, ha, heq⟩ := mem_opSmul_iff.mp (hx.sub_mem_neg_smul k)
  have h0 : (0 : H) ∈ F xStar := mem_zeroSet_iff.mp hxStar
  have hmon := isAdaptivelyStronglyMonotoneWith_iff.mp hadap ha h0
  rw [sub_zero] at hmon
  have hmul := mul_le_mul_of_nonneg_left hmon hγ
  rw [← heq, real_inner_smul_left]
  linarith

/-- Polarization-expanded inequality along **(GPPA)**:
$2 (1 + \gamma \varepsilon) \|v(x_{k+1}) - v(x^*)\|^2 \le
\|v(x_{k+1}) - v(x^*)\|^2 + \|v(x_k) - v(x^*)\|^2 - \|v(x_{k+1}) - v(x_k)\|^2$. -/
theorem two_mul_one_add_norm_v_sub_sq_le_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H}
    {x : ℕ → H} (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    2 * (1 + γ * ε) * ‖v (x (k + 1)) - v xStar‖ ^ 2 ≤
      ‖v (x (k + 1)) - v xStar‖ ^ 2 + ‖v (x k) - v xStar‖ ^ 2 -
        ‖v (x (k + 1)) - v (x k)‖ ^ 2 := by
  have hinner := inner_v_sub_le_of_isGPPASeq hadap hγ hx hxStar k
  set u : H := v (x (k + 1)) - v xStar
  set w : H := v (x k) - v xStar
  have huw : v (x (k + 1)) - v (x k) = u - w := (sub_sub_sub_cancel_right _ _ _).symm
  have hsub : ⟪v (x (k + 1)) - v (x k), u⟫_ℝ = ‖u‖ ^ 2 - ⟪w, u⟫_ℝ := by
    rw [huw, inner_sub_left, real_inner_self_eq_norm_sq]
  have hpol : ‖v (x (k + 1)) - v (x k)‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪w, u⟫_ℝ + ‖w‖ ^ 2 := by
    rw [huw, norm_sub_sq_real, real_inner_comm]
  linarith

/-- Combined contraction-descent inequality along **(GPPA)** under $\varepsilon$-adaptive strong
monotonicity:
$(1 + 2 \gamma \varepsilon) \|v(x_{k+1}) - v(x^*)\|^2 \le
\|v(x_k) - v(x^*)\|^2 - \|v(x_{k+1}) - v(x_k)\|^2$. -/
theorem one_add_two_mul_norm_v_sub_sq_le_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H}
    {x : ℕ → H} (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    (1 + 2 * γ * ε) * ‖v (x (k + 1)) - v xStar‖ ^ 2 ≤
      ‖v (x k) - v xStar‖ ^ 2 - ‖v (x (k + 1)) - v (x k)‖ ^ 2 := by
  linarith [two_mul_one_add_norm_v_sub_sq_le_of_isGPPASeq hadap hγ hx hxStar k]

/-- First squared estimate under $\varepsilon$-adaptive strong monotonicity:
$\|v(x_{k+1}) - v(x^*)\|^2 \le \frac{1}{1 + 2 \gamma \varepsilon} \|v(x_k) - v(x^*)\|^2$ for every
$x^* \in \mathrm{zer}(F)$. -/
theorem norm_v_sub_zeroSet_sq_le_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H} {x : ℕ → H}
    (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    ‖v (x (k + 1)) - v xStar‖ ^ 2 ≤
      1 / (1 + 2 * γ * ε) * ‖v (x k) - v xStar‖ ^ 2 := by
  have hcomb := one_add_two_mul_norm_v_sub_sq_le_of_isGPPASeq hadap hγ hx hxStar k
  have hstep_nn : 0 ≤ ‖v (x (k + 1)) - v (x k)‖ ^ 2 := sq_nonneg _
  have hden : 0 < 1 + 2 * γ * ε := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀' hden]
  linarith

/-- Second squared estimate under $\varepsilon$-adaptive strong monotonicity:
$\|v(x_{k+1}) - v(x_k)\|^2 \le \|v(x_k) - v(x^*)\|^2 -
(1 + 2 \gamma \varepsilon) \|v(x_{k+1}) - v(x^*)\|^2$ for every $x^* \in \mathrm{zer}(F)$. -/
theorem norm_v_step_sq_le_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H} {x : ℕ → H}
    (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    ‖v (x (k + 1)) - v (x k)‖ ^ 2 ≤
      ‖v (x k) - v xStar‖ ^ 2 - (1 + 2 * γ * ε) * ‖v (x (k + 1)) - v xStar‖ ^ 2 := by
  linarith [one_add_two_mul_norm_v_sub_sq_le_of_isGPPASeq hadap hγ hx hxStar k]

private lemma nonneg_le_of_sq_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  rw [← abs_of_nonneg ha, ← abs_of_nonneg hb]
  exact sq_le_sq.mp h

/-- One-step norm contraction $\|v(x_{k+1}) - v(x^*)\| \le
q(\gamma, \varepsilon) \|v(x_k) - v(x^*)\|$ along **(GPPA)**. -/
theorem norm_v_sub_zeroSet_le_mul_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H}
    {x : ℕ → H} (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    ‖v (x (k + 1)) - v xStar‖ ≤ gppaContractionFactor γ ε * ‖v (x k) - v xStar‖ := by
  have hsq := norm_v_sub_zeroSet_sq_le_of_isGPPASeq hadap hγ hε hx hxStar k
  rw [← gppaContractionFactor_sq hγ hε, ← mul_pow] at hsq
  exact nonneg_le_of_sq_le_sq (norm_nonneg _)
    (mul_nonneg (gppaContractionFactor_pos hγ hε).le (norm_nonneg _)) hsq

/-- Iterated geometric decay $\|v(x_k) - v(x^*)\| \le
q(\gamma, \varepsilon)^k \|v(x_0) - v(x^*)\|$ along **(GPPA)**. -/
theorem norm_v_sub_zeroSet_le_geom_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H}
    {x : ℕ → H} (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    ‖v (x k) - v xStar‖ ≤ gppaContractionFactor γ ε ^ k * ‖v (x 0) - v xStar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖v (x (k + 1)) - v xStar‖
        ≤ gppaContractionFactor γ ε * ‖v (x k) - v xStar‖ :=
          norm_v_sub_zeroSet_le_mul_of_isGPPASeq hadap hγ hε hx hxStar k
      _ ≤ gppaContractionFactor γ ε * (gppaContractionFactor γ ε ^ k * ‖v (x 0) - v xStar‖) :=
          mul_le_mul_of_nonneg_left ih (gppaContractionFactor_pos hγ hε).le
      _ = gppaContractionFactor γ ε ^ (k + 1) * ‖v (x 0) - v xStar‖ := by
          rw [← mul_assoc, ← pow_succ']

/-- Iterated geometric decay of step residuals $\|v(x_{k+1}) - v(x_k)\| \le
q(\gamma, \varepsilon)^k \|v(x_0) - v(x^*)\|$ along **(GPPA)**. -/
theorem norm_v_step_le_geom_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H} {x : ℕ → H}
    (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) (k : ℕ) :
    ‖v (x (k + 1)) - v (x k)‖ ≤ gppaContractionFactor γ ε ^ k * ‖v (x 0) - v xStar‖ := by
  have hsq := norm_v_step_sq_le_of_isGPPASeq hadap hγ hx hxStar k
  have hnonneg : 0 ≤ (1 + 2 * γ * ε) * ‖v (x (k + 1)) - v xStar‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hle : ‖v (x (k + 1)) - v (x k)‖ ≤ ‖v (x k) - v xStar‖ :=
    nonneg_le_of_sq_le_sq (norm_nonneg _) (norm_nonneg _) (by linarith)
  exact hle.trans (norm_v_sub_zeroSet_le_geom_of_isGPPASeq hadap hγ hε hx hxStar k)

/-- Linear convergence $\|v(x_k) - v(x^*)\| \to 0$ when $\gamma > 0$ and $\varepsilon > 0$. -/
theorem tendsto_norm_v_sub_zeroSet_of_isGPPASeq {ε γ : ℝ} {F : H → Set H} {v : H → H}
    {x : ℕ → H} (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 < γ) (hε : 0 < ε)
    (hx : IsGPPASeq F v γ x) {xStar : H} (hxStar : xStar ∈ zeroSet F) :
    Tendsto (fun k : ℕ ↦ ‖v (x k) - v xStar‖) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k : ℕ ↦ gppaContractionFactor γ ε ^ k * ‖v (x 0) - v xStar‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_gppaContractionFactor_pow hγ hε).mul_const ‖v (x 0) - v xStar‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun k ↦
      norm_v_sub_zeroSet_le_geom_of_isGPPASeq hadap hγ.le hε.le hx hxStar k)

/-- Step-residual convergence $\|v(x_{k+1}) - v(x_k)\| \to 0$ under $\varepsilon$-adaptive strong
monotonicity when $\gamma > 0$, $\varepsilon > 0$, and $\mathrm{zer}(F) \neq \varnothing$. -/
theorem tendsto_norm_v_step_of_isAdaptivelyStronglyMonotoneWith {ε γ : ℝ} {F : H → Set H}
    {v : H → H} {x : ℕ → H} (hadap : IsAdaptivelyStronglyMonotoneWith ε F v) (hγ : 0 < γ)
    (hε : 0 < ε) (hzer : (zeroSet F).Nonempty) (hx : IsGPPASeq F v γ x) :
    Tendsto (fun k : ℕ ↦ ‖v (x (k + 1)) - v (x k)‖) atTop (𝓝 0) :=
  tendsto_norm_v_sub_of_isGPPASeq (hadap.isSetPairMonotone hε.le) hγ hzer hx

end ContractionAndEstimates

/-! ### Linear Convergence of Distance to the Zero Set and Compact R-Lipschitz Variant -/

section DistanceLinearConvergence

private lemma exists_nonneg_le_geom_of_eventually {d : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (hev : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ k : ℕ in atTop, d (k + 1) ≤ C₁ * q ^ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, d k ≤ C * q ^ k := by
  obtain ⟨C₁, hC₁, hevK⟩ := hev
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hevK
  let S : Finset ℕ := Finset.range (K₀ + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K₀)⟩
  let C : ℝ := max (C₁ / q) (S.sup' hSne fun k ↦ d k / q ^ k)
  have hC_nn : 0 ≤ C := le_trans (div_nonneg hC₁ hq.le) (le_max_left _ _)
  refine ⟨C, hC_nn, fun k ↦ ?_⟩
  by_cases hk : k < K₀ + 1
  · have hkS : k ∈ S := Finset.mem_range.mpr hk
    have hsup : d k / q ^ k ≤ C :=
      le_trans (Finset.le_sup' (fun m ↦ d m / q ^ m) hkS) (le_max_right _ _)
    exact (div_le_iff₀ (pow_pos hq k)).mp hsup
  · have hk_ge : K₀ ≤ k - 1 := by omega
    have hk_succ : k - 1 + 1 = k := by omega
    have hstep := hK₀ (k - 1) hk_ge
    rw [hk_succ] at hstep
    have htail : d k ≤ C₁ / q * q ^ k := by
      calc d k ≤ C₁ * q ^ (k - 1) := hstep
        _ = C₁ / q * (q * q ^ (k - 1)) := by field_simp [hq.ne']
        _ = C₁ / q * q ^ k := by rw [← pow_succ', hk_succ]
    exact htail.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hq k).le)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_neg_inv_smul_sub_zero {γ : ℝ} (hγ : 0 < γ) (w : H) :
    ‖-(γ⁻¹ • w) - 0‖ = γ⁻¹ * ‖w‖ := by
  rw [sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]

/-- Global-radius distance estimate along **(GPPA)**: if $F^{-1}$ satisfies
`IsGloballyRContinuousAtWith (opInv F) 0 (fun r ↦ L * r)` and $\gamma > 0$, then
$d(x_{k+1}, \mathrm{zer}(F)) \le \frac{L}{\gamma} \|v(x_{k+1}) - v(x_k)\|$ for all
$k \in \mathbb{N}$. -/
theorem infDist_zeroSet_le_of_isGloballyRContinuousAtWith {L γ : ℝ} {F : H → Set H} {v : H → H}
    {x : ℕ → H} (hγ : 0 < γ) (hx : IsGPPASeq F v γ x)
    (hR : IsGloballyRContinuousAtWith (opInv F) 0 (fun r ↦ L * r)) (k : ℕ) :
    Metric.infDist (x (k + 1)) (zeroSet F) ≤ L / γ * ‖v (x (k + 1)) - v (x k)‖ := by
  have hle := hR.infDist_le (hx.mem_opInv_neg_inv_smul hγ.ne' k)
  rw [norm_neg_inv_smul_sub_zero hγ, ← mul_assoc, ← div_eq_mul_inv] at hle
  exact hle

/-- Eventual distance estimate along **(GPPA)**: if $(F, v)$ is pair monotone,
$\mathrm{zer}(F) \neq \varnothing$, $\gamma > 0$, and $F^{-1}$ is $R$-Lipschitz continuous at $0$
with modulus $L$, then eventually
$d(x_{k+1}, \mathrm{zer}(F)) \le \frac{L}{\gamma} \|v(x_{k+1}) - v(x_k)\|$. -/
theorem eventually_infDist_zeroSet_le_of_isRLipschitzAt {L γ : ℝ} {F : H → Set H}
    {v : H → H} {x : ℕ → H} (hF : IsSetPairMonotone F (ofFun v)) (hγ : 0 < γ)
    (hzer : (zeroSet F).Nonempty) (hx : IsGPPASeq F v γ x)
    (hRLip : IsRLipschitzAt (opInv F) 0 L) :
    ∀ᶠ k : ℕ in atTop,
      Metric.infDist (x (k + 1)) (zeroSet F) ≤ L / γ * ‖v (x (k + 1)) - v (x k)‖ := by
  obtain ⟨_, σ, hR⟩ := isRLipschitzAt_iff.mp hRLip
  have hu := tendsto_neg_inv_smul_v_sub (γ := γ) (tendsto_norm_v_sub_of_isGPPASeq hF hγ hzer hx)
  filter_upwards [hu.eventually (Metric.closedBall_mem_nhds 0 hR.2.1)] with k hk
  have hle := hR.infDist_le (by simpa [Metric.mem_closedBall, dist_eq_norm] using hk)
    (hx.mem_opInv_neg_inv_smul hγ.ne' k)
  rw [norm_neg_inv_smul_sub_zero hγ, ← mul_assoc, ← div_eq_mul_inv] at hle
  exact hle

/-- Global $R$-linear convergence of $d(x_k, \mathrm{zer}(F))$ along **(GPPA)** under
$\varepsilon$-adaptive strong monotonicity and $R$-Lipschitz continuity of $F^{-1}$ at $0$. -/
theorem linear_convergence_of_isRLipschitzAt_of_isGPPASeq {ε γ L : ℝ} {F : H → Set H} {v : H → H}
    {x : ℕ → H} (hzer : (zeroSet F).Nonempty) (hadap : IsAdaptivelyStronglyMonotoneWith ε F v)
    (hε : 0 < ε) (hγ : 0 < γ) (hx : IsGPPASeq F v γ x) (hRLip : IsRLipschitzAt (opInv F) 0 L) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, Metric.infDist (x k) (zeroSet F) ≤ C * gppaContractionFactor γ ε ^ k) ∧
      Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (zeroSet F)) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hzer
  have hL : 0 < L := (isRLipschitzAt_iff.mp hRLip).1
  have hev := eventually_infDist_zeroSet_le_of_isRLipschitzAt
    (hadap.isSetPairMonotone hε.le) hγ ⟨xStar, hxStar⟩ hx hRLip
  let C₁ : ℝ := L / γ * ‖v (x 0) - v xStar‖
  have hC₁ : 0 ≤ C₁ := mul_nonneg (div_nonneg hL.le hγ.le) (norm_nonneg _)
  have hev_geom : ∀ᶠ k : ℕ in atTop,
      Metric.infDist (x (k + 1)) (zeroSet F) ≤ C₁ * gppaContractionFactor γ ε ^ k := by
    filter_upwards [hev] with k hk
    have hgeom := norm_v_step_le_geom_of_isGPPASeq hadap hγ.le hε.le hx hxStar k
    calc Metric.infDist (x (k + 1)) (zeroSet F)
        ≤ L / γ * ‖v (x (k + 1)) - v (x k)‖ := hk
      _ ≤ L / γ * (gppaContractionFactor γ ε ^ k * ‖v (x 0) - v xStar‖) :=
          mul_le_mul_of_nonneg_left hgeom (div_nonneg hL.le hγ.le)
      _ = C₁ * gppaContractionFactor γ ε ^ k := by dsimp [C₁]; ring
  obtain ⟨C, hC, hbound⟩ := exists_nonneg_le_geom_of_eventually
    (d := fun k ↦ Metric.infDist (x k) (zeroSet F))
    (gppaContractionFactor_pos hγ.le hε.le) ⟨C₁, hC₁, hev_geom⟩
  refine ⟨⟨C, hC, hbound⟩, ?_⟩
  have hupper : Tendsto (fun k : ℕ ↦ C * gppaContractionFactor γ ε ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_gppaContractionFactor_pow hγ hε).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (Filter.Eventually.of_forall hbound)

/-- Complete existence and linear convergence theorem for **(GPPA)** under $\varepsilon$-adaptive
strong monotonicity and $\mathrm{ran}(v) \subseteq \mathrm{ran}(\gamma F + v)$. -/
theorem exists_isGPPASeq_and_linear_convergence {ε γ : ℝ} {F : H → Set H} {v : H → H}
    (hzer : (zeroSet F).Nonempty) (hadap : IsAdaptivelyStronglyMonotoneWith ε F v)
    (hε : 0 < ε) (hγ : 0 < γ)
    (hran : Set.range v ⊆ operatorRange (opAdd (opSmul γ F) (ofFun v))) (x₀ : H) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ IsGPPASeq F v γ x ∧
      (∀ xStar ∈ zeroSet F, ∀ k : ℕ,
        ‖v (x (k + 1)) - v xStar‖ ^ 2 ≤ 1 / (1 + 2 * γ * ε) * ‖v (x k) - v xStar‖ ^ 2 ∧
        ‖v (x (k + 1)) - v (x k)‖ ^ 2 ≤
          ‖v (x k) - v xStar‖ ^ 2 - (1 + 2 * γ * ε) * ‖v (x (k + 1)) - v xStar‖ ^ 2) ∧
      ((∃ L : ℝ, IsRLipschitzAt (opInv F) 0 L) →
        (∃ C : ℝ, 0 ≤ C ∧
          ∀ k : ℕ, Metric.infDist (x k) (zeroSet F) ≤ C * gppaContractionFactor γ ε ^ k) ∧
          Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (zeroSet F)) atTop (𝓝 0)) := by
  obtain ⟨x, hx0, hx⟩ := exists_isGPPASeq_of_range_subset hran x₀
  exact ⟨x, hx0, hx,
    fun _ hxStar k ↦
      ⟨norm_v_sub_zeroSet_sq_le_of_isGPPASeq hadap hγ.le hε.le hx hxStar k,
       norm_v_step_sq_le_of_isGPPASeq hadap hγ.le hx hxStar k⟩,
    fun ⟨_, hRLip⟩ ↦ linear_convergence_of_isRLipschitzAt_of_isGPPASeq hzer hadap hε hγ hx hRLip⟩

/-- Compact $R$-Lipschitz linear convergence on a proper space: if $(x_k)$ is bounded and $F^{-1}$
is compactly $R$-Lipschitz continuous at $0$, then $d(x_k, \mathrm{zer}(F)) \to 0$ with linear
rate $q(\gamma, \varepsilon)$. -/
theorem linear_convergence_of_isCompactlyRLipschitzAt_of_isGPPASeq [ProperSpace H]
    {ε γ L : ℝ} {F : H → Set H} {v : H → H} {x : ℕ → H}
    (hzer : (zeroSet F).Nonempty) (hadap : IsAdaptivelyStronglyMonotoneWith ε F v)
    (hε : 0 < ε) (hγ : 0 < γ) (hx : IsGPPASeq F v γ x)
    (hbdd : IsBounded (Set.range x)) (hCRLip : IsCompactlyRLipschitzAt (opInv F) 0 L) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, Metric.infDist (x k) (zeroSet F) ≤ C * gppaContractionFactor γ ε ^ k) ∧
      Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (zeroSet F)) atTop (𝓝 0) := by
  obtain ⟨xStar, hxStar⟩ := hzer
  let K : Set H := closure (Set.range x)
  have hK : IsCompact K := hbdd.isCompact_closure
  obtain ⟨hL, _, hcomp⟩ := isCompactlyRLipschitzAt_iff.mp hCRLip
  obtain ⟨σ, hσ, hbound⟩ := hcomp K hK
  have hu := tendsto_neg_inv_smul_v_sub (γ := γ)
    (tendsto_norm_v_sub_of_isGPPASeq (hadap.isSetPairMonotone hε.le) hγ ⟨xStar, hxStar⟩ hx)
  let C₁ : ℝ := L / γ * ‖v (x 0) - v xStar‖
  have hC₁ : 0 ≤ C₁ := mul_nonneg (div_nonneg hL.le hγ.le) (norm_nonneg _)
  have hev_geom : ∀ᶠ k : ℕ in atTop,
      Metric.infDist (x (k + 1)) (zeroSet F) ≤ C₁ * gppaContractionFactor γ ε ^ k := by
    filter_upwards [hu.eventually (Metric.closedBall_mem_nhds 0 hσ)] with k hk
    have hxK : x (k + 1) ∈ K := subset_closure ⟨k + 1, rfl⟩
    obtain ⟨y₀, hy₀, hle⟩ := hbound _ hk _ ⟨hx.mem_opInv_neg_inv_smul hγ.ne' k, hxK⟩
    have hdist : Metric.infDist (x (k + 1)) (zeroSet F) ≤ L / γ * ‖v (x (k + 1)) - v (x k)‖ := by
      have hy₀' : y₀ ∈ zeroSet F := mem_zeroSet_iff.mpr (mem_opInv_iff.mp hy₀)
      have hinf : Metric.infDist (x (k + 1)) (zeroSet F) ≤ ‖x (k + 1) - y₀‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x (k + 1)) hy₀'
      have hle' : ‖x (k + 1) - y₀‖ ≤ L / γ * ‖v (x (k + 1)) - v (x k)‖ := by
        rwa [norm_neg_inv_smul_sub_zero hγ, ← mul_assoc, ← div_eq_mul_inv] at hle
      exact hinf.trans hle'
    have hgeom := norm_v_step_le_geom_of_isGPPASeq hadap hγ.le hε.le hx hxStar k
    calc Metric.infDist (x (k + 1)) (zeroSet F)
        ≤ L / γ * ‖v (x (k + 1)) - v (x k)‖ := hdist
      _ ≤ L / γ * (gppaContractionFactor γ ε ^ k * ‖v (x 0) - v xStar‖) :=
          mul_le_mul_of_nonneg_left hgeom (div_nonneg hL.le hγ.le)
      _ = C₁ * gppaContractionFactor γ ε ^ k := by dsimp [C₁]; ring
  obtain ⟨C, hC, hbound⟩ := exists_nonneg_le_geom_of_eventually
    (d := fun k ↦ Metric.infDist (x k) (zeroSet F))
    (gppaContractionFactor_pos hγ.le hε.le) ⟨C₁, hC₁, hev_geom⟩
  refine ⟨⟨C, hC, hbound⟩, ?_⟩
  have hupper : Tendsto (fun k : ℕ ↦ C * gppaContractionFactor γ ε ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_gppaContractionFactor_pow hγ hε).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (Filter.Eventually.of_forall hbound)

/-- Finite-dimensional specialization on `EuclideanSpace ℝ (Fin n)`: if $(x_k)$ is bounded and
$F^{-1}$ is compactly $R$-Lipschitz continuous at $0$, then $d(x_k, \mathrm{zer}(F)) \to 0$ with
linear rate $q(\gamma, \varepsilon)$. -/
theorem linear_convergence_euclideanSpace_of_isCompactlyRLipschitzAt {n : ℕ} {ε γ L : ℝ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hzer : (zeroSet F).Nonempty) (hadap : IsAdaptivelyStronglyMonotoneWith ε F v)
    (hε : 0 < ε) (hγ : 0 < γ) (hx : IsGPPASeq F v γ x)
    (hbdd : IsBounded (Set.range x)) (hCRLip : IsCompactlyRLipschitzAt (opInv F) 0 L) :
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, Metric.infDist (x k) (zeroSet F) ≤ C * gppaContractionFactor γ ε ^ k) ∧
      Tendsto (fun k : ℕ ↦ Metric.infDist (x k) (zeroSet F)) atTop (𝓝 0) :=
  linear_convergence_of_isCompactlyRLipschitzAt_of_isGPPASeq hzer hadap hε hγ hx hbdd hCRLip

end DistanceLinearConvergence

/-! ### Intended-Domain Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- First-coordinate projection $v(x_0, x_1) = (x_0, 0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarProjKernel (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0)

/-- Definitional unfolding of `planarProjKernel`. -/
lemma planarProjKernel_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarProjKernel x = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else 0) := by
  rfl

@[simp, grind =]
lemma planarProjKernel_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarProjKernel x i = if i = 0 then x 0 else 0 := by
  rfl

/-- Oscillating **(GPPA)** sequence $x_k = (2^{-k}, (-1)^k)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarOscillatingGPPASeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) ^ k else (-1 : ℝ) ^ k)

/-- Definitional unfolding of `planarOscillatingGPPASeq`. -/
lemma planarOscillatingGPPASeq_def (k : ℕ) :
    planarOscillatingGPPASeq k =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) ^ k else (-1 : ℝ) ^ k) := by
  rfl

@[simp, grind =]
lemma planarOscillatingGPPASeq_apply (k : ℕ) (i : Fin 2) :
    planarOscillatingGPPASeq k i = if i = 0 then (1 / 2 : ℝ) ^ k else (-1 : ℝ) ^ k := by
  rfl

private lemma mem_zeroSet_planarProjKernel_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ zeroSet (ofFun planarProjKernel) ↔ x 0 = 0 := by
  rw [mem_zeroSet_iff, mem_ofFun_iff]
  constructor
  · intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h.symm
    simpa using h0
  · intro hx0
    ext i
    fin_cases i <;> simp [hx0]

private lemma infDist_planarOscillatingGPPASeq (k : ℕ) :
    Metric.infDist (planarOscillatingGPPASeq k) (zeroSet (ofFun planarProjKernel)) =
      (1 / 2 : ℝ) ^ k := by
  let z : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else (-1 : ℝ) ^ k)
  have hz : z ∈ zeroSet (ofFun planarProjKernel) := by
    rw [mem_zeroSet_planarProjKernel_iff]
    simp [z]
  have hdist_z : dist (planarOscillatingGPPASeq k) z = (1 / 2 : ℝ) ^ k := by
    rw [dist_eq_norm, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
    have hsq : ‖planarOscillatingGPPASeq k - z‖ ^ 2 = ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [z]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hz).trans_eq hdist_z
  · refine (Metric.le_infDist ⟨z, hz⟩).mpr fun y hy ↦ ?_
    have hy0 : y 0 = 0 := mem_zeroSet_planarProjKernel_iff.mp hy
    have hsq : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ ‖planarOscillatingGPPASeq k - y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, planarOscillatingGPPASeq_apply, ↓reduceIte, hy0,
        sub_zero, Real.norm_eq_abs, sq_abs, one_ne_zero]
      linarith [sq_nonneg ((-1 : ℝ) ^ k - y 1)]
    rw [dist_eq_norm]
    exact nonneg_le_of_sq_le_sq (by positivity) (norm_nonneg _) hsq

/-- Explicit intended-domain witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all
hypotheses of linear and compact-$R$-Lipschitz **(GPPA)** convergence: $v(x_0, x_1) = (x_0, 0)$ is
neither injective nor surjective, $F = \mathrm{ofFun}\,v$ has an infinite zero line, $F^{-1}$ is
$1$-$R$-Lipschitz at $0$, and the bounded iterate sequence $x_k = (2^{-k}, (-1)^k)$ starts outside
$\mathrm{zer}(F)$ and fails to converge in norm while $d(x_k, \mathrm{zer}(F)) = 2^{-k} \to 0$
linearly. -/
theorem planarOscillatingGPPASeq_witness :
    ¬ Function.Injective planarProjKernel ∧
    ¬ Function.Surjective planarProjKernel ∧
    (zeroSet (ofFun planarProjKernel)).Infinite ∧
    planarOscillatingGPPASeq 0 ∉ zeroSet (ofFun planarProjKernel) ∧
    IsAdaptivelyStronglyMonotoneWith 1 (ofFun planarProjKernel) planarProjKernel ∧
    Set.range planarProjKernel ⊆
      operatorRange (opAdd (opSmul 1 (ofFun planarProjKernel)) (ofFun planarProjKernel)) ∧
    IsGPPASeq (ofFun planarProjKernel) planarProjKernel 1 planarOscillatingGPPASeq ∧
    IsRLipschitzAt (opInv (ofFun planarProjKernel)) 0 1 ∧
    IsBounded (Set.range planarOscillatingGPPASeq) ∧
    (¬ ∃ z : EuclideanSpace ℝ (Fin 2), Tendsto planarOscillatingGPPASeq atTop (𝓝 z)) ∧
    (∀ k : ℕ, Metric.infDist (planarOscillatingGPPASeq k) (zeroSet (ofFun planarProjKernel)) =
      (1 / 2 : ℝ) ^ k) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      Metric.infDist (planarOscillatingGPPASeq k) (zeroSet (ofFun planarProjKernel)) ≤
        C * gppaContractionFactor 1 1 ^ k) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp [e₁] at h1
  have hninj : ¬ Function.Injective planarProjKernel := fun hinj ↦ he₁_ne <| hinj <| by
    ext i; fin_cases i <;> simp [e₁]
  have hnsurj : ¬ Function.Surjective planarProjKernel := fun hsurj ↦ by
    obtain ⟨z, hz⟩ := hsurj e₁
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hz
    simp [e₁] at h1
  have hinf : (zeroSet (ofFun planarProjKernel)).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℝ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else t))
      (fun s t hst ↦ ?_) (fun t ↦ ?_)
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hst
    · rw [mem_zeroSet_planarProjKernel_iff]; simp
  have hx0_not : planarOscillatingGPPASeq 0 ∉ zeroSet (ofFun planarProjKernel) := by
    rw [mem_zeroSet_planarProjKernel_iff]; simp
  have hadap : IsAdaptivelyStronglyMonotoneWith 1 (ofFun planarProjKernel) planarProjKernel :=
    isAdaptivelyStronglyMonotoneWith_iff.mpr fun x y a b ha hb ↦ by
      rw [mem_ofFun_iff] at ha hb
      subst ha; subst hb
      rw [one_mul, real_inner_self_eq_norm_sq]
  have hran : Set.range planarProjKernel ⊆
      operatorRange (opAdd (opSmul 1 (ofFun planarProjKernel)) (ofFun planarProjKernel)) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(1 / 2 : ℝ) • x, ?_⟩
    rw [opSmul_one, opAdd_ofFun, mem_ofFun_iff]
    ext i; fin_cases i <;> simp; ring
  have hgppa :
      IsGPPASeq (ofFun planarProjKernel) planarProjKernel 1 planarOscillatingGPPASeq := by
    rw [isGPPASeq_iff]
    intro k
    rw [opSmul_one, mem_setWarpedResolvent_iff]
    refine ⟨planarProjKernel (planarOscillatingGPPASeq (k + 1)), mem_ofFun_iff.mpr rfl, ?_⟩
    ext i; fin_cases i <;> simp; ring
  have hRLip : IsRLipschitzAt (opInv (ofFun planarProjKernel)) 0 1 := by
    rw [isRLipschitzAt_iff]
    refine ⟨zero_lt_one, 1, ?_⟩
    rw [isRContinuousAtWith_iff]
    have hmod := isContinuityModulus_linear (L := 1) zero_le_one
    refine ⟨⟨0, by rw [mem_opInv_iff, mem_ofFun_iff]; ext i; fin_cases i <;> simp⟩,
      zero_lt_one, hmod.monotoneOn, hmod.map_zero, hmod.tendsto_nhdsGT, fun w _ x hx ↦ ?_⟩
    rw [mem_opInv_iff, mem_ofFun_iff] at hx
    refine ⟨x - planarProjKernel x, ?_, ?_⟩
    · rw [mem_opInv_iff, mem_ofFun_iff]
      ext i; fin_cases i <;> simp
    · rw [one_mul, sub_sub_cancel, sub_zero, hx]
  have hbdd : IsBounded (Set.range planarOscillatingGPPASeq) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hneg : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hsq : ‖planarOscillatingGPPASeq k‖ ^ 2 ≤ 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Fin.isValue, planarOscillatingGPPASeq_apply, ↓reduceIte, Real.norm_eq_abs,
        sq_abs, one_ne_zero, hneg]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) k]
    exact nonneg_le_of_sq_le_sq (norm_nonneg _) (by positivity) hsq
  have hnot_conv :
      ¬ ∃ z : EuclideanSpace ℝ (Fin 2), Tendsto planarOscillatingGPPASeq atTop (𝓝 z) := by
    rintro ⟨z, hz⟩
    have hcoord : Tendsto (fun k : ℕ ↦ planarOscillatingGPPASeq k 1) atTop (𝓝 (z 1)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hz
    have heven : Tendsto (fun m : ℕ ↦ planarOscillatingGPPASeq (2 * m) 1) atTop (𝓝 (z 1)) :=
      hcoord.comp (tendsto_id.const_mul_atTop' two_pos)
    have hodd : Tendsto (fun m : ℕ ↦ planarOscillatingGPPASeq (2 * m + 1) 1) atTop (𝓝 (z 1)) :=
      (hcoord.comp (tendsto_add_atTop_nat 1)).comp (tendsto_id.const_mul_atTop' two_pos)
    have hev1 : (fun m : ℕ ↦ planarOscillatingGPPASeq (2 * m) 1) = fun _ ↦ (1 : ℝ) := by
      ext m; simp [pow_mul]
    have hod1 : (fun m : ℕ ↦ planarOscillatingGPPASeq (2 * m + 1) 1) = fun _ ↦ (-1 : ℝ) := by
      ext m; simp [pow_add, pow_mul]
    rw [hev1] at heven
    rw [hod1] at hodd
    have hz1 : z 1 = 1 := tendsto_nhds_unique heven tendsto_const_nhds
    have hz1' : z 1 = -1 := tendsto_nhds_unique hodd tendsto_const_nhds
    linarith
  have hzer : (zeroSet (ofFun planarProjKernel)).Nonempty := hinf.nonempty
  have hlin := (linear_convergence_of_isRLipschitzAt_of_isGPPASeq hzer hadap zero_lt_one
    zero_lt_one hgppa hRLip).1
  exact ⟨hninj, hnsurj, hinf, hx0_not, hadap, hran, hgppa, hRLip, hbdd, hnot_conv,
    infDist_planarOscillatingGPPASeq, hlin⟩

end NonVacuityWitness

end Papers.arxiv_2608_01584
