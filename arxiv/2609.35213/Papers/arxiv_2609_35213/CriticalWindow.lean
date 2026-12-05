module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.FirstReturnCritical
public import Papers.arxiv_2609_35213.RangeLaw

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical Window Range Mixture, Variance, and Boundary Concentration

This module completes the formalization of Theorem `thm:critical` and the critical-window
variance analysis (`\label{thm:critical}`, `\label{eq:firstcritical}`,
`\label{eq:criticalmixture}`, lines 239--278 and 964--976) from Itai Benjamini,
*Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
(`arXiv:2609.35213`), proved under standard Lean axioms.

## Main declarations

- **Bridge variance**:
  `bridgeVariance`, `bridgeVariance_def`, `bridgeVariance_nonneg`, `bridgeVariance_eq_sub_sq`.
- **Critical-window weights, mixture representation, and odds shift**:
  `one_sub_inv_one_add_exp`, `coe_mixtureMeasure_critical`, `criticalMean_eq`,
  `criticalVariance_eq`, `criticalVariance_limit_pos`, `tendsto_odds_add_even_eq_rho_pow`.
- **Critical-window limit theorems and consolidated `theorem_critical`**:
  `theorem_critical_mixture`, `theorem_critical_mean`, `theorem_critical_variance`,
  `theorem_critical_tendstoInBridgeProb_alpha`, `theorem_critical_tendstoInBridgeProb_beta`,
  `theorem_critical`.
- **Critical-window non-vacuity**:
  `critical_window_nonvacuity`.

## Source correspondence

Corresponds to Section 2 (`\label{thm:critical}`, `\label{eq:firstcritical}`,
`\label{eq:criticalmixture}`, critical mean and positive limiting variance, and fixed-step
odds scaling, lines 239--278) and Section 7 (lines 964--976) of
`R-bridges.tex` (`arXiv:2609.35213`).

-/

public section

open Filter Finset SimpleGraph MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Bridge Variance and Elementary Identities -/

section VarianceAndAlgebra

/-- Bridge variance $\mathrm{Var}_{\mathbb{P}^{\mathrm{br}}_{N,m}}(f) =
\mathbb{E}^{\mathrm{br}}_{N,m}[(f - \mathbb{E}^{\mathrm{br}}_{N,m}[f])^2]$. -/
noncomputable def bridgeVariance {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) : ℝ :=
  bridgeExpect G o m fun w ↦ (f w - bridgeExpect G o m f) ^ 2

/-- Definitional expansion of `bridgeVariance`. -/
theorem bridgeVariance_def {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) :
    bridgeVariance G o m f =
      bridgeExpect G o m fun w ↦ (f w - bridgeExpect G o m f) ^ 2 := by
  unfold bridgeVariance; rfl

/-- Nonnegativity $0 \le \mathrm{Var}_{\mathbb{P}^{\mathrm{br}}_{N,m}}(f)$. -/
theorem bridgeVariance_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) : 0 ≤ bridgeVariance G o m f := by
  rw [bridgeVariance_def, bridgeExpect_def]
  exact div_nonneg (Finset.sum_nonneg fun w _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

private lemma bridgeExpect_const_cw {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] (c : ℝ) :
    bridgeExpect G o m (fun _ ↦ c) = c := by
  have hbc : (bridgeCount G o m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (bridgeCount_pos G o m)).ne'
  rw [bridgeExpect_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← walkCount_def, ← bridgeCount_def, mul_div_cancel_left₀ _ hbc]

private lemma bridgeExpect_add_cw {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f g : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ f w + g w) = bridgeExpect G o m f + bridgeExpect G o m g := by
  rw [bridgeExpect_def, bridgeExpect_def, bridgeExpect_def, Finset.sum_add_distrib, add_div]

private lemma bridgeExpect_sub_cw {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f g : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ f w - g w) = bridgeExpect G o m f - bridgeExpect G o m g := by
  rw [bridgeExpect_def, bridgeExpect_def, bridgeExpect_def, Finset.sum_sub_distrib, sub_div]

private lemma bridgeExpect_const_mul_cw {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (m : ℕ) (c : ℝ) (f : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m (fun w ↦ c * f w) = c * bridgeExpect G o m f := by
  rw [bridgeExpect_def, bridgeExpect_def, ← Finset.mul_sum, mul_div_assoc]

/-- Variance expansion $\mathrm{Var}(f) = \mathbb{E}[f^2] - (\mathbb{E}[f])^2$. -/
theorem bridgeVariance_eq_sub_sq {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] (f : WalkOfLength G o o m → ℝ) :
    bridgeVariance G o m f = bridgeExpect G o m (fun w ↦ f w ^ 2) - bridgeExpect G o m f ^ 2 := by
  have hexp : (fun w ↦ (f w - bridgeExpect G o m f) ^ 2) =
      fun w ↦ f w ^ 2 - 2 * bridgeExpect G o m f * f w + bridgeExpect G o m f ^ 2 := by
    ext w; ring
  rw [bridgeVariance_def, hexp, bridgeExpect_add_cw, bridgeExpect_sub_cw,
    bridgeExpect_const_mul_cw, bridgeExpect_const_cw]
  ring

/-- Algebraic complement identity $1 - (1 + e^t)^{-1} = e^t / (1 + e^t)$. -/
theorem one_sub_inv_one_add_exp (t : ℝ) :
    1 - (1 + Real.exp t)⁻¹ = Real.exp t / (1 + Real.exp t) := by
  have hpos : 0 < 1 + Real.exp t := by positivity
  field_simp [hpos.ne']; ring

/-- Measure-level expansion of the two-point mixture at critical weight $(1 + e^{\gamma x})^{-1}$
into $\frac{1}{1 + e^{\gamma x}} \delta_\alpha + \frac{e^{\gamma x}}{1 + e^{\gamma x}}
\delta_\beta$. -/
theorem coe_mixtureMeasure_critical (D : ℕ) (x : ℝ) :
    (mixtureMeasure (alpha D) (beta D) ((1 + Real.exp (gamma D * x))⁻¹) : Measure ℝ) =
      ENNReal.ofReal ((1 + Real.exp (gamma D * x))⁻¹) • Measure.dirac (alpha D) +
        ENNReal.ofReal (Real.exp (gamma D * x) / (1 + Real.exp (gamma D * x))) •
          Measure.dirac (beta D) := by
  have h0 : 0 ≤ (1 + Real.exp (gamma D * x))⁻¹ := by positivity
  have h1 : (1 + Real.exp (gamma D * x))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    linarith [Real.exp_pos (gamma D * x)]
  rw [coe_mixtureMeasure_of_mem_Icc (alpha D) (beta D) h0 h1,
    one_sub_inv_one_add_exp (gamma D * x)]

/-- Algebraic expression for the critical limiting mean
$\frac{1}{1 + e^{\gamma x}} \alpha + \frac{e^{\gamma x}}{1 + e^{\gamma x}} \beta =
\frac{\alpha + \beta e^{\gamma x}}{1 + e^{\gamma x}}$. -/
theorem criticalMean_eq (D : ℕ) (x : ℝ) :
    (1 + Real.exp (gamma D * x))⁻¹ * alpha D +
        (1 - (1 + Real.exp (gamma D * x))⁻¹) * beta D =
      (alpha D + beta D * Real.exp (gamma D * x)) / (1 + Real.exp (gamma D * x)) := by
  have hpos : 0 < 1 + Real.exp (gamma D * x) := by positivity
  rw [one_sub_inv_one_add_exp (gamma D * x)]
  field_simp [hpos.ne']

/-- Algebraic expression for the critical limiting variance:
$(\theta \alpha^2 + (1 - \theta) \beta^2) - (\theta \alpha + (1 - \theta) \beta)^2 =
(\beta - \alpha)^2 \frac{e^{\gamma x}}{(1 + e^{\gamma x})^2}$ at
$\theta = (1 + e^{\gamma x})^{-1}$. -/
theorem criticalVariance_eq (D : ℕ) (x : ℝ) :
    ((1 + Real.exp (gamma D * x))⁻¹ * alpha D ^ 2 +
        (1 - (1 + Real.exp (gamma D * x))⁻¹) * beta D ^ 2) -
      ((1 + Real.exp (gamma D * x))⁻¹ * alpha D +
        (1 - (1 + Real.exp (gamma D * x))⁻¹) * beta D) ^ 2 =
      (beta D - alpha D) ^ 2 * Real.exp (gamma D * x) / (1 + Real.exp (gamma D * x)) ^ 2 := by
  have hpos : 0 < 1 + Real.exp (gamma D * x) := by positivity
  rw [one_sub_inv_one_add_exp (gamma D * x)]
  field_simp [hpos.ne']; ring

/-- Strict positivity of the limiting critical variance for every $D \ge 3$ and $x \in \mathbb{R}$.
-/
theorem criticalVariance_limit_pos {D : ℕ} (hD : 3 ≤ D) (x : ℝ) :
    0 < (beta D - alpha D) ^ 2 * Real.exp (gamma D * x) / (1 + Real.exp (gamma D * x)) ^ 2 := by
  have hdiff : 0 < beta D - alpha D := sub_pos.mpr (alpha_lt_beta hD)
  exact div_pos (mul_pos (sq_pos_of_pos hdiff) (Real.exp_pos _)) (sq_pos_of_pos (by positivity))

/-- Shifting an even sequence $m_i \to \infty$ by a fixed even step count $r$ multiplies the
odds $t_{m_i} / s_N$ asymptotically by $\rho^r$ (`R-bridges.tex`, lines 262--265). -/
theorem tendsto_odds_add_even_eq_rho_pow {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop)
    {r : ℕ} (hr : Even r) :
    Tendsto
      (fun i ↦
        (treeReturnProb D (m i + r) / stationaryWeight (G i)) /
          (treeReturnProb D (m i) / stationaryWeight (G i)))
      l (𝓝 (rho D ^ r)) := by
  have hm_half : Tendsto (fun i ↦ (m i + r) / 2) l atTop := by
    rw [tendsto_atTop] at hm_atTop ⊢
    intro b
    filter_upwards [hm_atTop (2 * b)] with i hi; omega
  have hsub := (tendsto_treeReturnProb_sub_div_treeReturnProb hD hr).comp hm_half
  have hinv : Tendsto
      (fun i ↦ (treeReturnProb D (2 * ((m i + r) / 2) - r) /
        treeReturnProb D (2 * ((m i + r) / 2)))⁻¹)
      l (𝓝 (((rho D)⁻¹ ^ r)⁻¹)) := hsub.inv₀ (pow_ne_zero r (inv_ne_zero (rho_pos hD).ne'))
  rw [inv_pow, inv_inv] at hinv
  refine hinv.congr' ?_
  filter_upwards [hm_even, hcard.eventually_ge_atTop 1] with i hm_ev hN1
  have : Nonempty (V i) := Fintype.card_pos_iff.mp hN1
  have hs_ne : stationaryWeight (G i) ≠ 0 := (stationaryWeight_pos (G i)).ne'
  obtain ⟨a, ha⟩ := hm_ev; obtain ⟨b, hb⟩ := hr
  have h2m : 2 * ((m i + r) / 2) = m i + r := by omega
  change (treeReturnProb D (2 * ((m i + r) / 2) - r) /
      treeReturnProb D (2 * ((m i + r) / 2)))⁻¹ =
    (treeReturnProb D (m i + r) / stationaryWeight (G i)) /
      (treeReturnProb D (m i) / stationaryWeight (G i))
  rw [h2m, Nat.add_sub_cancel, inv_div, div_div_div_cancel_right₀ hs_ne]

end VarianceAndAlgebra

/-! ### 2. Critical-Window Range Law, Mean, Variance, and Boundary Regimes -/

section CriticalWindowTheorems

private lemma critical_o_log_bounds {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) {m : ι → ℕ}
    (hdiv0 : Tendsto (fun i ↦ |(m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| /
      Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 (gamma D)⁻¹) ∧
      Tendsto m l atTop ∧
      (∀ᶠ i in l, (2 * gamma D)⁻¹ * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ)) ∧
      (∀ᶠ i in l, (m i : ℝ) ≤ (2 / gamma D) * Real.log (Fintype.card (V i) : ℝ)) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hγinv_pos : 0 < (gamma D)⁻¹ := inv_pos.mpr hγ_pos
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  have hdiff_div_abs :
      Tendsto (fun i ↦ |((m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) /
          Real.log (Fintype.card (V i) : ℝ)|) l (𝓝 0) := by
    refine hdiv0.congr' ?_
    filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
    rw [abs_div, abs_of_pos hLi]
  have hdiff_div :
      Tendsto (fun i ↦ ((m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) /
          Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff_div_abs)
  have hm_div : Tendsto (fun i ↦ (m i : ℝ) / Real.log (Fintype.card (V i) : ℝ)) l
      (𝓝 (gamma D)⁻¹) := by
    have hsum := hdiff_div.add (tendsto_criticalCenter_div_log hD G hcard)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hL_atTop.eventually_gt_atTop 0] with i hLi
    field_simp [hLi.ne']; ring
  have hhalf_lt : (2 * gamma D)⁻¹ < (gamma D)⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) hγ_pos]; linarith
  have hlt_two : (gamma D)⁻¹ < 2 / gamma D := by
    rw [← one_div]; field_simp [hγ_pos.ne']; norm_num
  have hm_lb : ∀ᶠ i in l, (2 * gamma D)⁻¹ * Real.log (Fintype.card (V i) : ℝ) ≤ (m i : ℝ) := by
    filter_upwards [(tendsto_order.mp hm_div).1 (2 * gamma D)⁻¹ hhalf_lt,
      hL_atTop.eventually_gt_atTop 0] with i hi hLi
    exact ((lt_div_iff₀ hLi).mp hi).le
  have hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ (2 / gamma D) * Real.log (Fintype.card (V i) : ℝ) := by
    filter_upwards [(tendsto_order.mp hm_div).2 (2 / gamma D) hlt_two,
      hL_atTop.eventually_gt_atTop 0] with i hi hLi
    exact ((div_lt_iff₀ hLi).mp hi).le
  have hm_atTop : Tendsto m l atTop := by
    have hm_real : Tendsto (fun i ↦ (m i : ℝ)) l atTop :=
      tendsto_atTop_mono' l hm_lb (hL_atTop.const_mul_atTop (by positivity))
    rw [tendsto_atTop]
    intro n
    filter_upwards [hm_real.eventually_ge_atTop (n : ℝ)] with i hi
    exact Nat.cast_le.mp hi
  exact ⟨hm_div, hm_atTop, hm_lb, hm_ub⟩

private lemma nhds_offset_div_log_zero {ι : Type*} {l : Filter ι} {D : ℕ}
    {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) {m : ι → ℕ} {x : ℝ}
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x)) :
    Tendsto (fun i ↦ |(m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| /
      Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0) := by
  have hL_atTop : Tendsto (fun i ↦ Real.log (Fintype.card (V i) : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard)
  simpa [div_eq_mul_inv] using hoff.abs.mul hL_atTop.inv_tendsto_atTop

/-- Critical-window two-point mixture limit (`\label{eq:criticalmixture}`, `R-bridges.tex`,
lines 246--251): if $m_i - m_N^* \to x \in \mathbb{R}$ along even bridge lengths, then the
normalized bridge range law converges weakly in `ProbabilityMeasure ℝ` to
$\frac{1}{1 + e^{\gamma x}} \delta_\alpha + \frac{e^{\gamma x}}{1 + e^{\gamma x}} \delta_\beta$.
-/
theorem theorem_critical_mixture {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) {x : ℝ}
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x)) :
    Tendsto (fun i ↦ rangeLaw (G i) (o i) (m i)) l
      (𝓝 (mixtureMeasure (alpha D) (beta D) ((1 + Real.exp (gamma D * x))⁻¹))) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  obtain ⟨_, hm_atTop, _, hm_ub⟩ :=
    critical_o_log_bounds hD G hcard (nhds_offset_div_log_zero G hcard hoff)
  have hwt := (tendsto_criticalWeight_of_sub_tendsto_nhds hD G hcard hm_even hoff).2.2
  exact theorem_main_part2_mixture hD hc (by positivity : 0 < 2 / gamma D) o hR hvt hgirth hcard
    hm_even hm_atTop hm_ub hwt

private lemma tendsto_moment_of_criticalWeight {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) (hm_atTop : Tendsto m l atTop)
    (hm_ub : ∀ᶠ i in l, (m i : ℝ) ≤ B * Real.log (Fintype.card (V i) : ℝ))
    {θ : ℝ} (hθ : Tendsto (fun i ↦ criticalWeight (G i) D (m i)) l (𝓝 θ)) (k : ℕ) :
    Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ k)) l
      (𝓝 (θ * alpha D ^ k + (1 - θ) * beta D ^ k)) := by
  have hmom := theorem_main_part2_moments hD hc hB o hR hvt hgirth hcard hm_even hm_atTop hm_ub k
  have hlim_θ : Tendsto (fun i ↦ criticalWeight (G i) D (m i) * alpha D ^ k +
      (1 - criticalWeight (G i) D (m i)) * beta D ^ k) l
      (𝓝 (θ * alpha D ^ k + (1 - θ) * beta D ^ k)) :=
    (hθ.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ).mul_const _)
  simpa only [zero_add, sub_add_cancel] using hmom.add hlim_θ

/-- Critical-window expectation limit (`R-bridges.tex`, lines 252--256): if
$m_i - m_N^* \to x \in \mathbb{R}$ along even bridge lengths, then
$\mathbb{E}^{\mathrm{br}}_{N,m}[W_m] \to \frac{\alpha + \beta e^{\gamma x}}{1 + e^{\gamma x}}$.
-/
theorem theorem_critical_mean {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) {x : ℝ}
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x)) :
    Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) bridgeNormalizedRange) l
      (𝓝 ((alpha D + beta D * Real.exp (gamma D * x)) / (1 + Real.exp (gamma D * x)))) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  obtain ⟨_, hm_atTop, _, hm_ub⟩ :=
    critical_o_log_bounds hD G hcard (nhds_offset_div_log_zero G hcard hoff)
  have hwt := (tendsto_criticalWeight_of_sub_tendsto_nhds hD G hcard hm_even hoff).2.2
  have hm1 := tendsto_moment_of_criticalWeight hD hc (by positivity : 0 < 2 / gamma D) o hR hvt
    hgirth hcard hm_even hm_atTop hm_ub hwt 1
  simp only [pow_one] at hm1
  rwa [criticalMean_eq D x] at hm1

/-- Critical-window variance limit (`R-bridges.tex`, lines 270--276): if
$m_i - m_N^* \to x \in \mathbb{R}$ along even bridge lengths, then
$\mathrm{Var}_{\mathbb{P}^{\mathrm{br}}_{N,m}}(W_m) \to
(\beta - \alpha)^2 \frac{e^{\gamma x}}{(1 + e^{\gamma x})^2} > 0$. -/
theorem theorem_critical_variance {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) {x : ℝ}
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x)) :
    Tendsto (fun i ↦ bridgeVariance (G i) (o i) (m i) bridgeNormalizedRange) l
      (𝓝 ((beta D - alpha D) ^ 2 * Real.exp (gamma D * x) /
        (1 + Real.exp (gamma D * x)) ^ 2)) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  obtain ⟨_, hm_atTop, _, hm_ub⟩ :=
    critical_o_log_bounds hD G hcard (nhds_offset_div_log_zero G hcard hoff)
  have hwt := (tendsto_criticalWeight_of_sub_tendsto_nhds hD G hcard hm_even hoff).2.2
  have hm1 := tendsto_moment_of_criticalWeight hD hc (by positivity : 0 < 2 / gamma D) o hR hvt
    hgirth hcard hm_even hm_atTop hm_ub hwt 1
  simp only [pow_one] at hm1
  have hm2 := tendsto_moment_of_criticalWeight hD hc (by positivity : 0 < 2 / gamma D) o hR hvt
    hgirth hcard hm_even hm_atTop hm_ub hwt 2
  have hvar := hm2.sub (hm1.pow 2)
  rw [criticalVariance_eq D x] at hvar
  refine hvar.congr' ?_
  filter_upwards [hm_even] with i hev
  have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) := by
    classical exact nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
  exact (bridgeVariance_eq_sub_sq (G i) (o i) (m i) bridgeNormalizedRange).symm

private lemma tendstoInBridgeProb_bridgeNormalizedRange_of_moments {ι : Type*} {l : Filter ι}
    {D : ℕ} (hD : 3 ≤ D) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i) (hR : ∀ i, IsRamanujan (G i) D)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i)) {L : ℝ}
    (h1 : Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) bridgeNormalizedRange) l (𝓝 L))
    (h2 : Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i)
      (fun w ↦ bridgeNormalizedRange w ^ 2)) l (𝓝 (L ^ 2))) :
    TendstoInBridgeProb l G o m (fun _ w ↦ bridgeNormalizedRange w) L := by
  refine tendstoInBridgeProb_of_tendsto_sq ?_
  have hsq : Tendsto (fun i ↦
      bridgeExpect (G i) (o i) (m i) (fun w ↦ bridgeNormalizedRange w ^ 2) -
        2 * L * bridgeExpect (G i) (o i) (m i) bridgeNormalizedRange + L ^ 2) l
      (𝓝 (L ^ 2 - 2 * L * L + L ^ 2)) :=
    (h2.sub (h1.const_mul (2 * L))).add tendsto_const_nhds
  rw [show L ^ 2 - 2 * L * L + L ^ 2 = 0 by ring] at hsq
  refine hsq.congr' ?_
  filter_upwards [hm_even] with i hev
  have : Nonempty (WalkOfLength (G i) (o i) (o i) (m i)) := by
    classical exact nonempty_walkOfLength_self_even (hR i).isRegularOfDegree (by omega) (o i) hev
  have hexp : (fun w : WalkOfLength (G i) (o i) (o i) (m i) ↦
        (bridgeNormalizedRange w - L) ^ 2) =
      fun w ↦ bridgeNormalizedRange w ^ 2 - 2 * L * bridgeNormalizedRange w + L ^ 2 := by
    ext w; ring
  rw [hexp, bridgeExpect_add_cw, bridgeExpect_sub_cw, bridgeExpect_const_mul_cw,
    bridgeExpect_const_cw]

/-- Slightly subcritical window (`m - m_N^* → -∞` with `|m - m_N^*| = o(log N)`,
`R-bridges.tex`, lines 257--258): $W_m$ converges in bridge probability to $\alpha$. -/
theorem theorem_critical_tendstoInBridgeProb_alpha {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hdiv0 : Tendsto (fun i ↦ |(m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| /
      Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0))
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atBot) :
    TendstoInBridgeProb l G o m (fun _ w ↦ bridgeNormalizedRange w) (alpha D) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  obtain ⟨_, hm_atTop, hm_lb, hm_ub⟩ := critical_o_log_bounds hD G hcard hdiv0
  have hwt := (tendsto_criticalWeight_one_of_sub_tendsto_atBot hD
    (by positivity : 0 < (2 * gamma D)⁻¹) (by positivity : 0 < 2 / gamma D)
    G hcard hm_even hm_lb hm_ub hoff).2
  have hm1 := tendsto_moment_of_criticalWeight hD hc (by positivity : 0 < 2 / gamma D) o hR hvt
    hgirth hcard hm_even hm_atTop hm_ub hwt 1
  simp only [pow_one, one_mul, sub_self, zero_mul, add_zero] at hm1
  have hm2 := tendsto_moment_of_criticalWeight hD hc (by positivity : 0 < 2 / gamma D) o hR hvt
    hgirth hcard hm_even hm_atTop hm_ub hwt 2
  simp only [one_mul, sub_self, zero_mul, add_zero] at hm2
  exact tendstoInBridgeProb_bridgeNormalizedRange_of_moments hD o hR hm_even hm1 hm2

/-- Slightly supercritical window (`m - m_N^* → +∞` with `|m - m_N^*| = o(log N)`,
`R-bridges.tex`, lines 257--258): $W_m$ converges in bridge probability to $\beta$. -/
theorem theorem_critical_tendstoInBridgeProb_beta {ι : Type*} {l : Filter ι} {D : ℕ}
    (hD : 3 ≤ D) {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {m : ι → ℕ} (hm_even : ∀ᶠ i in l, Even (m i))
    (hdiv0 : Tendsto (fun i ↦ |(m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| /
      Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0))
    (hoff : Tendsto (fun i ↦ (m i : ℝ) -
      criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atTop) :
    TendstoInBridgeProb l G o m (fun _ w ↦ bridgeNormalizedRange w) (beta D) := by
  have hγ_pos : 0 < gamma D := gamma_pos hD
  obtain ⟨_, hm_atTop, hm_lb, hm_ub⟩ := critical_o_log_bounds hD G hcard hdiv0
  have hwt := (tendsto_criticalWeight_zero_of_sub_tendsto_atTop hD
    (by positivity : 0 < (2 * gamma D)⁻¹) G hcard hm_even hm_lb hoff).2
  have hm1 := tendsto_moment_of_criticalWeight hD hc (by positivity : 0 < 2 / gamma D) o hR hvt
    hgirth hcard hm_even hm_atTop hm_ub hwt 1
  simp only [pow_one, zero_mul, sub_zero, one_mul, zero_add] at hm1
  have hm2 := tendsto_moment_of_criticalWeight hD hc (by positivity : 0 < 2 / gamma D) o hR hvt
    hgirth hcard hm_even hm_atTop hm_ub hwt 2
  simp only [zero_mul, sub_zero, one_mul, zero_add] at hm2
  exact tendstoInBridgeProb_bridgeNormalizedRange_of_moments hD o hR hm_even hm1 hm2

/-- Consolidated statement of Theorem `thm:critical` (`\label{thm:critical}`,
`\label{eq:firstcritical}`, `\label{eq:criticalmixture}`, `R-bridges.tex`, lines 239--278):
under the hypotheses of Theorem `thm:main`:
1. (`\label{eq:firstcritical}`) For any $w_i \ge 0$ with $w_i = o(\log |V_i|)$, uniformly over even
   $|m - m_N^*| \le w_i$,
   $f_N(m) = \beta^2 s_N + f_{\mathbb{T}}(m) + o(t_m) = \beta^2 s_N + (1 + o(1)) \alpha^2 t_m$.
2. (`\label{eq:criticalmixture}`) If $m_i - m_N^* \to x \in \mathbb{R}$ along even $m_i$, then
   $W_{m_i}$ converges weakly to $\frac{1}{1 + e^{\gamma x}} \delta_\alpha +
   \frac{e^{\gamma x}}{1 + e^{\gamma x}} \delta_\beta$, its mean converges to
   $\frac{\alpha + \beta e^{\gamma x}}{1 + e^{\gamma x}}$, and its variance converges to
   $(\beta - \alpha)^2 \frac{e^{\gamma x}}{(1 + e^{\gamma x})^2} > 0$.
3. If $m_i - m_N^* \to -\infty$ or $+\infty$ with $|m_i - m_N^*| = o(\log |V_i|)$ along even
   $m_i$, then $W_{m_i}$ converges in bridge probability to $\alpha$ or $\beta$, respectively. -/
theorem theorem_critical {ι : Type*} {l : Filter ι} {D : ℕ} (hD : 3 ≤ D)
    {c : ℝ} (hc : 0 < c) {V : ι → Type*} [∀ i, Fintype (V i)]
    {G : ∀ i, SimpleGraph (V i)} (o : ∀ i, V i)
    (hR : ∀ i, IsRamanujan (G i) D) (hvt : ∀ i, (G i).IsVertexTransitive)
    (hgirth : ∀ i, c * Real.log (Fintype.card (V i) : ℝ) ≤ ((G i).girth : ℝ))
    (hcard : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    (∀ w : ι → ℝ, (∀ᶠ i in l, 0 ≤ w i) →
      Tendsto (fun i ↦ w i / Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ m : ℕ, Even m →
        |(m : ℝ) - criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| ≤ w i →
        |firstReturnProb (G i) (o i) D m - beta D ^ 2 * stationaryWeight (G i) -
            treeFirstReturnProb D m| ≤ ε * treeReturnProb D m ∧
          |firstReturnProb (G i) (o i) D m - beta D ^ 2 * stationaryWeight (G i) -
            alpha D ^ 2 * treeReturnProb D m| ≤ ε * treeReturnProb D m) ∧
    (∀ (m : ι → ℕ) (x : ℝ), (∀ᶠ i in l, Even (m i)) →
      Tendsto (fun i ↦ (m i : ℝ) -
        criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l (𝓝 x) →
      Tendsto (fun i ↦ rangeLaw (G i) (o i) (m i)) l
        (𝓝 (mixtureMeasure (alpha D) (beta D) ((1 + Real.exp (gamma D * x))⁻¹))) ∧
      Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) bridgeNormalizedRange) l
        (𝓝 ((alpha D + beta D * Real.exp (gamma D * x)) / (1 + Real.exp (gamma D * x)))) ∧
      Tendsto (fun i ↦ bridgeVariance (G i) (o i) (m i) bridgeNormalizedRange) l
        (𝓝 ((beta D - alpha D) ^ 2 * Real.exp (gamma D * x) /
          (1 + Real.exp (gamma D * x)) ^ 2)) ∧
      0 < (beta D - alpha D) ^ 2 * Real.exp (gamma D * x) /
        (1 + Real.exp (gamma D * x)) ^ 2) ∧
    (∀ (m : ι → ℕ), (∀ᶠ i in l, Even (m i)) →
      Tendsto (fun i ↦ |(m i : ℝ) -
        criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))| /
        Real.log (Fintype.card (V i) : ℝ)) l (𝓝 0) →
      (Tendsto (fun i ↦ (m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atBot →
        TendstoInBridgeProb l G o m (fun _ w ↦ bridgeNormalizedRange w) (alpha D)) ∧
      (Tendsto (fun i ↦ (m i : ℝ) -
          criticalCenter D (bipartiteFactor (G i)) (Fintype.card (V i))) l atTop →
        TendstoInBridgeProb l G o m (fun _ w ↦ bridgeNormalizedRange w) (beta D))) :=
  ⟨fun _ hw_nn hw ↦ firstReturnProb_critical_uniform hD hc o hR hvt hgirth hcard hw_nn hw,
    fun _ x hm_even hoff ↦
      ⟨theorem_critical_mixture hD hc o hR hvt hgirth hcard hm_even hoff,
       theorem_critical_mean hD hc o hR hvt hgirth hcard hm_even hoff,
       theorem_critical_variance hD hc o hR hvt hgirth hcard hm_even hoff,
       criticalVariance_limit_pos hD x⟩,
    fun _ hm_even hdiv0 ↦
      ⟨fun hoff ↦
        theorem_critical_tendstoInBridgeProb_alpha hD hc o hR hvt hgirth hcard hm_even hdiv0 hoff,
       fun hoff ↦
        theorem_critical_tendstoInBridgeProb_beta hD hc o hR hvt hgirth hcard hm_even hdiv0 hoff⟩⟩

end CriticalWindowTheorems

/-! ### 3. Critical-Window $o(\log N)$ Non-Vacuity Check -/

section CriticalNonVacuity

private lemma tendsto_log_nat_atTop_cw :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_log_div_log_cw :
    Tendsto (fun N : ℕ ↦ Real.sqrt (Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  have hinv := (Real.tendsto_sqrt_atTop.comp tendsto_log_nat_atTop_cw).inv_tendsto_atTop
  refine hinv.congr' ?_
  filter_upwards [tendsto_log_nat_atTop_cw.eventually_gt_atTop 0] with N hLN
  change (Real.sqrt (Real.log (N : ℝ)))⁻¹ = Real.sqrt (Real.log (N : ℝ)) / Real.log (N : ℝ)
  have hs : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hLN
  rw [eq_div_iff hLN.ne', inv_mul_eq_iff_eq_mul₀ hs.ne', Real.mul_self_sqrt hLN.le]

/-- Non-vacuity witness for the $o(\log N)$ boundary regimes of Theorem `thm:critical`: for all
$3 \le D$ and $0 < a$, there exist even sequences $m^-_N$ and $m^+_N$ satisfying both
$|m^\pm_N - m_N^*| / \log N \to 0$ and $m^-_N - m_N^* \to -\infty$, $m^+_N - m_N^* \to +\infty$.
-/
theorem critical_window_nonvacuity :
    ∀ D : ℕ, 3 ≤ D → ∀ a : ℝ, 0 < a →
      ∃ m_minus m_plus : ℕ → ℕ,
        (∀ N, Even (m_minus N)) ∧
        Tendsto (fun N : ℕ ↦ |(m_minus N : ℝ) - criticalCenter D a N| / Real.log (N : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ (m_minus N : ℝ) - criticalCenter D a N) atTop atBot ∧
        (∀ N, Even (m_plus N)) ∧
        Tendsto (fun N : ℕ ↦ |(m_plus N : ℝ) - criticalCenter D a N| / Real.log (N : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ (m_plus N : ℝ) - criticalCenter D a N) atTop atTop := by
  intro D hD a ha
  let s : ℕ → ℝ := fun N ↦ Real.sqrt (Real.log (N : ℝ))
  let m_minus : ℕ → ℕ := fun N ↦ 2 * Nat.floor ((criticalCenter D a N - s N) / 2)
  let m_plus : ℕ → ℕ := fun N ↦ 2 * Nat.floor ((criticalCenter D a N + s N) / 2)
  have hs_atTop : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_log_nat_atTop_cw
  have hlog_log_div :
      Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Real.tendsto_log_atTop.comp tendsto_log_nat_atTop_cw)
    refine h1.congr' ?_
    filter_upwards [tendsto_log_nat_atTop_cw.eventually_gt_atTop 0] with N hLN
    dsimp only [Function.comp_def]
    rw [pow_one, Real.exp_neg, Real.exp_log hLN, div_eq_mul_inv]
  have hγ_pos : 0 < gamma D := gamma_pos hD
  have hcrit_div : Tendsto (fun N : ℕ ↦ criticalCenter D a N / Real.log (N : ℝ)) atTop
      (𝓝 (gamma D)⁻¹) := by
    let K : ℝ := Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / a)
    have hK_lim : Tendsto (fun N : ℕ ↦ K / Real.log (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := K)).mul tendsto_log_nat_atTop_cw.inv_tendsto_atTop
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hlog_log_div.const_mul (3 / 2 : ℝ))).add hK_lim).div_const (gamma D)
    simp only [mul_zero, sub_zero, add_zero, one_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [tendsto_log_nat_atTop_cw.eventually_gt_atTop 0] with N hLN
    rw [criticalCenter_def]; dsimp only [K]; field_simp [hγ_pos.ne', hLN.ne']
  have hdiff_pos : Tendsto (fun N : ℕ ↦ (criticalCenter D a N - s N) / Real.log (N : ℝ)) atTop
      (𝓝 (gamma D)⁻¹) := by
    simpa only [sub_div, sub_zero] using hcrit_div.sub tendsto_sqrt_log_div_log_cw
  have hcenter_sub_ge : ∀ᶠ N in atTop, 0 ≤ criticalCenter D a N - s N := by
    filter_upwards [(tendsto_order.mp hdiff_pos).1 0 (inv_pos.mpr hγ_pos),
      tendsto_log_nat_atTop_cw.eventually_gt_atTop 0] with N hq hLN
    exact ((div_pos_iff_of_pos_right hLN).mp hq).le
  have hminus_err : ∀ᶠ N in atTop, |(m_minus N : ℝ) - (criticalCenter D a N - s N)| ≤ 2 := by
    filter_upwards [hcenter_sub_ge] with N hge
    have h1 := Nat.floor_le (by positivity : 0 ≤ (criticalCenter D a N - s N) / 2)
    have h2 := Nat.lt_floor_add_one ((criticalCenter D a N - s N) / 2)
    dsimp only [m_minus]; push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hplus_ge : ∀ᶠ N in atTop, 0 ≤ criticalCenter D a N + s N := by
    filter_upwards [hcenter_sub_ge] with N hge
    have hs_nn : 0 ≤ s N := Real.sqrt_nonneg _
    linarith
  have hplus_err : ∀ᶠ N in atTop, |(m_plus N : ℝ) - (criticalCenter D a N + s N)| ≤ 2 := by
    filter_upwards [hplus_ge] with N hge
    have h1 := Nat.floor_le (by positivity : 0 ≤ (criticalCenter D a N + s N) / 2)
    have h2 := Nat.lt_floor_add_one ((criticalCenter D a N + s N) / 2)
    dsimp only [m_plus]; push_cast; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have h2_div : Tendsto (fun N : ℕ ↦ (2 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_nat_atTop_cw.inv_tendsto_atTop
  refine ⟨m_minus, m_plus, fun N ↦ even_two_mul _, ?_, ?_, fun N ↦ even_two_mul _, ?_, ?_⟩
  · refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by positivity) ?_
      (by simpa using tendsto_sqrt_log_div_log_cw.add h2_div)
    filter_upwards [hminus_err, tendsto_log_nat_atTop_cw.eventually_gt_atTop 0] with N hm hLN
    have htri : |(m_minus N : ℝ) - criticalCenter D a N| ≤ s N + 2 := by
      have hsub := abs_sub_le ((m_minus N : ℝ) - (criticalCenter D a N - s N)) 0 (s N)
      rw [show (m_minus N : ℝ) - criticalCenter D a N =
        ((m_minus N : ℝ) - (criticalCenter D a N - s N)) - s N by ring]
      calc |(m_minus N : ℝ) - (criticalCenter D a N - s N) - s N|
          ≤ |(m_minus N : ℝ) - (criticalCenter D a N - s N)| + |s N| := abs_sub _ _
        _ ≤ 2 + s N := add_le_add hm (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
        _ = s N + 2 := add_comm _ _
    exact (div_le_div_of_nonneg_right htri hLN.le).trans_eq (add_div _ _ _)
  · have hle : ∀ᶠ N in atTop, (m_minus N : ℝ) - criticalCenter D a N ≤ -s N + 2 := by
      filter_upwards [hminus_err] with N hm
      linarith [(abs_le.mp hm).2]
    rw [tendsto_atBot]
    intro b
    filter_upwards [hle, hs_atTop.eventually_ge_atTop (2 - b)] with N hN hsN
    linarith
  · refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by positivity) ?_
      (by simpa using tendsto_sqrt_log_div_log_cw.add h2_div)
    filter_upwards [hplus_err, tendsto_log_nat_atTop_cw.eventually_gt_atTop 0] with N hm hLN
    have htri : |(m_plus N : ℝ) - criticalCenter D a N| ≤ s N + 2 := by
      rw [show (m_plus N : ℝ) - criticalCenter D a N =
        ((m_plus N : ℝ) - (criticalCenter D a N + s N)) + s N by ring]
      calc |(m_plus N : ℝ) - (criticalCenter D a N + s N) + s N|
          ≤ |(m_plus N : ℝ) - (criticalCenter D a N + s N)| + |s N| := abs_add_le _ _
        _ ≤ 2 + s N := add_le_add hm (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])
        _ = s N + 2 := add_comm _ _
    exact (div_le_div_of_nonneg_right htri hLN.le).trans_eq (add_div _ _ _)
  · have hge : ∀ᶠ N in atTop, s N - 2 ≤ (m_plus N : ℝ) - criticalCenter D a N := by
      filter_upwards [hplus_err] with N hm
      linarith [(abs_le.mp hm).1]
    rw [tendsto_atTop]
    intro b
    filter_upwards [hge, hs_atTop.eventually_ge_atTop (b + 2)] with N hN hsN
    linarith

end CriticalNonVacuity

end Papers.arxiv_2609_35213

