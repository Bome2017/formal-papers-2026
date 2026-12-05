module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29605.RuleAndMaster

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Consistency of the Cut Borel--Laplace Rule (`arXiv:2609.29605v1`, Section 8)

Formalization of Section 8 (`\label{sec:consistency}`) of Puyu Zeng, *"A summation rule for the
four-coupling beta function of four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory
under factorial coefficient bounds, and a domain on which the summed beta function is well
defined"* (`arXiv:2609.29605v1`), under standard Lean axioms:

- Classical Borel--Laplace sum `classicalBorelSum`, Schwarz-reflection reality
  `holomorphic_extension_im_eq_zero`, and Proposition `prop:borelcase` (`consistent_borel_summable`,
  Theorem 1.2(v) Borel-summable case).
- Formal series sum `formalBetaSum` ($B(\mathbf{c}) = \sum_{p \ge 2} b_p(\mathbf{c})$), sufficient
  $\ell^1$-radius criterion `abs_homogPartReal_le_of_coeff_bound`, Proposition `prop:convcase`
  (`consistent_convergent` and `consistent_convergent_of_l1Norm_lt`), and strict non-equality on
  polynomials `summationRule_ne_formalBetaSum_singleMonomialBeta`.
- Proposition `prop:params` (`summationRule_param_indep_le` and `summationRule_param_indep`):
  independence of $(k, \vartheta)$ and admissible constant $C$ modulo exponentially small terms.
-/

public section

open Filter Finset MeasureTheory Metric Topology
open scoped Asymptotics ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2609_29605

/-! ### Section 8: Consistency -/

section Consistency

/-- Classical Borel--Laplace sum $\mathcal{L} H = \int_0^\infty e^{-\tau} \mathrm{Re}\, H(\tau)
\frac{d\tau}{\tau}$ of a holomorphic extension $H$ along the positive real axis. -/
noncomputable def classicalBorelSum (H : ℂ → ℂ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * (H τ).re / τ

/-- Definitional unfolding of `classicalBorelSum`. -/
theorem classicalBorelSum_def (H : ℂ → ℂ) :
    classicalBorelSum H = ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * (H τ).re / τ := by rfl

/-- Evaluation of `classicalBorelSum` for the zero function. -/
@[simp, grind =]
theorem classicalBorelSum_zero : classicalBorelSum 0 = 0 := by simp [classicalBorelSum_def]

/-- Formal beta-function series sum $B(\mathbf{c}) = \sum_{p \ge 2} b_p(\mathbf{c})$. -/
noncomputable def formalBetaSum (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) : ℝ :=
  ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c

/-- Definitional unfolding of `formalBetaSum`. -/
theorem formalBetaSum_def (β : MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    formalBetaSum β c = ∑' p : {p : ℕ // 2 ≤ p}, homogPartReal β p.1 c := by rfl

/-- Evaluation of `formalBetaSum` at the origin $0 \in \mathbb{R}^4$. -/
@[simp, grind =]
theorem formalBetaSum_zero (β : MultiIndex 4 → ℝ) : formalBetaSum β 0 = 0 := by
  rw [formalBetaSum_def]
  have hz : (fun p : {p : ℕ // 2 ≤ p} ↦ homogPartReal β p.1 0) = fun _ ↦ 0 :=
    funext fun p ↦ homogPartReal_zero_of_pos β (by have := p.2; omega)
  rw [hz, tsum_zero]

/-- Evaluation of `formalBetaSum` for the zero coefficient family. -/
@[simp, grind =]
theorem formalBetaSum_zero_coeff (c : Fin 4 → ℝ) : formalBetaSum 0 c = 0 := by
  simp [formalBetaSum_def, homogPartReal_zero_coeff]

private lemma integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) (T : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-a * τ)) (Set.Ioi T) volume ∧
      (∫ τ in Set.Ioi T, Real.exp (-a * τ)) = Real.exp (-a * T) / a := by
  let g : ℝ → ℝ := fun τ ↦ -Real.exp (-a * τ) / a
  have hderiv : ∀ τ ∈ Set.Ici T, HasDerivAt g (Real.exp (-a * τ)) τ := fun τ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-a)
    have hval : -(Real.exp (-a * τ) * (-a)) / a = Real.exp (-a * τ) := by field_simp [ha.ne']
    exact hval ▸ (h1.exp.neg).div_const a
  have hg' : ∀ τ ∈ Set.Ioi T, 0 ≤ Real.exp (-a * τ) := fun τ _ ↦ (Real.exp_pos _).le
  have hlim_exp : Tendsto (fun τ : ℝ ↦ Real.exp (-a * τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have hlim : Tendsto g atTop (𝓝 0) := by simpa [g] using (hlim_exp.neg).div_const a
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hg' hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg' hlim]; dsimp [g]; ring

private lemma hasDerivAt_conj_comp_conj {H : ℂ → ℂ} {z f' : ℂ}
    (h : HasDerivAt H f' (conj z)) :
    HasDerivAt (fun w : ℂ ↦ conj (H (conj w))) (conj f') z := by
  rw [hasDerivAt_iff_tendsto] at h ⊢
  refine (h.comp (Complex.continuous_conj.tendsto z)).congr fun w ↦ ?_
  dsimp
  have h1 : ‖conj w - conj z‖ = ‖w - z‖ := by rw [← map_sub, Complex.norm_conj]
  have h2 : ‖conj (H (conj w)) - conj (H (conj z)) - (w - z) * conj f'‖ =
      ‖H (conj w) - H (conj z) - (conj w - conj z) * f'‖ := by
    have hsub : conj (H (conj w) - H (conj z) - (conj w - conj z) * f') =
        conj (H (conj w)) - conj (H (conj z)) - (w - z) * conj f' := by simp [map_sub, map_mul]
    rw [← hsub, Complex.norm_conj]
  simp [h1, h2]

/-- Schwarz-reflection reality: any holomorphic extension $H$ of $\tau \mapsto
\widehat{B}(\tau \mathbf{c})$ to an open neighborhood $U$ of $[0, \infty)$ is real-valued along
$[0, \infty)$. -/
theorem holomorphic_extension_im_eq_zero {C : ℝ} (hC : 0 < C) {β : MultiIndex 4 → ℝ}
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hIci : (fun τ : ℝ ↦ (τ : ℂ)) '' Set.Ici 0 ⊆ U) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U)
    (hagree : ∀ z ∈ U ∩ Metric.ball 0 (1 / (C * ‖c‖)), H z = borelTransform β (z • ofRealPi c)) :
    ∀ τ : ℝ, 0 ≤ τ → (H τ).im = 0 := by
  let V : Set ℂ := U ∩ (fun z : ℂ ↦ conj z) ⁻¹' U
  have hV_open : IsOpen V := hU.inter (Complex.continuous_conj.isOpen_preimage _ hU)
  have hIci_V : (fun τ : ℝ ↦ (τ : ℂ)) '' Set.Ici 0 ⊆ V := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨hIci ⟨τ, hτ, rfl⟩, by simpa [Complex.conj_ofReal] using hIci ⟨τ, hτ, rfl⟩⟩
  let G : ℂ → ℂ := fun z ↦ H z - conj (H (conj z))
  have hG_diff : DifferentiableOn ℂ G V :=
    (hH.mono Set.inter_subset_left).sub fun z hz ↦
      (hasDerivAt_conj_comp_conj
        (hH.differentiableAt (hU.mem_nhds hz.2)).hasDerivAt).differentiableAt.differentiableWithinAt
  let W : Set ℂ := connectedComponentIn V 0
  have hIci_W : (fun τ : ℝ ↦ (τ : ℂ)) '' Set.Ici 0 ⊆ W :=
    (isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨0, le_rfl, Complex.ofReal_zero⟩ hIci_V
  have hG_an : AnalyticOnNhd ℂ G W :=
    (hG_diff.mono (connectedComponentIn_subset V 0)).analyticOnNhd hV_open.connectedComponentIn
  have hr_pos : 0 < 1 / (C * ‖c‖) := div_pos one_pos (mul_pos hC (norm_pos_iff.mpr hc))
  let τ₀ : ℝ := (1 / (C * ‖c‖)) / 2
  have hτ₀_pos : 0 < τ₀ := half_pos hr_pos
  have hfreq : ∃ᶠ z in 𝓝[≠] (τ₀ : ℂ), G z = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨O, hO_open, hτ₀_O, hOS⟩ := mem_nhdsWithin.mp hS
    obtain ⟨δ, hδ_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_open (τ₀ : ℂ) hτ₀_O
    let s : ℝ := τ₀ + min (δ / 2) (τ₀ / 2)
    have hs_pos : 0 < s := by positivity
    have hs_lt : s < 1 / (C * ‖c‖) := by
      have hmin := min_le_right (δ / 2) (τ₀ / 2); dsimp [s, τ₀] at hmin ⊢; linarith
    have hs_ne : (s : ℂ) ≠ (τ₀ : ℂ) := fun heq ↦ by
      have hre := Complex.ofReal_injective heq
      have hmin_pos : 0 < min (δ / 2) (τ₀ / 2) := lt_min (half_pos hδ_pos) (half_pos hτ₀_pos)
      dsimp [s] at hre; linarith
    have hs_O : (s : ℂ) ∈ O := hball_O (by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show s - τ₀ = min (δ / 2) (τ₀ / 2) by dsimp [s]; ring,
        abs_of_nonneg (le_min (by positivity) (by positivity))]
      linarith [min_le_left (δ / 2) (τ₀ / 2)])
    refine ⟨(s : ℂ), hOS ⟨hs_O, hs_ne⟩, ?_⟩
    have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) (1 / (C * ‖c‖)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact hs_lt
    have hHs : H (s : ℂ) = borelTransform β (ofRealPi (s • c)) := by
      rw [hagree (s : ℂ) ⟨hIci ⟨s, hs_pos.le, rfl⟩, hs_ball⟩, ofRealPi_smul]
    dsimp [G]
    rw [Complex.conj_ofReal, hHs, borelTransform_ofRealPi, Complex.conj_ofReal, sub_self]
  have hzero := hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_connectedComponentIn (hIci_W ⟨τ₀, hτ₀_pos.le, rfl⟩) hfreq
  intro τ hτ
  have hGτ : G (τ : ℂ) = 0 := hzero (hIci_W ⟨τ, hτ, rfl⟩)
  dsimp [G] at hGτ; rw [Complex.conj_ofReal, sub_eq_zero] at hGτ
  exact Complex.conj_eq_iff_im.mp hGτ.symm

/-- Proposition `prop:borelcase` (Theorem 1.2(v), Borel-summable case): if $\tau \mapsto
\widehat{B}(\tau \mathbf{c})$ extends holomorphically to an open neighborhood $U \subseteq
\mathbb{C}$ of $[0, \infty)$ with $|H(\tau)| \le K_0 \sigma \tau e^{\sigma \tau}$ for all
$\tau \ge 0$ ($\sigma \in (0, 1)$), then the classical Borel--Laplace integral converges
absolutely on $(0, \infty)$, agrees with `classicalBorelSum H`, and satisfies
$|\mathcal{S} B(\mathbf{c}) - \mathcal{L} B(\mathbf{c})| \le \frac{K_0 \sigma}{1 - \sigma}
e^{-(1 - \sigma) T(\mathbf{c})}$. -/
theorem consistent_borel_summable {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ}
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {σ K₀ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    {U : Set ℂ} (hU : IsOpen U) (hIci : (fun τ : ℝ ↦ (τ : ℂ)) '' Set.Ici 0 ⊆ U)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    (hagree : ∀ z ∈ U ∩ Metric.ball 0 (1 / (C * ‖c‖)), H z = borelTransform β (z • ofRealPi c))
    (hbound : ∀ τ : ℝ, 0 ≤ τ → ‖H τ‖ ≤ K₀ * σ * τ * Real.exp (σ * τ)) :
    IntegrableOn (fun τ : ℝ ↦ Complex.exp (-τ) * H τ / τ) (Set.Ioi 0) volume ∧
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * (H τ).re / τ) (Set.Ioi 0) volume ∧
      (∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-τ) * H τ / τ) = (classicalBorelSum H : ℂ) ∧
      |summationRule C k θ β c - classicalBorelSum H| ≤
        (K₀ * σ / (1 - σ)) * Real.exp (-(1 - σ) * cutHeight C k θ c) := by
  have hK₀ : 0 ≤ K₀ := by
    have h1 := (norm_nonneg (H (1 : ℝ))).trans (hbound 1 zero_le_one)
    have hpos : 0 < σ * 1 * Real.exp (σ * 1) := by positivity
    nlinarith
  have him0 := holomorphic_extension_im_eq_zero hC hc hU hIci hH hagree
  let fc : ℝ → ℂ := fun τ ↦ Complex.exp (-τ) * H τ / τ
  let fr : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * (H τ).re / τ
  have hfc_eq_fr : ∀ τ ∈ Set.Ioi (0 : ℝ), fc τ = (fr τ : ℂ) := fun τ hτ ↦ by
    have hHre : H τ = ((H τ).re : ℂ) := by apply Complex.ext <;> simp [him0 τ hτ.out.le]
    dsimp [fc, fr]; conv_lhs => rw [hHre]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  have hcont_H : ContinuousOn (fun τ : ℝ ↦ H τ) (Set.Ioi 0) :=
    hH.continuousOn.comp Complex.continuous_ofReal.continuousOn fun τ hτ ↦ hIci ⟨τ, hτ.out.le, rfl⟩
  have hcont_fc : ContinuousOn fc (Set.Ioi 0) :=
    (((Complex.continuous_exp.comp
      (continuous_neg.comp Complex.continuous_ofReal)).continuousOn.mul hcont_H)).div
      Complex.continuous_ofReal.continuousOn fun τ hτ ↦ Complex.ofReal_ne_zero.mpr hτ.out.ne'
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ₁
  have hdom_int := (integrableOn_Ioi_exp_neg_mul h1σ 0).1.const_mul (K₀ * σ)
  have hfc_norm : ∀ τ ∈ Set.Ioi (0 : ℝ), ‖fc τ‖ ≤ K₀ * σ * Real.exp (-(1 - σ) * τ) := by
    intro τ hτ
    have hτ_pos : 0 < τ := hτ.out
    dsimp [fc]
    rw [norm_div, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le]
    calc
      Real.exp (-τ) * ‖H τ‖ / τ ≤ Real.exp (-τ) * (K₀ * σ * τ * Real.exp (σ * τ)) / τ := by
        gcongr; exact hbound τ hτ_pos.le
      _ = K₀ * σ * (Real.exp (-τ) * Real.exp (σ * τ)) := by field_simp [hτ_pos.ne']
      _ = K₀ * σ * Real.exp (-(1 - σ) * τ) := by rw [← Real.exp_add]; congr 2; ring
  have hfc_int : IntegrableOn fc (Set.Ioi 0) volume :=
    hdom_int.mono' (hcont_fc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hfc_norm))
  have hfr_int : IntegrableOn fr (Set.Ioi 0) volume :=
    (Complex.reCLM.integrable_comp hfc_int).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun τ hτ ↦ by simp [hfc_eq_fr τ hτ]))
  have hint_eq : (∫ τ in Set.Ioi (0 : ℝ), fc τ) = (classicalBorelSum H : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfc_eq_fr, classicalBorelSum_def]
    exact Complex.ofRealCLM.integral_comp_comm hfr_int
  set T : ℝ := cutHeight C k θ c
  have hT_pos : 0 < T := cutHeight_pos hC hk hθ₀ hc
  have hT_lt : T < 1 / (C * ‖c‖) := by
    rw [lt_div_iff₀' (mul_pos hC (norm_pos_iff.mpr hc))]
    exact (mul_norm_mul_cutHeight_le hC hk hθ₀.le c).trans_lt hθ₁
  have hagree_Ioc : ∀ τ ∈ Set.Ioc (0 : ℝ) T, borelIntegrand β c τ = fr τ := fun τ hτ ↦ by
    have hτ_ball : (τ : ℂ) ∈ Metric.ball (0 : ℂ) (1 / (C * ‖c‖)) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1.le]
      exact hτ.2.trans_lt hT_lt
    have hHτ : H (τ : ℂ) = borelTransform β (ofRealPi (τ • c)) := by
      rw [hagree (τ : ℂ) ⟨hIci ⟨τ, hτ.1.le, rfl⟩, hτ_ball⟩, ofRealPi_smul]
    dsimp [fr]; rw [borelIntegrand_def, hHτ]
  have hrule_eq : summationRule C k θ β c = ∫ τ in Set.Ioc 0 T, fr τ := by
    rw [summationRule_eq_integral C hk θ β c, intervalIntegral.integral_of_le hT_pos.le]
    exact setIntegral_congr_fun measurableSet_Ioc hagree_Ioc
  have hsplit : classicalBorelSum H =
      (∫ τ in Set.Ioc 0 T, fr τ) + ∫ τ in Set.Ioi T, fr τ := by
    rw [classicalBorelSum_def, ← Set.Ioc_union_Ioi_eq_Ioi hT_pos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hfr_int.mono_set Set.Ioc_subset_Ioi_self)
        (hfr_int.mono_set (Set.Ioi_subset_Ioi hT_pos.le))]
  have hfr_norm_Ioi : ∀ τ ∈ Set.Ioi T, ‖fr τ‖ ≤ K₀ * σ * Real.exp (-(1 - σ) * τ) := fun τ hτ ↦ by
    have hτ0 : τ ∈ Set.Ioi (0 : ℝ) := hT_pos.trans hτ
    have heq := congrArg norm (hfc_eq_fr τ hτ0)
    rw [Complex.norm_real] at heq; exact heq ▸ hfc_norm τ hτ0
  have htail_int := integrableOn_Ioi_exp_neg_mul h1σ T
  refine ⟨hfc_int, hfr_int, hint_eq, ?_⟩
  rw [show summationRule C k θ β c - classicalBorelSum H = -(∫ τ in Set.Ioi T, fr τ) by
    rw [hrule_eq, hsplit]; ring, abs_neg, ← Real.norm_eq_abs]
  calc
    ‖∫ τ in Set.Ioi T, fr τ‖ ≤ ∫ τ in Set.Ioi T, ‖fr τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Set.Ioi T, K₀ * σ * Real.exp (-(1 - σ) * τ) :=
          setIntegral_mono_on (hfr_int.mono_set (Set.Ioi_subset_Ioi hT_pos.le)).norm
            (htail_int.1.const_mul (K₀ * σ)) measurableSet_Ioi hfr_norm_Ioi
    _ = K₀ * σ * ∫ τ in Set.Ioi T, Real.exp (-(1 - σ) * τ) := integral_const_mul _ _
    _ = (K₀ * σ / (1 - σ)) * Real.exp (-(1 - σ) * T) := by rw [htail_int.2]; ring

/-- Sufficient $\ell^1$-radius criterion of Proposition `prop:convcase`: if
$|\beta(\mathbf{m})| \le K_0 \rho^{-|\mathbf{m}|}$ for $|\mathbf{m}| \ge 2$ with $\rho > 0$, then
$|b_p(\mathbf{c})| \le K_0 (\|\mathbf{c}\|_1 / \rho)^p$ for all $p \ge 2$. -/
theorem abs_homogPartReal_le_of_coeff_bound {β : MultiIndex 4 → ℝ} {K₀ ρ : ℝ} (hρ : 0 < ρ)
    (hβ : ∀ m : MultiIndex 4, 2 ≤ m.degree → |β m| ≤ K₀ * ρ ^ (-(m.degree : ℤ)))
    (c : Fin 4 → ℝ) {p : ℕ} (hp : 2 ≤ p) :
    |homogPartReal β p c| ≤ K₀ * (l1Norm c / ρ) ^ p := by
  have hK₀ : 0 ≤ K₀ := by
    have hdeg : MultiIndex.degree (Pi.single 0 2 : MultiIndex 4) = 2 := MultiIndex.degree_single 0 2
    have h1 := (abs_nonneg _).trans (hβ (Pi.single 0 2) (by omega))
    rw [hdeg] at h1; exact nonneg_of_mul_nonneg_left h1 (zpow_pos hρ _)
  have hzpow : ρ ^ (-(p : ℤ)) = (ρ ^ p)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [homogPartReal_def]
  calc
    |∑ m ∈ multiIndexDegFinset p, β m * MultiIndex.monomial c m|
        ≤ ∑ m ∈ multiIndexDegFinset p, |β m * MultiIndex.monomial c m| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ multiIndexDegFinset p,
          (K₀ * (ρ ^ p)⁻¹) * MultiIndex.monomial (fun i ↦ |c i|) m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_deg : m.degree = p := mem_multiIndexDegFinset_iff.mp hm
          have hmon : |MultiIndex.monomial c m| = MultiIndex.monomial (fun i ↦ |c i|) m := by
            simp [MultiIndex.monomial_def, Finset.abs_prod, abs_pow]
          rw [abs_mul, hmon]
          exact mul_le_mul_of_nonneg_right (by simpa [hm_deg, hzpow] using hβ m (hm_deg ▸ hp))
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) _)
    _ = (K₀ * (ρ ^ p)⁻¹) *
          Finset.completeHomog (Finset.univ : Finset (Fin 4)) (fun i ↦ |c i|) p := by
          rw [← Finset.mul_sum, completeHomog_univ_eq_sum_multiIndexDegFinset]
    _ ≤ (K₀ * (ρ ^ p)⁻¹) * l1Norm (fun i ↦ |c i|) ^ p :=
          mul_le_mul_of_nonneg_left (completeHomog_le_l1Norm_pow (fun i ↦ abs_nonneg (c i)) p)
            (by positivity)
    _ = K₀ * (l1Norm c / ρ) ^ p := by
          have hl1 : l1Norm (fun i ↦ |c i|) = l1Norm c := by simp [l1Norm_def]
          rw [hl1, div_pow, div_eq_mul_inv]; ring

private lemma integral_Ioi_exp_neg_mul_pow (n : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ n) (Set.Ioi 0) volume ∧
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * τ ^ n) = (n.factorial : ℝ) := by
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcongr : Set.EqOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (((n : ℝ) + 1) - 1))
      (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ n) (Set.Ioi 0) := fun τ _ ↦ by
    dsimp; rw [add_sub_cancel_right, Real.rpow_natCast]
  refine ⟨(Real.GammaIntegral_convergent hs).congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, ← Real.Gamma_eq_integral hs,
    Real.Gamma_nat_eq_factorial n]

/-- Proposition `prop:convcase` (Theorem 1.2(v), convergent case): if $\mathbf{c} \neq 0$ and
$|b_p(\mathbf{c})| \le K_0 \sigma^p$ for all $p \ge 2$ with $\sigma \in (0, 1)$, then
$B(\mathbf{c}) = \sum_{p \ge 2} b_p(\mathbf{c})$ converges absolutely and
$|\mathcal{S} B(\mathbf{c}) - B(\mathbf{c})| \le \frac{K_0 \sigma}{1 - \sigma}
e^{-(1 - \sigma) T(\mathbf{c})}$. -/
theorem consistent_convergent {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ}
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {σ K₀ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hb : ∀ p : ℕ, 2 ≤ p → |homogPartReal β p c| ≤ K₀ * σ ^ p) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) ∧
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦ homogPartReal β p.1 c) ∧
      |summationRule C k θ β c - formalBetaSum β c| ≤
        (K₀ * σ / (1 - σ)) * Real.exp (-(1 - σ) * cutHeight C k θ c) := by
  have hK₀ : 0 ≤ K₀ := by
    have h2 := (abs_nonneg _).trans (hb 2 (by decide))
    have hpos : 0 < σ ^ 2 := by positivity
    nlinarith
  have hmaj_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ K₀ * σ ^ p.1) :=
    (((summable_geometric_of_lt_one hσ₀.le hσ₁).mul_left K₀).comp_injective
      Subtype.val_injective).congr fun _ ↦ rfl
  have habs_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ hb p.1 p.2) hmaj_sum
  have hsum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ homogPartReal β p.1 c) := habs_sum.of_abs
  let H : ℂ → ℂ := fun z ↦ borelTransform β (z • ofRealPi c)
  have hH_term : ∀ (p : {p : ℕ // 2 ≤ p}) (z : ℂ),
      homogPart β p.1 (z • ofRealPi c) / ((p.1 - 1).factorial : ℂ) =
        ((homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ) : ℝ) : ℂ) * z ^ p.1 := fun p z ↦ by
    rw [homogPart_smul, homogPart_ofRealPi]; push_cast; ring
  let j : {p : ℕ // 2 ≤ p} → ℕ := fun p ↦ p.1 - 1
  have hj : Function.Injective j := fun p₁ p₂ h ↦ Subtype.ext (by
    have := p₁.2; have := p₂.2; dsimp [j] at h; omega)
  have hH_diff : DifferentiableOn ℂ H Set.univ := by
    intro z₀ _
    let R : ℝ := ‖z₀‖ + 1
    have hR_pos : 0 < R := by positivity
    let u : {p : ℕ // 2 ≤ p} → ℝ := fun p ↦
      K₀ * σ * R * ((σ * R) ^ (p.1 - 1) / ((p.1 - 1).factorial : ℝ))
    have hu_sum : Summable u :=
      (((Real.summable_pow_div_factorial (σ * R)).mul_left (K₀ * σ * R)).comp_injective hj).congr
        fun _ ↦ rfl
    have hball_diff : DifferentiableOn ℂ H (Metric.ball 0 R) := by
      have htsum := Complex.differentiableOn_tsum_of_summable_norm hu_sum
        (F := fun (p : {p : ℕ // 2 ≤ p}) (z : ℂ) ↦
          homogPart β p.1 (z • ofRealPi c) / ((p.1 - 1).factorial : ℂ))
        (fun p ↦ ((funext fun z ↦ (hH_term p z).symm) ▸
          ((differentiable_id.pow p.1).const_mul _)).differentiableOn)
        Metric.isOpen_ball
        (fun p w hw ↦ by
          have hw_le : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
          rw [hH_term p w, norm_mul, norm_pow, Complex.norm_real, norm_div, Real.norm_eq_abs,
            Real.norm_of_nonneg (Nat.cast_nonneg _)]
          have hp := p.2
          have hpow : (σ * R) ^ p.1 = σ * R * (σ * R) ^ (p.1 - 1) := by
            conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega, pow_succ']
          calc
            |homogPartReal β p.1 c| / ((p.1 - 1).factorial : ℝ) * ‖w‖ ^ p.1
                ≤ (K₀ * σ ^ p.1) / ((p.1 - 1).factorial : ℝ) * R ^ p.1 := by
                  gcongr; exact hb p.1 p.2
            _ = K₀ * (σ * R) ^ p.1 / ((p.1 - 1).factorial : ℝ) := by rw [mul_pow]; ring
            _ = u p := by dsimp [u]; rw [hpow]; ring)
      exact htsum.congr fun z _ ↦ (borelTransform_def β (z • ofRealPi c)).symm
    have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
    exact (hball_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_mem)).differentiableWithinAt
  have hH_bound : ∀ τ : ℝ, 0 ≤ τ → ‖H τ‖ ≤ K₀ * σ * τ * Real.exp (σ * τ) := by
    intro τ hτ
    dsimp [H]; rw [borelTransform_def]
    let g : {p : ℕ // 2 ≤ p} → ℝ := fun p ↦
      K₀ * σ * τ * ((σ * τ) ^ (p.1 - 1) / ((p.1 - 1).factorial : ℝ))
    let e2 : ℕ ≃ {p : ℕ // 2 ≤ p} :=
      { toFun := fun q ↦ ⟨q + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
        left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
    have hexp_sum : Summable (fun n : ℕ ↦ (σ * τ) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (σ * τ)
    have hexp_tsum : (∑' n : ℕ, (σ * τ) ^ n / (n.factorial : ℝ)) = Real.exp (σ * τ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hg_sum : Summable g :=
      ((hexp_sum.mul_left (K₀ * σ * τ)).comp_injective hj).congr fun _ ↦ rfl
    have hle_g : ∀ p : {p : ℕ // 2 ≤ p},
        ‖homogPart β p.1 ((τ : ℂ) • ofRealPi c) / ((p.1 - 1).factorial : ℂ)‖ ≤ g p := fun p ↦ by
      rw [hH_term p (τ : ℂ), norm_mul, norm_pow, Complex.norm_real, norm_div, Real.norm_eq_abs,
        Real.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_real, Real.norm_of_nonneg hτ]
      have hp := p.2
      have hpow : (σ * τ) ^ p.1 = σ * τ * (σ * τ) ^ (p.1 - 1) := by
        conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega, pow_succ']
      calc
        |homogPartReal β p.1 c| / ((p.1 - 1).factorial : ℝ) * τ ^ p.1
            ≤ (K₀ * σ ^ p.1) / ((p.1 - 1).factorial : ℝ) * τ ^ p.1 := by
              gcongr; exact hb p.1 p.2
        _ = K₀ * (σ * τ) ^ p.1 / ((p.1 - 1).factorial : ℝ) := by rw [mul_pow]; ring
        _ = g p := by dsimp [g]; rw [hpow]; ring
    have htail_le : (∑' p : {p : ℕ // 2 ≤ p},
        (σ * τ) ^ (p.1 - 1) / ((p.1 - 1).factorial : ℝ)) ≤ Real.exp (σ * τ) := by
      have heq1 : (∑' p : {p : ℕ // 2 ≤ p},
          (σ * τ) ^ (p.1 - 1) / ((p.1 - 1).factorial : ℝ)) =
          ∑' q : ℕ, (σ * τ) ^ (q + 1) / ((q + 1).factorial : ℝ) := by rw [← e2.tsum_eq]; rfl
      have hsplit := hexp_sum.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        hexp_tsum] at hsplit
      linarith
    calc
      ‖∑' p : {p : ℕ // 2 ≤ p},
          homogPart β p.1 ((τ : ℂ) • ofRealPi c) / ((p.1 - 1).factorial : ℂ)‖
          ≤ ∑' p : {p : ℕ // 2 ≤ p}, g p := (norm_tsum_le_tsum_norm
              (hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_g)).trans
            (Summable.tsum_le_tsum hle_g (hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_g)
              hg_sum)
      _ = K₀ * σ * τ * ∑' p : {p : ℕ // 2 ≤ p},
            (σ * τ) ^ (p.1 - 1) / ((p.1 - 1).factorial : ℝ) := tsum_mul_left
      _ ≤ K₀ * σ * τ * Real.exp (σ * τ) := mul_le_mul_of_nonneg_left htail_le (by positivity)
  have hBorel_eq : classicalBorelSum H = formalBetaSum β c := by
    let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
    let F : {p : ℕ // 2 ≤ p} → ℝ → ℝ := fun p τ ↦
      Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)
    have hF_int : ∀ p : {p : ℕ // 2 ≤ p}, Integrable (F p) μ := fun p ↦ by
      have heq : F p = fun τ ↦ (homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)) *
          (Real.exp (-τ) * τ ^ (p.1 - 1)) := funext fun τ ↦ by dsimp [F]; ring
      rw [heq]; exact (integral_Ioi_exp_neg_mul_pow (p.1 - 1)).1.const_mul _
    have hF_val : ∀ p : {p : ℕ // 2 ≤ p}, (∫ τ, F p τ ∂μ) = homogPartReal β p.1 c := fun p ↦ by
      have hfac_ne : ((p.1 - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have heq : F p = fun τ ↦ (homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)) *
          (Real.exp (-τ) * τ ^ (p.1 - 1)) := funext fun τ ↦ by dsimp [F]; ring
      rw [heq, integral_const_mul, (integral_Ioi_exp_neg_mul_pow (p.1 - 1)).2]
      field_simp [hfac_ne]
    have hF_norm : ∀ p : {p : ℕ // 2 ≤ p}, (∫ τ, ‖F p τ‖ ∂μ) = |homogPartReal β p.1 c| := fun p ↦ by
      have hfac_pos : (0 : ℝ) < ((p.1 - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcongr : Set.EqOn (fun τ ↦ ‖F p τ‖)
          (fun τ ↦ (|homogPartReal β p.1 c| / ((p.1 - 1).factorial : ℝ)) *
            (Real.exp (-τ) * τ ^ (p.1 - 1))) (Set.Ioi 0) := fun τ hτ ↦ by
        change |Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)| =
          _
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (pow_pos hτ.out _), abs_of_pos hfac_pos]
        ring
      change (∫ τ in Set.Ioi 0, ‖F p τ‖) = _
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        (integral_Ioi_exp_neg_mul_pow (p.1 - 1)).2]
      field_simp [hfac_pos.ne']
    have hF_sum : Summable (fun p : {p : ℕ // 2 ≤ p} ↦ ∫ τ, ‖F p τ‖ ∂μ) := by
      simp_rw [hF_norm]; exact habs_sum
    have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    simp_rw [hF_val] at hhas
    rw [formalBetaSum_def, hhas.tsum_eq, classicalBorelSum_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have hHτ : (H (τ : ℂ)).re = (borelTransform β (ofRealPi (τ • c))).re := by
      dsimp [H]; congr 2; ext i; simp [ofRealPi_apply]
    rw [hHτ, ← borelIntegrand_def, borelIntegrand_eq_tsum]
  have hcons := (consistent_borel_summable hC hk hθ₀ hθ₁ hc hσ₀ hσ₁ isOpen_univ
    (fun _ _ ↦ Set.mem_univ _) hH_diff (fun _ _ ↦ rfl) hH_bound).2.2.2
  rw [hBorel_eq] at hcons
  exact ⟨habs_sum, hsum, hcons⟩

/-- Corollary of Proposition `prop:convcase` under the sufficient $\ell^1$-radius condition
$|\beta(\mathbf{m})| \le K_0 \rho^{-|\mathbf{m}|}$ and $0 < \|\mathbf{c}\|_1 < \rho$. -/
theorem consistent_convergent_of_l1Norm_lt {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ}
    {c : Fin 4 → ℝ} (hc : c ≠ 0) {K₀ ρ : ℝ} (hρ : 0 < ρ) (hcρ : l1Norm c < ρ)
    (hβ : ∀ m : MultiIndex 4, 2 ≤ m.degree → |β m| ≤ K₀ * ρ ^ (-(m.degree : ℤ))) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦ |homogPartReal β p.1 c|) ∧
      Summable (fun p : {p : ℕ // 2 ≤ p} ↦ homogPartReal β p.1 c) ∧
      |summationRule C k θ β c - formalBetaSum β c| ≤
        (K₀ * (l1Norm c / ρ) / (1 - l1Norm c / ρ)) *
          Real.exp (-(1 - l1Norm c / ρ) * cutHeight C k θ c) := by
  have hl1_pos : 0 < l1Norm c := lt_of_lt_of_le (norm_pos_iff.mpr hc) (norm_le_l1Norm c)
  exact consistent_convergent hC hk hθ₀ hθ₁ hc (div_pos hl1_pos hρ) ((div_lt_one hρ).mpr hcρ)
    fun p hp ↦ abs_homogPartReal_le_of_coeff_bound hρ hβ c hp

/-- Evaluation of `formalBetaSum` on `singleMonomialBeta C`:
$B(\mathbf{c}) = C c_0^2 = b_2(\mathbf{c})$. -/
@[simp, grind =]
theorem formalBetaSum_singleMonomialBeta (C : ℝ) (c : Fin 4 → ℝ) :
    formalBetaSum (singleMonomialBeta C) c = C * c 0 ^ 2 := by
  rw [formalBetaSum_def, tsum_eq_single ⟨2, le_rfl⟩]
  · simp [homogPartReal_singleMonomialBeta]
  · intro p hp
    have hne : p.1 ≠ 2 := fun h ↦ hp (Subtype.ext h)
    simp [homogPartReal_singleMonomialBeta, hne]

/-- Theorem 1.2(v) non-regularity on polynomials: even for the single quadratic monomial
`singleMonomialBeta C`, $\mathcal{S} B(\mathbf{c}) \neq B(\mathbf{c})$ whenever $c_0 \neq 0$. -/
theorem summationRule_ne_formalBetaSum_singleMonomialBeta {C : ℝ} (hC : 0 < C) {k : ℕ}
    (hk : 1 ≤ k) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) :
    summationRule C k θ (singleMonomialBeta C) c ≠
      formalBetaSum (singleMonomialBeta C) c := by
  rw [formalBetaSum_singleMonomialBeta]
  simpa [homogPartReal_singleMonomialBeta] using
    summationRule_singleMonomialBeta_ne hC hk hθ₀ hθ₁ hc0

private lemma optimal_tail_bound {C θ θmin x : ℝ} {N : ℕ} (hC : 0 < C)
    (hlam : 0 ≤ lambdaMajorant θ) (hx0 : 0 < x) (hx_le1 : x ≤ 1) (hN1 : 1 ≤ N)
    (hNx_le1 : (N : ℝ) * x ≤ 1) (hN_le_2x : (N : ℝ) ≤ 2 / x) (hN_ge : θmin / x ≤ (N : ℝ)) :
    (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) * x ^ (N + 1) ≤
      (139 * lambdaMajorant θ * x ^ (-(5 : ℝ) / 2) / C) * Real.exp (-θmin / x) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hexp_N : Real.exp (-(N : ℝ)) ≤ Real.exp (-θmin / x) := by
    rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hN_ge)
  have hsqrt_N : Real.sqrt N ≤ Real.sqrt 2 * x ^ (-(1 : ℝ) / 2) := by
    calc
      Real.sqrt N ≤ Real.sqrt (2 / x) := Real.sqrt_le_sqrt hN_le_2x
      _ = Real.sqrt 2 * (Real.sqrt x)⁻¹ := by
          rw [div_eq_mul_inv, Real.sqrt_mul zero_le_two, Real.sqrt_inv]
      _ = Real.sqrt 2 * x ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow x, neg_div, Real.rpow_neg hx0.le]
  have hfac_pow : (N.factorial : ℝ) * x ^ N ≤
      Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * Real.exp (-θmin / x) := by
    have hrpow_N : (N : ℝ) ^ ((N : ℝ) + 1 / 2) = (N : ℝ) ^ N * Real.sqrt N := by
      rw [Real.rpow_add hN_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hpow_le : ((N : ℝ) * x) ^ N ≤ 1 := pow_le_one₀ (by positivity) hNx_le1
    calc
      (N.factorial : ℝ) * x ^ N
          ≤ (Real.exp 1 * ((N : ℝ) ^ N * Real.sqrt N) * Real.exp (-(N : ℝ))) * x ^ N := by
            rw [← hrpow_N]
            exact mul_le_mul_of_nonneg_right (stirling_upper hN1) (pow_nonneg hx0.le N)
      _ = Real.exp 1 * Real.sqrt N * ((N : ℝ) * x) ^ N * Real.exp (-(N : ℝ)) := by
            rw [mul_pow]; ring
      _ ≤ Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * 1 * Real.exp (-θmin / x) := by gcongr
      _ = Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * Real.exp (-θmin / x) := by ring
  have hz3 : x ^ (-3 : ℤ) = x ^ (-3 : ℝ) := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_neg hx0.le]; norm_num
  have hch_le : (Nat.choose (N + 4) 3 : ℝ) ≤ 36 * x ^ (-3 : ℤ) := by
    have hdesc : (6 : ℝ) * (Nat.choose (N + 4) 3 : ℝ) =
        ((N : ℝ) + 4) * ((N : ℝ) + 3) * ((N : ℝ) + 2) := by
      have h1 : 6 * Nat.choose (N + 4) 3 = Nat.descFactorial (N + 4) 3 := by
        simpa [Nat.factorial] using (Nat.descFactorial_eq_factorial_mul_choose (N + 4) 3).symm
      have h2 : Nat.descFactorial (N + 4) 3 = (N + 4) * (N + 3) * (N + 2) := by
        simp [Nat.descFactorial_succ, mul_assoc]; ring
      exact_mod_cast (h1.trans h2)
    have h1x : 1 ≤ 1 / x := (one_le_div hx0).mpr hx_le1
    have hN4 : (N : ℝ) + 4 ≤ 6 / x := by
      calc
        (N : ℝ) + 4 ≤ 2 / x + 4 := by linarith
        _ = 2 * (1 / x) + 4 * 1 := by ring
        _ ≤ 2 * (1 / x) + 4 * (1 / x) := by gcongr
        _ = 6 / x := by ring
    have hpow3 : (6 / x) ^ 3 = 216 * x ^ (-3 : ℤ) := by
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
      norm_num
    have hcube : ((N : ℝ) + 4) ^ 3 ≤ 216 * x ^ (-3 : ℤ) :=
      (pow_le_pow_left₀ (by positivity) hN4 3).trans_eq hpow3
    nlinarith [show ((N : ℝ) + 4) * ((N : ℝ) + 3) * ((N : ℝ) + 2) ≤ ((N : ℝ) + 4) ^ 3 by nlinarith]
  have hrpow_52 : x ^ (-3 : ℤ) * x ^ (-(1 : ℝ) / 2) * x = x ^ (-(5 : ℝ) / 2) := by
    rw [hz3]; conv_lhs => enter [2]; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have h36 : (36 : ℝ) * Real.sqrt 2 * Real.exp 1 ≤ 139 := by
    have hs2 : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.sqrt_nonneg 2]
  calc
    (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) * x ^ (N + 1)
        = (lambdaMajorant θ / C) *
            ((Nat.choose (N + 4) 3 : ℝ) * ((N.factorial : ℝ) * x ^ N) * x) := by
          rw [pow_succ]; ring
    _ ≤ (lambdaMajorant θ / C) *
          ((36 * x ^ (-3 : ℤ)) *
            (Real.exp 1 * (Real.sqrt 2 * x ^ (-(1 : ℝ) / 2)) * Real.exp (-θmin / x)) * x) := by
          gcongr
    _ = (lambdaMajorant θ / C) * (36 * Real.sqrt 2 * Real.exp 1) *
          (x ^ (-3 : ℤ) * x ^ (-(1 : ℝ) / 2) * x) * Real.exp (-θmin / x) := by ring
    _ ≤ (lambdaMajorant θ / C) * 139 * x ^ (-(5 : ℝ) / 2) * Real.exp (-θmin / x) := by
          rw [hrpow_52]; gcongr
    _ = (139 * lambdaMajorant θ * x ^ (-(5 : ℝ) / 2) / C) * Real.exp (-θmin / x) := by ring

/-- Proposition `prop:params` (general two-constant form $0 < C \le C'$): for two parameter pairs
$(k, \vartheta)$ and $(k', \vartheta')$ and two admissible constants $0 < C \le C'$, whenever
$0 < x' := C' \|\mathbf{c}\|_\infty \le \min\{\vartheta_{\min}, 1 - \vartheta_{\max}\}$, the two
summation rules differ by at most
$\frac{2(G(\vartheta_{\max}) + 139 \Lambda(\vartheta_{\max}) (x')^{-5/2})}{C'}
e^{-\vartheta_{\min} / x'}$. -/
theorem summationRule_param_indep_le {C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C')
    {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {θ θ' : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hθ'₀ : 0 < θ') (hθ'₁ : θ' < 1)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c : Fin 4 → ℝ}
    (hx'0 : 0 < C' * ‖c‖)
    (hx' : C' * ‖c‖ ≤
      min (min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
               (θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ)))))
          (1 - max θ θ')) :
    |summationRule C k θ β c - summationRule C' k' θ' β c| ≤
      (2 * (gMajorant (max θ θ') +
          139 * lambdaMajorant (max θ θ') * (C' * ‖c‖) ^ (-(5 : ℝ) / 2)) / C') *
        Real.exp (-min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
                       (θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ)))) / (C' * ‖c‖)) := by
  have hC' : 0 < C' := hC.trans_le hCC'
  have hc : c ≠ 0 := fun h ↦ by simp [h] at hx'0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let x : ℝ := C * ‖c‖
  let x' : ℝ := C' * ‖c‖
  let θk : ℝ := θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))
  let θk' : ℝ := θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ)))
  let θmin : ℝ := min θk θk'
  let θmax : ℝ := max θ θ'
  let T : ℝ := cutHeight C k θ c
  let T' : ℝ := cutHeight C' k' θ' c
  have hx0 : 0 < x := mul_pos hC hc_pos
  have hxx' : x ≤ x' := mul_le_mul_of_nonneg_right hCC' hc_pos.le
  have hθmax₀ : 0 < θmax := hθ₀.trans_le (le_max_left _ _)
  have hθmax₁ : θmax < 1 := max_lt hθ₁ hθ'₁
  have hx'_θmin : x' ≤ θmin := hx'.trans (min_le_left _ _)
  have hx'_1θmax : x' ≤ 1 - θmax := hx'.trans (min_le_right _ _)
  have hx'_le1 : x' ≤ 1 := by linarith
  have hθk_pos : 0 < θk := by positivity
  have hT_ge : θmin / x' ≤ T :=
    (div_le_div_of_nonneg_right (min_le_left _ _) hx'0.le).trans
      ((div_le_div_of_nonneg_left hθk_pos.le hx0 hxx').trans
        (cutHeight_ge_thetaK_div hC hk hθ₀ hc))
  have hT'_ge : θmin / x' ≤ T' :=
    (div_le_div_of_nonneg_right (min_le_right _ _) hx'0.le).trans
      (cutHeight_ge_thetaK_div hC' hk' hθ'₀ hc)
  have hminT_ge1 : 1 ≤ min T T' :=
    ((one_le_div hx'0).mpr hx'_θmin).trans (le_min hT_ge hT'_ge)
  let N : ℕ := Nat.floor (min T T') + 1
  have hN1 : 1 ≤ N := by omega
  have hN_le_min : (N : ℝ) ≤ min T T' + 1 := by
    dsimp [N]; push_cast; linarith [Nat.floor_le (zero_le_one.trans hminT_ge1)]
  have hNT : (N : ℝ) ≤ T + 1 := hN_le_min.trans (by linarith [min_le_left T T'])
  have hNT' : (N : ℝ) ≤ T' + 1 := hN_le_min.trans (by linarith [min_le_right T T'])
  have hN_ge : θmin / x' ≤ (N : ℝ) := by
    have hlt : min T T' < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
    exact (le_min hT_ge hT'_ge).trans hlt.le
  have hβ' : IsAdmissibleCoeff C' β := isAdmissibleCoeff_mono hC.le hCC' hβ
  have hm1 := master_error_bound_unbranched hC hk hθ₀ hθ₁ hβ hc hN1 hNT
  have hm2 := master_error_bound_unbranched hC' hk' hθ'₀ hθ'₁ hβ' hc hN1 hNT'
  have hlam1 := lambdaMajorant_mono hθ₀.le (le_max_left _ _) hθmax₁
  have hlam2 := lambdaMajorant_mono hθ'₀.le (le_max_right _ _) hθmax₁
  have hg1 := gMajorant_mono hθ₀.le (le_max_left _ _) hθmax₁
  have hg2 := gMajorant_mono hθ'₀.le (le_max_right _ _) hθmax₁
  have hlam_nn := lambdaMajorant_nonneg hθmax₀.le hθmax₁
  have hg_nn := gMajorant_nonneg hθmax₀.le hθmax₁
  have hexp_T : Real.exp (-T) ≤ Real.exp (-θmin / x') := by
    rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hT_ge)
  have hexp_T' : Real.exp (-T') ≤ Real.exp (-θmin / x') := by
    rw [neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg hT'_ge)
  have hx_div_C : x ^ (N + 1) / C ≤ x' ^ (N + 1) / C' := by
    have h1 : x ^ (N + 1) / C = C ^ N * ‖c‖ ^ (N + 1) := by
      dsimp [x]; rw [mul_pow, pow_succ']; field_simp [hC.ne']
    have h2 : x' ^ (N + 1) / C' = C' ^ N * ‖c‖ ^ (N + 1) := by
      dsimp [x']; rw [mul_pow, pow_succ']; field_simp [hC'.ne']
    rw [h1, h2]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le hCC' N) (by positivity)
  have hhead1 : (gMajorant θ / C) * x * Real.exp (-T) ≤
      (gMajorant θmax / C') * Real.exp (-θmin / x') := by
    have hxC : (gMajorant θ / C) * x = (gMajorant θ / C') * x' := by
      dsimp [x, x']; field_simp [hC.ne', hC'.ne']
    rw [hxC]
    exact ((mul_le_mul_of_nonneg_right
      (mul_le_mul (div_le_div_of_nonneg_right hg1 hC'.le) hx'_le1 hx'0.le
        (div_nonneg hg_nn hC'.le)) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp_T (by positivity))).trans_eq (by ring)
  have hhead2 : (gMajorant θ' / C') * x' * Real.exp (-T') ≤
      (gMajorant θmax / C') * Real.exp (-θmin / x') :=
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul (div_le_div_of_nonneg_right hg2 hC'.le) hx'_le1 hx'0.le
        (div_nonneg hg_nn hC'.le)) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp_T' (by positivity))).trans_eq (by ring)
  have hx'T' : x' * T' ≤ θ' := mul_norm_mul_cutHeight_le hC' hk' hθ'₀.le c
  have hNx'_le1 : (N : ℝ) * x' ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hNT' hx'0.le, le_max_right θ θ']
  have hN_le_2x' : (N : ℝ) ≤ 2 / x' := by
    have hT'_le : T' ≤ θ' / x' := (le_div_iff₀' hx'0).mpr hx'T'
    calc
      (N : ℝ) ≤ T' + 1 := hNT'
      _ ≤ θ' / x' + 1 := by linarith
      _ ≤ 1 / x' + 1 / x' := add_le_add
          (div_le_div_of_nonneg_right hθ'₁.le hx'0.le) ((one_le_div hx'0).mpr hx'_le1)
      _ = 2 / x' := by ring
  have htail_common := optimal_tail_bound hC' hlam_nn hx'0 hx'_le1 hN1 hNx'_le1 hN_le_2x' hN_ge
  have hcfac_nn : 0 ≤ (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) := by positivity
  have htail1 : (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
      x ^ (N + 1) ≤
      (139 * lambdaMajorant θmax * x' ^ (-(5 : ℝ) / 2) / C') * Real.exp (-θmin / x') := by
    refine (?_ : _ ≤ (lambdaMajorant θmax / C') * (Nat.choose (N + 4) 3 : ℝ) *
      (N.factorial : ℝ) * x' ^ (N + 1)).trans htail_common
    calc
      (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) * x ^ (N + 1)
          = lambdaMajorant θ * ((Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ)) *
              (x ^ (N + 1) / C) := by ring
      _ ≤ lambdaMajorant θmax * ((Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ)) *
            (x' ^ (N + 1) / C') :=
            mul_le_mul (mul_le_mul_of_nonneg_right hlam1 hcfac_nn) hx_div_C (by positivity)
              (mul_nonneg hlam_nn hcfac_nn)
      _ = (lambdaMajorant θmax / C') * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
            x' ^ (N + 1) := by ring
  have htail2 : (lambdaMajorant θ' / C') * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
      x' ^ (N + 1) ≤
      (139 * lambdaMajorant θmax * x' ^ (-(5 : ℝ) / 2) / C') * Real.exp (-θmin / x') :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlam2 hC'.le) (by positivity))
        (by positivity))
      (by positivity)).trans htail_common
  let S_N : ℝ := ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c
  have htri : |summationRule C k θ β c - summationRule C' k' θ' β c| ≤
      |summationRule C k θ β c - S_N| + |summationRule C' k' θ' β c - S_N| := by
    rw [show summationRule C k θ β c - summationRule C' k' θ' β c =
      (summationRule C k θ β c - S_N) - (summationRule C' k' θ' β c - S_N) by ring]
    exact abs_sub _ _
  exact (htri.trans (add_le_add (hm1.trans (add_le_add htail1 hhead1))
    (hm2.trans (add_le_add htail2 hhead2)))).trans_eq (by ring)

/-- Proposition `prop:params` (same admissible constant $C$): independence of the parameter pair
$(k, \vartheta)$ modulo exponentially small terms. -/
theorem summationRule_param_indep {C : ℝ} (hC : 0 < C) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {θ θ' : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hθ'₀ : 0 < θ') (hθ'₁ : θ' < 1)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c : Fin 4 → ℝ}
    (hx0 : 0 < C * ‖c‖)
    (hx : C * ‖c‖ ≤
      min (min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
               (θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ)))))
          (1 - max θ θ')) :
    |summationRule C k θ β c - summationRule C k' θ' β c| ≤
      (2 * (gMajorant (max θ θ') +
          139 * lambdaMajorant (max θ θ') * (C * ‖c‖) ^ (-(5 : ℝ) / 2)) / C) *
        Real.exp (-min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
                       (θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ)))) / (C * ‖c‖)) :=
  summationRule_param_indep_le hC le_rfl hk hk' hθ₀ hθ₁ hθ'₀ hθ'₁ hβ hx0 hx

end Consistency

end Papers.arxiv_2609_29605
