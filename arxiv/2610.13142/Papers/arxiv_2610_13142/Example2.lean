module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.AoIModel
public import Papers.arxiv_2610_13142.Convexity
public import Papers.arxiv_2610_13142.Example2MixingBase
public import Papers.arxiv_2610_13142.Example2TaggedBase
public import PaperLib.Probability.Queueing.MG1BusyTransform
public import TauCeti.Probability.Moments.SampleMean

import PaperLib.Probability.Queueing.LindleyRegeneration
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Example 2: Compact Parameter Space, Z-Estimator, Lemma 7, and Algorithm 1 Recovery

Formalizes Example 2 ($M+M/GI/1$ queue with unknown background Poisson rate) under standard Lean
axioms: $\Theta_\epsilon$ and Lemma 7 (`lem:g_lip_bg`), the $Z$-estimator `\eqref{eq:Psi-d-l}`–
`\eqref{eq:lambda_bg_hat}`, and Algorithm 1 (`alg:background`) recovery burn-in
(`arXiv:2610.13142v1`, Section IV-B and Appendix C).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_13142

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Ma Mb La Lb r : ℝ} (ha₁ : |a₁| ≤ Ma)
    (hb₂ : |b₂| ≤ Mb) (hMa : 0 ≤ Ma) (ha : |a₁ - a₂| ≤ La * r) (hb : |b₁ - b₂| ≤ Lb * r) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Ma * Lb + Mb * La) * r := by
  have h1 := mul_le_mul ha₁ hb (abs_nonneg _) hMa
  have h2 := mul_le_mul ha hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [show a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)

private lemma abs_inv_sub_inv_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |a⁻¹ - b⁻¹| ≤ δ ^ (-2 : ℤ) * |a - b| := by
  have h1 := hδ.trans_le ha; have h2 := hδ.trans_le hb
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [h1.ne', h2.ne'], abs_div,
    abs_sub_comm, abs_of_pos (mul_pos h1 h2), zpow_neg, zpow_two, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

private lemma abs_inv_sq_sub_inv_sq_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |(a ^ 2)⁻¹ - (b ^ 2)⁻¹| ≤ (2 / δ ^ 3) * |a - b| := by
  have h1 := hδ.trans_le ha; have h2 := hδ.trans_le hb
  rw [show (a ^ 2)⁻¹ - (b ^ 2)⁻¹ = (1 / (a * b ^ 2) + 1 / (a ^ 2 * b)) * (b - a) by
    field_simp [h1.ne', h2.ne']; ring, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
  have hle {x y : ℝ} (hx : δ ≤ x) (hy : δ ≤ y) : 1 / (x * y ^ 2) ≤ 1 / δ ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hδ 3)
      (by nlinarith [pow_le_pow_left₀ hδ.le hy 2])
  have ha1 : 1 / (a ^ 2 * b) ≤ 1 / δ ^ 3 := by rw [mul_comm (a ^ 2) b]; exact hle hb ha
  exact (mul_le_mul_of_nonneg_right (add_le_add (hle ha hb) ha1) (abs_nonneg _)).trans_eq
    (by ring)

/-! ### Part 1: Compact Parameter Space $\Theta_\epsilon$ and Lemma 7 (`lem:g_lip_bg`) -/

/-- Compact parameter space $\Theta_\epsilon = [0, 1/\mathbb{E}[H] - \epsilon - \lambda_{\max}]
\subseteq \mathbb{R}^1$ for Example 2 (`arXiv:2610.13142v1`, Section IV-B). -/
noncomputable def bgParamSpace (μH : Measure ℝ) (lamMax ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ | θ 0 ∈ Set.Icc 0 ((∫ h, h ∂μH)⁻¹ - ε - lamMax)}

/-- Unapplied characterization of `bgParamSpace`. -/
theorem bgParamSpace_def (μH : Measure ℝ) (lamMax ε : ℝ) :
    bgParamSpace μH lamMax ε = {θ | θ 0 ∈ Set.Icc 0 ((∫ h, h ∂μH)⁻¹ - ε - lamMax)} := by rfl

/-- Membership characterization for `bgParamSpace`. -/
@[simp] theorem mem_bgParamSpace_iff {μH : Measure ℝ} {lamMax ε : ℝ}
    {θ : EuclideanSpace ℝ (Fin 1)} :
    θ ∈ bgParamSpace μH lamMax ε ↔ θ 0 ∈ Set.Icc 0 ((∫ h, h ∂μH)⁻¹ - ε - lamMax) := by rfl

/-- Compactness of `bgParamSpace μH lamMax ε` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_bgParamSpace (μH : Measure ℝ) (lamMax ε : ℝ) :
    IsCompact (bgParamSpace μH lamMax ε) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))
    (isBounded_iff_forall_norm_le.mpr ⟨|(∫ h, h ∂μH)⁻¹ - ε - lamMax|, fun θ hθ ↦ ?_⟩)
  obtain ⟨h0, h1⟩ := mem_bgParamSpace_iff.mp hθ
  rw [norm_fin1, abs_of_nonneg h0]; exact h1.trans (le_abs_self _)

/-- Inclusion of `bgTrueParam1 lamBg` in `bgParamSpace μH lamMax ε`. -/
theorem bgTrueParam1_mem_bgParamSpace {μH : Measure ℝ} {lamMax ε lamBg : ℝ}
    (hlamBg : 0 ≤ lamBg) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε) :
    bgTrueParam1 lamBg ∈ bgParamSpace μH lamMax ε := by
  rw [mem_bgParamSpace_iff, bgTrueParam1_zero]; exact ⟨hlamBg, by linarith⟩

private lemma bg_mean_pos_of_nonempty {μH : Measure ℝ} (hm1 : 0 < ∫ h, h ∂μH)
    {lamMin lamMax ε : ℝ} (hlamMin : 0 < lamMin) (hε : 0 < ε)
    (hne : (allowableInterval lamMin lamMax ×ˢ bgParamSpace μH lamMax ε).Nonempty) :
    lamMin ≤ lamMax ∧ 0 ≤ (∫ h, h ∂μH)⁻¹ - ε - lamMax ∧
      mg1TrafficIntensity ((∫ h, h ∂μH)⁻¹ - ε - lamMax) μH < 1 := by
  obtain ⟨⟨_, _⟩, hlam₀, hθ₀⟩ := hne
  obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam₀
  obtain ⟨h0, h1⟩ := mem_bgParamSpace_iff.mp hθ₀
  refine ⟨hl.trans hu, h0.trans h1, ?_⟩
  rw [mg1TrafficIntensity_def, sub_mul, sub_mul, inv_mul_cancel₀ hm1.ne']
  nlinarith [mul_pos (by linarith [hl.trans hu] : 0 < ε + lamMax) hm1]

/-- Joint continuity of `Function.uncurry (bgGradReduced μH)` on
`allowableInterval lamMin lamMax ×ˢ bgParamSpace μH lamMax ε`. -/
theorem continuousOn_uncurry_bgGradReduced {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) (hm1 : 0 < ∫ h, h ∂μH)
    {lamMin lamMax ε : ℝ} (hlamMin : 0 < lamMin) (hε : 0 < ε) :
    ContinuousOn (Function.uncurry (bgGradReduced μH))
      (allowableInterval lamMin lamMax ×ˢ bgParamSpace μH lamMax ε) := by
  have hH1 : Integrable id μH := hH2.integrable one_le_two
  let S := allowableInterval lamMin lamMax ×ˢ bgParamSpace μH lamMax ε
  by_cases hne : S.Nonempty
  · obtain ⟨_, _, hrhoMax⟩ := bg_mean_pos_of_nonempty hm1 hlamMin hε hne
    let m₁ := ∫ h, h ∂μH; let lamBgMax := m₁⁻¹ - ε - lamMax
    let T := Set.Icc 0 lamBgMax ×ˢ Set.Icc lamMin lamMax
    have hδ_pos : 0 < 1 - mg1TrafficIntensity lamBgMax μH := sub_pos.mpr hrhoMax
    have hrho_le {l : ℝ} (hl : l ≤ lamBgMax) :
        mg1TrafficIntensity l μH ≤ mg1TrafficIntensity lamBgMax μH := by
      simp only [mg1TrafficIntensity_def]; exact mul_le_mul_of_nonneg_right hl hm1.le
    have hζ_T : ContinuousOn (fun q : ℝ × ℝ ↦ mg1BusyLaplace q.1 μH q.2) T := by
      refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (2 * (m₁ /
          (1 - mg1TrafficIntensity lamBgMax μH)))) fun p hp q hq ↦ ?_).continuousOn
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
      have hb := abs_mg1BusyLaplace_sub_le hsupp hH1 hp.1.1 hq.1.1 (hlamMin.le.trans hp.2.1)
        (hlamMin.le.trans hq.2.1) ((hrho_le hp.1.2).trans_lt hrhoMax)
        ((hrho_le hq.1.2).trans_lt hrhoMax)
      have hq_le : m₁ / (1 - mg1TrafficIntensity p.1 μH) ≤
          m₁ / (1 - mg1TrafficIntensity lamBgMax μH) :=
        div_le_div_of_nonneg_left hm1.le hδ_pos (by linarith [hrho_le hp.1.2])
      have h1 : |p.1 - q.1| ≤ dist p q := Real.dist_eq p.1 q.1 ▸ le_max_left _ _
      have h2 : |p.2 - q.2| ≤ dist p q := Real.dist_eq p.2 q.2 ▸ le_max_right _ _
      exact (hb.trans (mul_le_mul_of_nonneg_right hq_le (by positivity))).trans
        (by nlinarith [div_nonneg hm1.le hδ_pos.le])
    have hswap : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.2 0, p.1)) S :=
      (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd).prodMk
        continuous_fst).continuousOn
    have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.2 0, p.1)) S T := fun _ h ↦
      ⟨mem_bgParamSpace_iff.mp h.2, mem_allowableInterval_iff.mp h.1⟩
    have hζ := hζ_T.comp hswap hmaps
    have hζ' := (continuousOn_mg1BusyLaplaceDeriv1_prod hsupp hH1 hrhoMax hlamMin).comp hswap hmaps
    have hlam := continuous_fst.continuousOn (s := S)
    have hθ0 := ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd).continuousOn (s := S)
    have hlam_ne : ∀ p ∈ S, p.1 ≠ 0 := fun p hp ↦
      (hlamMin.trans_le (mem_allowableInterval_iff.mp hp.1).1).ne'
    have hden1_pos : ∀ p ∈ S, 0 < 1 - (p.1 + p.2 0) * m₁ := fun p hp ↦ by
      have := (mem_allowableInterval_iff.mp hp.1).2; have := (mem_bgParamSpace_iff.mp hp.2).2
      have h1 : 1 - (m₁⁻¹ - ε) * m₁ = ε * m₁ := by rw [sub_mul, inv_mul_cancel₀ hm1.ne']; ring
      have : p.1 + p.2 0 ≤ m₁⁻¹ - ε := by dsimp only [m₁] at *; linarith
      nlinarith [mul_pos hε hm1]
    have hζ_pos : ∀ p ∈ S, 0 < mg1BusyLaplace (p.2 0) μH p.1 := fun p hp ↦
      mg1BusyLaplace_pos hsupp (mem_bgParamSpace_iff.mp hp.2).1
        (hlamMin.trans_le (mem_allowableInterval_iff.mp hp.1).1).le
        (Or.inr (hlamMin.trans_le (mem_allowableInterval_iff.mp hp.1).1))
    have hden1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 - (p.1 + p.2 0) * m₁) S :=
      continuousOn_const.sub ((hlam.add hθ0).mul (continuousOn_const (c := m₁)))
    refine (((((continuousOn_const (c := ∫ h, h ^ 2 ∂μH)).div ((hden1.pow 2).const_mul 2)
        fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hden1_pos p hp).ne')).sub
        ((hθ0.mul (continuousOn_const (c := m₁))).div (hlam.pow 2) fun p hp ↦
          pow_ne_zero 2 (hlam_ne p hp))).sub
        ((continuousOn_const (c := m₁)).div (hlam.mul hζ) fun p hp ↦
          mul_ne_zero (hlam_ne p hp) (hζ_pos p hp).ne')).sub
        ((hden1.div ((hlam.pow 2).mul (hζ.pow 2)) fun p hp ↦
          mul_ne_zero (pow_ne_zero 2 (hlam_ne p hp)) (pow_ne_zero 2 (hζ_pos p hp).ne')).mul
          (hζ.add (hlam.mul hζ')))).congr fun p _ ↦ ?_
    change bgGradReduced μH p.1 p.2 = _; rw [bgGradReduced_apply, bgGradScalar_apply]; rfl
  · change ContinuousOn _ S; rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact continuousOn_empty _

/-- **Lemma 7**: uniform Lipschitz continuity of
$\theta \mapsto `bgGradReduced`\,\mu_H\,\lambda\,\theta$ on `bgParamSpace μH lamMax ε`
across all $\lambda \in [\lambda_{\min}, \lambda_{\max}]$. -/
theorem lem_g_lip_bg {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) (hm1 : 0 < ∫ h, h ∂μH)
    {lamMin lamMax ε : ℝ} (hlamMin : 0 < lamMin) (hε : 0 < ε) :
    ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax,
      ∀ θ₁ ∈ bgParamSpace μH lamMax ε, ∀ θ₂ ∈ bgParamSpace μH lamMax ε,
        |bgGradReduced μH lam θ₁ - bgGradReduced μH lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖ := by
  have hH1 : Integrable id μH := hH2.integrable one_le_two
  let S := allowableInterval lamMin lamMax ×ˢ bgParamSpace μH lamMax ε
  by_cases hne : S.Nonempty
  · obtain ⟨_, hBgMax_nn, hrhoMax⟩ := bg_mean_pos_of_nonempty hm1 hlamMin hε hne
    let m₁ := ∫ h, h ∂μH; let m₂ := ∫ h, h ^ 2 ∂μH; let lamBgMax := m₁⁻¹ - ε - lamMax
    let δ₀ := ε * m₁; let δρ := 1 - mg1TrafficIntensity lamBgMax μH
    let cζ := serviceLaplace μH (m₁⁻¹ - ε)
    have hδ₀ : 0 < δ₀ := mul_pos hε hm1; have hδρ : 0 < δρ := sub_pos.mpr hrhoMax
    have harg_nn : 0 ≤ m₁⁻¹ - ε := by linarith [hBgMax_nn, hlamMin]
    have hcζ : 0 < cζ := serviceLaplace_pos hsupp harg_nn
    let Lζ := m₁ / δρ; let Lζ' := ((4 / lamMin ^ 2) / δρ + m₁ ^ 2) / δρ ^ 2
    let L₁ := (|m₂| / 2) * (2 / δ₀ ^ 3) * m₁; let L₂ := m₁ / lamMin ^ 2
    let L₃ := (m₁ / lamMin) * (cζ ^ (-2 : ℤ) * Lζ); let M₄ := 1 + |lamMax| * Lζ
    let Lnum := Lζ + |lamMax| * Lζ' + M₄ * m₁
    let L₄ := (M₄ * (2 / cζ ^ 3 * Lζ) + cζ ^ (-2 : ℤ) * Lnum) / lamMin ^ 2
    refine ⟨L₁ + L₂ + L₃ + L₄ + 1, by positivity, fun lam hlam θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
    obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
    obtain ⟨h10, h11⟩ := mem_bgParamSpace_iff.mp hθ₁
    obtain ⟨h20, h21⟩ := mem_bgParamSpace_iff.mp hθ₂
    have hlam_pos := hlamMin.trans_le hl
    have hnorm : |θ₁ 0 - θ₂ 0| = ‖θ₁ - θ₂‖ := (norm_fin1 (θ₁ - θ₂)).symm
    have hrho_le {l : ℝ} (hlb : l ≤ lamBgMax) :
        mg1TrafficIntensity l μH ≤ mg1TrafficIntensity lamBgMax μH := by
      simp only [mg1TrafficIntensity_def]; exact mul_le_mul_of_nonneg_right hlb hm1.le
    have hden_ge {l : ℝ} (hl1 : l ≤ lamBgMax) : δ₀ ≤ 1 - (lam + l) * m₁ := by
      have : lam + l ≤ m₁⁻¹ - ε := by dsimp only [lamBgMax] at hl1; linarith
      have : δ₀ = 1 - (m₁⁻¹ - ε) * m₁ := by
        dsimp only [δ₀]; rw [sub_mul, inv_mul_cancel₀ hm1.ne']; ring
      nlinarith [hm1]
    have hcζ_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ lamBgMax) : cζ ≤ mg1BusyLaplace l μH lam := by
      rw [mg1BusyLaplace_fixedPoint hsupp hl0 hlam_pos.le (Or.inr hlam_pos)]
      have hm := mg1BusyLaplace_mem_Icc l μH lam
      refine antitoneOn_serviceLaplace hsupp
        (add_nonneg hlam_pos.le (mul_nonneg hl0 (sub_nonneg.mpr hm.2))) harg_nn ?_
      have := mul_le_of_le_one_right hl0 (by linarith [hm.1] : 1 - mg1BusyLaplace l μH lam ≤ 1)
      dsimp only [lamBgMax] at hl1; linarith
    have hζ'_abs {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ lamBgMax) :
        |mg1BusyLaplaceDeriv1 l μH lam| ≤ Lζ := by
      rw [mg1BusyLaplaceDeriv1_apply]
      have hnum := abs_serviceLaplaceDeriv1_le hsupp hH1 (add_nonneg hlam_pos.le
        (mul_nonneg hl0 (sub_nonneg.mpr (mg1BusyLaplace_mem_Icc l μH lam).2)))
      have hden : δρ ≤
          1 + l * serviceLaplaceDeriv1 μH (lam + l * (1 - mg1BusyLaplace l μH lam)) := by
        have := (abs_le.mp hnum).1; have htr := hrho_le hl1
        simp only [mg1TrafficIntensity_def] at htr; dsimp only [δρ]; rw [mg1TrafficIntensity_def]
        nlinarith
      rw [abs_div, abs_of_pos (hδρ.trans_le hden)]; exact div_le_div₀ hm1.le hnum hδρ hden
    let d₁ := 1 - (lam + θ₁ 0) * m₁; let d₂ := 1 - (lam + θ₂ 0) * m₁
    let ζ₁ := mg1BusyLaplace (θ₁ 0) μH lam; let ζ₂ := mg1BusyLaplace (θ₂ 0) μH lam
    let ζ'₁ := mg1BusyLaplaceDeriv1 (θ₁ 0) μH lam; let ζ'₂ := mg1BusyLaplaceDeriv1 (θ₂ 0) μH lam
    have hd_diff : |d₁ - d₂| ≤ m₁ * ‖θ₁ - θ₂‖ := by
      rw [show d₁ - d₂ = -m₁ * (θ₁ 0 - θ₂ 0) by dsimp [d₁, d₂]; ring,
        abs_mul, abs_neg, abs_of_pos hm1, hnorm]
    have hζ_diff : |ζ₁ - ζ₂| ≤ Lζ * ‖θ₁ - θ₂‖ := by
      have hb := abs_mg1BusyLaplace_sub_le hsupp hH1 h10 h20 hlam_pos.le hlam_pos.le
        ((hrho_le h11).trans_lt hrhoMax) ((hrho_le h21).trans_lt hrhoMax)
      simp only [sub_self, abs_zero, zero_add] at hb
      have hq : m₁ / (1 - mg1TrafficIntensity (θ₁ 0) μH) ≤ Lζ :=
        div_le_div_of_nonneg_left hm1.le hδρ (by dsimp [δρ]; linarith [hrho_le h11])
      exact hb.trans ((mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans_eq (by rw [hnorm]))
    have hζ'_diff : |ζ'₁ - ζ'₂| ≤ Lζ' * ‖θ₁ - θ₂‖ :=
      (abs_mg1BusyLaplaceDeriv1_sub_le_left hsupp hH1 hrhoMax hlamMin hl
        ⟨h10, h11⟩ ⟨h20, h21⟩).trans_eq (by rw [hnorm])
    have ht1 : |m₂ / (2 * d₁ ^ 2) - m₂ / (2 * d₂ ^ 2)| ≤ L₁ * ‖θ₁ - θ₂‖ := by
      rw [show m₂ / (2 * d₁ ^ 2) - m₂ / (2 * d₂ ^ 2) = (m₂ / 2) * ((d₁ ^ 2)⁻¹ - (d₂ ^ 2)⁻¹) by
        simp only [div_eq_mul_inv, mul_inv]; ring, abs_mul, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left ((abs_inv_sq_sub_inv_sq_le hδ₀ (hden_ge h11)
        (hden_ge h21)).trans (mul_le_mul_of_nonneg_left hd_diff (by positivity)))
        (by positivity)).trans_eq (by dsimp [L₁]; ring)
    have ht2 : |(θ₁ 0 * m₁) / lam ^ 2 - (θ₂ 0 * m₁) / lam ^ 2| ≤ L₂ * ‖θ₁ - θ₂‖ := by
      rw [show (θ₁ 0 * m₁) / lam ^ 2 - (θ₂ 0 * m₁) / lam ^ 2 = ((θ₁ 0 - θ₂ 0) * m₁) / lam ^ 2 by
        ring, abs_div, abs_mul, abs_of_pos hm1, abs_of_pos (sq_pos_of_pos hlam_pos), hnorm]
      exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlamMin)
        (pow_le_pow_left₀ hlamMin.le hl 2)).trans_eq (by dsimp [L₂]; ring)
    have ht3 : |m₁ / (lam * ζ₁) - m₁ / (lam * ζ₂)| ≤ L₃ * ‖θ₁ - θ₂‖ := by
      rw [show m₁ / (lam * ζ₁) - m₁ / (lam * ζ₂) = (m₁ / lam) * (ζ₁⁻¹ - ζ₂⁻¹) by ring,
        abs_mul, abs_div, abs_of_pos hm1, abs_of_pos hlam_pos]
      have hinv := (abs_inv_sub_inv_le hcζ (hcζ_le h10 h11) (hcζ_le h20 h21)).trans
        ((mul_le_mul_of_nonneg_left hζ_diff (zpow_nonneg hcζ.le _)).trans_eq (mul_assoc _ _ _).symm)
      exact (mul_le_mul (div_le_div_of_nonneg_left hm1.le hlamMin hl) hinv (abs_nonneg _)
        (by positivity)).trans_eq (by dsimp [L₃]; ring)
    have ht4 : |(d₁ / (lam ^ 2 * ζ₁ ^ 2)) * (ζ₁ + lam * ζ'₁) -
        (d₂ / (lam ^ 2 * ζ₂ ^ 2)) * (ζ₂ + lam * ζ'₂)| ≤ L₄ * ‖θ₁ - θ₂‖ := by
      have hd₁ : |d₁| ≤ 1 := by rw [abs_of_pos (hδ₀.trans_le (hden_ge h11))]; nlinarith [hm1]
      have hlam_abs : |lam| ≤ |lamMax| := by
        rw [abs_of_pos hlam_pos, abs_of_pos (hlam_pos.trans_le hu)]; exact hu
      have hlin_abs {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ lamBgMax) :
          |mg1BusyLaplace l μH lam + lam * mg1BusyLaplaceDeriv1 l μH lam| ≤ M₄ :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul]; have hm := mg1BusyLaplace_mem_Icc l μH lam
          exact add_le_add ((abs_of_nonneg hm.1).symm ▸ hm.2)
            (mul_le_mul hlam_abs (hζ'_abs hl0 hl1) (abs_nonneg _) (abs_nonneg _))
      have hlin_diff : |(ζ₁ + lam * ζ'₁) - (ζ₂ + lam * ζ'₂)| ≤
          (Lζ + |lamMax| * Lζ') * ‖θ₁ - θ₂‖ := by
        rw [show (ζ₁ + lam * ζ'₁) - (ζ₂ + lam * ζ'₂) = (ζ₁ - ζ₂) + lam * (ζ'₁ - ζ'₂) by ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        nlinarith [mul_le_mul hlam_abs hζ'_diff (abs_nonneg _) (abs_nonneg _)]
      have hnum : |d₁ * (ζ₁ + lam * ζ'₁) - d₂ * (ζ₂ + lam * ζ'₂)| ≤ Lnum * ‖θ₁ - θ₂‖ :=
        (abs_mul_sub_mul_le (Ma := 1) (Mb := M₄) (La := m₁) (Lb := Lζ + |lamMax| * Lζ')
          hd₁ (hlin_abs h20 h21) zero_le_one hd_diff hlin_diff).trans_eq (by dsimp [Lnum]; ring)
      have hinv_abs : |(ζ₂ ^ 2)⁻¹| ≤ cζ ^ (-2 : ℤ) := by
        rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos (hcζ.trans_le (hcζ_le h20 h21)))),
          zpow_neg, zpow_two, ← sq]
        exact inv_anti₀ (sq_pos_of_pos hcζ) (pow_le_pow_left₀ hcζ.le (hcζ_le h20 h21) 2)
      have hinv_diff : |(ζ₁ ^ 2)⁻¹ - (ζ₂ ^ 2)⁻¹| ≤ (2 / cζ ^ 3 * Lζ) * ‖θ₁ - θ₂‖ :=
        (abs_inv_sq_sub_inv_sq_le hcζ (hcζ_le h10 h11) (hcζ_le h20 h21)).trans
          ((mul_le_mul_of_nonneg_left hζ_diff (by positivity)).trans_eq (mul_assoc _ _ _).symm)
      have hnum_abs : |d₁ * (ζ₁ + lam * ζ'₁)| ≤ M₄ := by
        rw [abs_mul]; exact (mul_le_mul hd₁ (hlin_abs h10 h11) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul M₄)
      have hprod := abs_mul_sub_mul_le (Ma := M₄) (Mb := cζ ^ (-2 : ℤ)) (La := Lnum)
        (Lb := 2 / cζ ^ 3 * Lζ) hnum_abs hinv_abs (by positivity) hnum hinv_diff
      rw [show (d₁ / (lam ^ 2 * ζ₁ ^ 2)) * (ζ₁ + lam * ζ'₁) -
          (d₂ / (lam ^ 2 * ζ₂ ^ 2)) * (ζ₂ + lam * ζ'₂) =
          ((d₁ * (ζ₁ + lam * ζ'₁)) * (ζ₁ ^ 2)⁻¹ - (d₂ * (ζ₂ + lam * ζ'₂)) * (ζ₂ ^ 2)⁻¹) /
            lam ^ 2 by ring, abs_div, abs_of_pos (sq_pos_of_pos hlam_pos)]
      exact ((div_le_div_of_nonneg_right hprod (sq_nonneg lam)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlamMin)
          (pow_le_pow_left₀ hlamMin.le hl 2))).trans_eq (by dsimp [L₄]; ring)
    rw [show bgGradReduced μH lam θ₁ - bgGradReduced μH lam θ₂ =
        (m₂ / (2 * d₁ ^ 2) - m₂ / (2 * d₂ ^ 2)) - ((θ₁ 0 * m₁) / lam ^ 2 - (θ₂ 0 * m₁) / lam ^ 2) -
          (m₁ / (lam * ζ₁) - m₁ / (lam * ζ₂)) - ((d₁ / (lam ^ 2 * ζ₁ ^ 2)) * (ζ₁ + lam * ζ'₁) -
            (d₂ / (lam ^ 2 * ζ₂ ^ 2)) * (ζ₂ + lam * ζ'₂)) by
      simp only [bgGradReduced_apply, bgGradScalar_apply]
      dsimp only [m₁, m₂, d₁, d₂, ζ₁, ζ₂, ζ'₁, ζ'₂]; ring]
    have h12 := (abs_sub _ _).trans (add_le_add ht1 ht2)
    have h123 := (abs_sub _ _).trans (add_le_add h12 ht3)
    have h1234 := (abs_sub _ _).trans (add_le_add h123 ht4)
    have hnn := norm_nonneg (θ₁ - θ₂); linarith
  · exact ⟨1, zero_lt_one, fun lam hlam θ₁ hθ₁ _ _ ↦ False.elim (hne ⟨⟨lam, θ₁⟩, hlam, hθ₁⟩)⟩

/-- Alias for `lem_g_lip_bg` matching the `fcfs_g_lip` naming convention. -/
theorem bg_g_lip {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) (hm1 : 0 < ∫ h, h ∂μH)
    {lamMin lamMax ε : ℝ} (hlamMin : 0 < lamMin) (hε : 0 < ε) :
    ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax,
      ∀ θ₁ ∈ bgParamSpace μH lamMax ε, ∀ θ₂ ∈ bgParamSpace μH lamMax ε,
        |bgGradReduced μH lam θ₁ - bgGradReduced μH lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖ :=
  lem_g_lip_bg hsupp hH2 hm1 hlamMin hε

/-! ### Part 2: Z-Estimator (`\eqref{eq:Psi-d-l}`, `\eqref{eq:lambda_bg_estimator}`) -/

/-- Individual estimating score $\psi(\delta; \ell) = 1 - (\lambda + \ell)\mathbb{E}[H] -
e^{-(\lambda + \ell)\delta}$ in `\eqref{eq:Psi-d-l}`. -/
noncomputable def bgPsiEst (μH : Measure ℝ) (lam δ l : ℝ) : ℝ :=
  1 - (lam + l) * ∫ h, h ∂μH - Real.exp (-((lam + l) * δ))

/-- Unapplied characterization of `bgPsiEst`. -/
theorem bgPsiEst_def (μH : Measure ℝ) (lam δ : ℝ) :
    bgPsiEst μH lam δ =
      fun l ↦ 1 - (lam + l) * ∫ h, h ∂μH - Real.exp (-((lam + l) * δ)) := by rfl

/-- Pointwise evaluation of `bgPsiEst`. -/
@[simp] theorem bgPsiEst_apply (μH : Measure ℝ) (lam δ l : ℝ) :
    bgPsiEst μH lam δ l = 1 - (lam + l) * ∫ h, h ∂μH - Real.exp (-((lam + l) * δ)) := by rfl

/-- Empirical estimating equation $\Psi_n(\ell) = \frac{1}{n}\sum_{i=1}^n \psi(D_i; \ell)$
in `\eqref{eq:lambda_bg_estimator}`. -/
noncomputable def bgEmpPsi (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) (l : ℝ) : ℝ :=
  TauCeti.finiteMean ℝ (fun i ↦ bgPsiEst μH lam (D i) l)

/-- Unapplied characterization of `bgEmpPsi`. -/
theorem bgEmpPsi_def (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    bgEmpPsi μH lam D = fun l ↦ TauCeti.finiteMean ℝ (fun i ↦ bgPsiEst μH lam (D i) l) := by rfl

/-- Pointwise evaluation of `bgEmpPsi`. -/
@[simp] theorem bgEmpPsi_apply (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) (l : ℝ) :
    bgEmpPsi μH lam D l = TauCeti.finiteMean ℝ
      (fun i ↦ 1 - (lam + l) * ∫ h, h ∂μH - Real.exp (-((lam + l) * D i))) := by rfl

/-- Expanded form of `bgEmpPsi` for `0 < n`. -/
theorem bgEmpPsi_eq_one_sub (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (hn : 0 < n)
    (D : Fin n → ℝ) (l : ℝ) :
    bgEmpPsi μH lam D l = 1 - (lam + l) * ∫ h, h ∂μH -
      TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-((lam + l) * D i))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [bgEmpPsi_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hn_ne]

/-- Joint continuity of `(lam, D, l) ↦ bgEmpPsi μH lam D l` on `ℝ × (Fin n → ℝ) × ℝ`. -/
theorem continuous_bgEmpPsi_prod (μH : Measure ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) × ℝ ↦ bgEmpPsi μH p.1 p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × (Fin n → ℝ) × ℝ ↦ bgEmpPsi μH p.1 p.2.1 p.2.2) = fun p ↦ (n : ℝ)⁻¹ *
      ∑ i : Fin n, (1 - (p.1 + p.2.2) * ∫ h, h ∂μH - Real.exp (-((p.1 + p.2.2) * p.2.1 i))) by
    ext p; simp [bgEmpPsi_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  have hi : Continuous (fun p : ℝ × (Fin n → ℝ) × ℝ ↦ p.2.1 i) :=
    (continuous_apply i).comp continuous_snd.fst
  exact (continuous_const.sub ((continuous_fst.add continuous_snd.snd).mul continuous_const)).sub
    (Real.continuous_exp.comp ((continuous_fst.add continuous_snd.snd).mul hi).neg)

/-- Continuity of `l ↦ bgEmpPsi μH lam D l` for fixed `lam` and `D`. -/
theorem continuous_bgEmpPsi (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    Continuous (bgEmpPsi μH lam D) := (continuous_bgEmpPsi_prod μH n).comp
  (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- Root identity `\eqref{eq:solution-neg-lmd}`: $\Psi_n(-\lambda) = 0$. -/
theorem bgEmpPsi_neg_lam (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    bgEmpPsi μH lam D (-lam) = 0 := by simp [bgEmpPsi_apply, TauCeti.finiteMean_eq_inv_smul_sum]

/-- Right-boundary strict negativity `\eqref{eq:neg-at-right-boundary-lmd}`:
$\Psi_n(1/\mathbb{E}[H] - \lambda) < 0$ whenever `0 < n` and `0 < ∫ h, h ∂μH`. -/
theorem bgEmpPsi_right_neg {μH : Measure ℝ} (hm1 : 0 < ∫ h, h ∂μH) (lam : ℝ) {n : ℕ}
    (hn : 0 < n) (D : Fin n → ℝ) : bgEmpPsi μH lam D ((∫ h, h ∂μH)⁻¹ - lam) < 0 := by
  rw [bgEmpPsi_eq_one_sub μH lam hn D, add_sub_cancel, inv_mul_cancel₀ hm1.ne', sub_self, zero_sub]
  have hm : 0 < TauCeti.finiteMean ℝ (fun i ↦ Real.exp (-((∫ h, h ∂μH)⁻¹ * D i))) := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
      (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  linarith

private lemma bgPsiEst_comb {lam c x y a b : ℝ} (hab : a + b = 1) :
    a * (-((lam + x) * c)) + b * (-((lam + y) * c)) = -((lam + (a * x + b * y)) * c) ∧
      1 - (lam + (a * x + b * y)) * c = a * (1 - (lam + x) * c) + b * (1 - (lam + y) * c) :=
  ⟨by linear_combination -c * lam * hab, by linear_combination (c * lam - 1) * hab⟩

private lemma bgPsiEst_concave (μH : Measure ℝ) (lam δ : ℝ) :
    ConcaveOn ℝ Set.univ (bgPsiEst μH lam δ) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
  have hlin := (bgPsiEst_comb (lam := lam) (c := ∫ h, h ∂μH) (x := x) (y := y) hab).2
  have hexp := convexOn_exp.2 (Set.mem_univ (-((lam + x) * δ)))
    (Set.mem_univ (-((lam + y) * δ))) ha hb hab
  simp only [smul_eq_mul, (bgPsiEst_comb (lam := lam) (c := δ) (x := x) (y := y) hab).1] at hexp
  simp only [bgPsiEst_apply, smul_eq_mul]; linarith⟩

private lemma bgPsiEst_strictConcave {μH : Measure ℝ} {lam δ : ℝ} (hδ : 0 < δ) :
    StrictConcaveOn ℝ Set.univ (bgPsiEst μH lam δ) :=
  ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hne : -((lam + x) * δ) ≠ -((lam + y) * δ) := fun e ↦
      hxy (by have := mul_right_cancel₀ hδ.ne' (neg_inj.mp e); linarith)
    have hlin := (bgPsiEst_comb (lam := lam) (c := ∫ h, h ∂μH) (x := x) (y := y) hab).2
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (-((lam + x) * δ)))
      (Set.mem_univ (-((lam + y) * δ))) hne ha hb hab
    simp only [smul_eq_mul, (bgPsiEst_comb (lam := lam) (c := δ) (x := x) (y := y) hab).1] at hexp
    simp only [bgPsiEst_apply, smul_eq_mul]; linarith⟩

/-- Concavity of `l ↦ bgEmpPsi μH lam D l` on `ℝ`. -/
theorem concaveOn_bgEmpPsi (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    ConcaveOn ℝ Set.univ (bgEmpPsi μH lam D) := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
  simp only [smul_eq_mul, bgEmpPsi_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  have hs := Finset.univ.sum_le_sum fun i _ ↦
    (bgPsiEst_concave μH lam (D i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq' (by ring)⟩

/-- Whenever `0 ≤ bgEmpPsi μH lam D 0` for nonnegative delays `D` with `0 < n`, `0 < lam`, and
`0 < ∫ h, h ∂μH`, at least one sample delay `D i` is strictly positive. -/
theorem exists_pos_of_bgEmpPsi_zero_nonneg {μH : Measure ℝ} (hm1 : 0 < ∫ h, h ∂μH)
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 0 < n) {D : Fin n → ℝ}
    (hD : ∀ i, 0 ≤ D i) (h0 : 0 ≤ bgEmpPsi μH lam D 0) : ∃ i : Fin n, 0 < D i := by
  by_contra hnot; push Not at hnot
  have hz : ∀ i : Fin n, D i = 0 := fun i ↦ le_antisymm (hnot i) (hD i)
  have hpsi0 : bgEmpPsi μH lam D 0 = -(lam * ∫ h, h ∂μH) := by
    rw [bgEmpPsi_eq_one_sub μH lam hn D 0]
    simp [hz, TauCeti.finiteMean_eq_inv_smul_sum, Nat.cast_ne_zero.mpr hn.ne']
  linarith [mul_pos hlam hm1]

/-- Strict concavity of `l ↦ bgEmpPsi μH lam D l` on `ℝ` whenever at least one `D i > 0`. -/
theorem strictConcaveOn_bgEmpPsi_of_exists_pos (μH : Measure ℝ) (lam : ℝ) {n : ℕ}
    {D : Fin n → ℝ} (hpos : ∃ i : Fin n, 0 < D i) :
    StrictConcaveOn ℝ Set.univ (bgEmpPsi μH lam D) := by
  obtain ⟨i₀, hi₀⟩ := hpos; refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, bgEmpPsi_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  have hs := Finset.sum_lt_sum
    (fun i _ ↦ (bgPsiEst_concave μH lam (D i)).2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab)
    ⟨i₀, Finset.mem_univ i₀,
      (bgPsiEst_strictConcave hi₀).2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab⟩
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact (mul_lt_mul_of_pos_left hs (inv_pos.mpr (Nat.cast_pos.mpr (Fin.pos i₀)))).trans_eq'
    (by ring)

private lemma secant_weights {lam z w : ℝ} (hden : 0 < w + lam) :
    (w - z) / (w + lam) + (z + lam) / (w + lam) = 1 ∧
      ((w - z) / (w + lam)) * (-lam) + ((z + lam) / (w + lam)) * w = z :=
  ⟨by field_simp [hden.ne']; ring, by field_simp [hden.ne']; ring⟩

private lemma bgEmpPsi_secant_nonneg {μH : Measure ℝ} {lam : ℝ} {n : ℕ} {D : Fin n → ℝ}
    {z w : ℝ} (hz : -lam ≤ z) (hzw : z ≤ w) (hw : -lam < w)
    (hfw : 0 ≤ bgEmpPsi μH lam D w) : 0 ≤ bgEmpPsi μH lam D z := by
  have hden : 0 < w + lam := by linarith
  have hb : 0 ≤ (z + lam) / (w + lam) := div_nonneg (by linarith) hden.le
  obtain ⟨hab, hcomb⟩ := secant_weights (z := z) hden
  have hc := (concaveOn_bgEmpPsi μH lam D).2 (Set.mem_univ (-lam)) (Set.mem_univ w)
    (div_nonneg (sub_nonneg.mpr hzw) hden.le) hb hab
  simp only [smul_eq_mul, hcomb, bgEmpPsi_neg_lam, mul_zero, zero_add] at hc
  exact (mul_nonneg hb hfw).trans hc

private lemma bgEmpPsi_secant_pos {μH : Measure ℝ} {lam : ℝ} {n : ℕ} {D : Fin n → ℝ}
    (hpos : ∃ i : Fin n, 0 < D i) {z w : ℝ} (hz : -lam < z) (hzw : z < w)
    (hfw : 0 ≤ bgEmpPsi μH lam D w) : 0 < bgEmpPsi μH lam D z := by
  have hden : 0 < w + lam := by linarith
  have hb : 0 < (z + lam) / (w + lam) := div_pos (by linarith) hden
  obtain ⟨hab, hcomb⟩ := secant_weights (z := z) hden
  have hc := (strictConcaveOn_bgEmpPsi_of_exists_pos μH lam hpos).2 (Set.mem_univ (-lam))
    (Set.mem_univ w) (by linarith) (div_pos (sub_pos.mpr hzw) hden) hb hab
  simp only [smul_eq_mul, hcomb, bgEmpPsi_neg_lam, mul_zero, zero_add] at hc
  exact (mul_nonneg hb.le hfw).trans_lt hc

/-- Existence and uniqueness of the root in `[0, 1/E[H] - lam)` of the empirical estimating
equation `\eqref{eq:lambda_bg_estimator}` whenever `0 ≤ bgEmpPsi μH lam D 0`. -/
theorem existsUnique_bgEmpPsi_eq_zero {μH : Measure ℝ} {lam : ℝ} {n : ℕ} (hn : 0 < n)
    (hlam : 0 < lam) (hm1 : 0 < ∫ h, h ∂μH) (hrho : lam * ∫ h, h ∂μH < 1) {D : Fin n → ℝ}
    (hD : ∀ i, 0 ≤ D i) (h0 : 0 ≤ bgEmpPsi μH lam D 0) :
    ∃! l : ℝ, l ∈ Set.Ico 0 ((∫ h, h ∂μH)⁻¹ - lam) ∧ bgEmpPsi μH lam D l = 0 := by
  have hR : 0 < (∫ h, h ∂μH)⁻¹ - lam := by rw [sub_pos, ← one_div, lt_div_iff₀ hm1]; exact hrho
  have hposD := exists_pos_of_bgEmpPsi_zero_nonneg hm1 hlam hn hD h0
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ :
      ∃ l ∈ Set.Ico 0 ((∫ h, h ∂μH)⁻¹ - lam), bgEmpPsi μH lam D l = 0 := by
    rcases h0.eq_or_lt with he | hp
    · exact ⟨0, ⟨le_rfl, hR⟩, he.symm⟩
    · obtain ⟨l, hm, he⟩ := intermediate_value_Icc' hR.le
        (continuous_bgEmpPsi μH lam D).continuousOn ⟨(bgEmpPsi_right_neg hm1 lam hn D).le, hp.le⟩
      exact ⟨l, ⟨hm.1, lt_of_le_of_ne hm.2 fun e ↦ by
        have := bgEmpPsi_right_neg hm1 lam hn D; rw [e] at he; linarith⟩, he⟩
  refine ⟨l₀, ⟨hl₀_mem, hl₀_eq⟩, fun l ⟨hl_mem, hl_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy l l₀ with hlt | rfl | hgt
  · linarith [bgEmpPsi_secant_pos hposD (by linarith [hl_mem.1]) hlt hl₀_eq.ge]
  · rfl
  · linarith [bgEmpPsi_secant_pos hposD (by linarith [hl₀_mem.1]) hgt hl_eq.ge]

/-- Untruncated $Z$-estimator `\eqref{eq:lambda_bg_hat}` returning the unique root in
`[0, 1/E[H] - lam)` when `0 ≤ bgEmpPsi μH lam D 0` (and `0` otherwise). -/
noncomputable def bgRawEstimator (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) : ℝ :=
  @dite ℝ (0 < n ∧ 0 < lam ∧ 0 < ∫ h, h ∂μH ∧ lam * ∫ h, h ∂μH < 1 ∧ (∀ i, 0 ≤ D i) ∧
      0 ≤ bgEmpPsi μH lam D 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_bgEmpPsi_eq_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2).exists) (fun _ ↦ 0)

/-- Definitional unfolding of `bgRawEstimator`. -/
theorem bgRawEstimator_def (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    bgRawEstimator μH lam D =
      @dite ℝ (0 < n ∧ 0 < lam ∧ 0 < ∫ h, h ∂μH ∧ lam * ∫ h, h ∂μH < 1 ∧ (∀ i, 0 ≤ D i) ∧
          0 ≤ bgEmpPsi μH lam D 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_bgEmpPsi_eq_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1
          h.2.2.2.2.1 h.2.2.2.2.2).exists) (fun _ ↦ 0) := by rfl

private lemma bgRawEstimator_spec {μH : Measure ℝ} {lam : ℝ} {n : ℕ} {D : Fin n → ℝ}
    (h : 0 < n ∧ 0 < lam ∧ 0 < ∫ h, h ∂μH ∧ lam * ∫ h, h ∂μH < 1 ∧ (∀ i, 0 ≤ D i) ∧
      0 ≤ bgEmpPsi μH lam D 0) :
    bgRawEstimator μH lam D ∈ Set.Ico 0 ((∫ h, h ∂μH)⁻¹ - lam) ∧
      bgEmpPsi μH lam D (bgRawEstimator μH lam D) = 0 := by
  rw [bgRawEstimator_def, dite_eq_left h]
  exact Classical.choose_spec (existsUnique_bgEmpPsi_eq_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.1 h.2.2.2.2.2).exists

/-- Nonnegativity of `bgRawEstimator μH lam D`. -/
theorem bgRawEstimator_nonneg (μH : Measure ℝ) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    0 ≤ bgRawEstimator μH lam D := by
  by_cases h : 0 < n ∧ 0 < lam ∧ 0 < ∫ h, h ∂μH ∧ lam * ∫ h, h ∂μH < 1 ∧ (∀ i, 0 ≤ D i) ∧
      0 ≤ bgEmpPsi μH lam D 0
  · exact (bgRawEstimator_spec h).1.1
  · rw [bgRawEstimator_def, dite_eq_right h]

/-- Strict upper bound `bgRawEstimator μH lam D < (∫ h, h ∂μH)⁻¹ - lam` under subcriticality. -/
theorem bgRawEstimator_lt {μH : Measure ℝ} {lam : ℝ} (hm1 : 0 < ∫ h, h ∂μH)
    (hrho : lam * ∫ h, h ∂μH < 1) {n : ℕ} (D : Fin n → ℝ) :
    bgRawEstimator μH lam D < (∫ h, h ∂μH)⁻¹ - lam := by
  by_cases h : 0 < n ∧ 0 < lam ∧ 0 < ∫ h, h ∂μH ∧ lam * ∫ h, h ∂μH < 1 ∧ (∀ i, 0 ≤ D i) ∧
      0 ≤ bgEmpPsi μH lam D 0
  · exact (bgRawEstimator_spec h).1.2
  · rw [bgRawEstimator_def, dite_eq_right h, sub_pos, ← one_div, lt_div_iff₀ hm1]; exact hrho

/-- Root property `bgEmpPsi μH lam D (bgRawEstimator μH lam D) = 0`. -/
theorem bgEmpPsi_bgRawEstimator_eq_zero {μH : Measure ℝ} {lam : ℝ} {n : ℕ} (hn : 0 < n)
    (hlam : 0 < lam) (hm1 : 0 < ∫ h, h ∂μH) (hrho : lam * ∫ h, h ∂μH < 1) {D : Fin n → ℝ}
    (hD : ∀ i, 0 ≤ D i) (h0 : 0 ≤ bgEmpPsi μH lam D 0) :
    bgEmpPsi μH lam D (bgRawEstimator μH lam D) = 0 :=
  (bgRawEstimator_spec ⟨hn, hlam, hm1, hrho, hD, h0⟩).2

/-- Default zero value of `bgRawEstimator` when `bgEmpPsi μH lam D 0 < 0`. -/
theorem bgRawEstimator_eq_zero_of_neg {μH : Measure ℝ} {lam : ℝ} {n : ℕ} {D : Fin n → ℝ}
    (hneg : bgEmpPsi μH lam D 0 < 0) : bgRawEstimator μH lam D = 0 := by
  rw [bgRawEstimator_def, dite_eq_right fun h ↦ absurd h.2.2.2.2.2 (not_le_of_gt hneg)]

/-- Uniqueness identification of `bgRawEstimator μH lam D` with any root in `[0, 1/E[H] - lam)`. -/
theorem bgRawEstimator_eq_of_eq_zero {μH : Measure ℝ} {lam l : ℝ} {n : ℕ} (hn : 0 < n)
    (hlam : 0 < lam) (hm1 : 0 < ∫ h, h ∂μH) (hrho : lam * ∫ h, h ∂μH < 1) {D : Fin n → ℝ}
    (hD : ∀ i, 0 ≤ D i) (hl_mem : l ∈ Set.Ico 0 ((∫ h, h ∂μH)⁻¹ - lam))
    (hl_eq : bgEmpPsi μH lam D l = 0) : bgRawEstimator μH lam D = l := by
  have h0 := bgEmpPsi_secant_nonneg (z := 0) (w := l) (by linarith) hl_mem.1
    (by linarith [hl_mem.1]) hl_eq.ge
  exact (existsUnique_bgEmpPsi_eq_zero hn hlam hm1 hrho hD h0).unique
    ⟨⟨bgRawEstimator_nonneg μH lam D, bgRawEstimator_lt hm1 hrho D⟩,
      bgEmpPsi_bgRawEstimator_eq_zero hn hlam hm1 hrho hD h0⟩ ⟨hl_mem, hl_eq⟩

/-- Level-set characterization of `bgRawEstimator` for any `t > 0`. -/
theorem bgRawEstimator_ge_iff {μH : Measure ℝ} {lam t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n)
    (hlam : 0 < lam) (hm1 : 0 < ∫ h, h ∂μH) (hrho : lam * ∫ h, h ∂μH < 1) {D : Fin n → ℝ}
    (hD : ∀ i, 0 ≤ D i) : t ≤ bgRawEstimator μH lam D ↔ 0 ≤ bgEmpPsi μH lam D t := by
  by_cases h0 : 0 ≤ bgEmpPsi μH lam D 0
  · refine ⟨fun htle ↦ bgEmpPsi_secant_nonneg (by linarith) htle
      (by linarith [bgRawEstimator_nonneg μH lam D])
      (bgEmpPsi_bgRawEstimator_eq_zero hn hlam hm1 hrho hD h0).ge, fun hft ↦ ?_⟩
    by_contra hnot
    linarith [bgEmpPsi_secant_pos (exists_pos_of_bgEmpPsi_zero_nonneg hm1 hlam hn hD h0)
      (by linarith [bgRawEstimator_nonneg μH lam D]) (lt_of_not_ge hnot) hft,
      bgEmpPsi_bgRawEstimator_eq_zero hn hlam hm1 hrho hD h0]
  · rw [bgRawEstimator_eq_zero_of_neg (lt_of_not_ge h0)]
    exact ⟨fun hle ↦ absurd hle (by linarith), fun hft ↦
      absurd (bgEmpPsi_secant_nonneg (by linarith) ht.le (by linarith) hft) h0⟩

/-- Joint measurability of `(lam, D) ↦ bgRawEstimator μH lam D` on `ℝ × (Fin n → ℝ)`. -/
theorem measurable_bgRawEstimator_prod (μH : Measure ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ bgRawEstimator μH p.1 p.2) := by
  by_cases hc : 0 < n ∧ 0 < ∫ h, h ∂μH
  · refine measurable_of_Ici fun t ↦ ?_
    rcases le_or_gt t 0 with ht | ht
    · convert MeasurableSet.univ using 1; ext p; simp [ht.trans (bgRawEstimator_nonneg μH p.1 p.2)]
    · let S : Set (ℝ × (Fin n → ℝ)) := {p | 0 < p.1 ∧ p.1 * ∫ h, h ∂μH < 1 ∧ ∀ i, 0 ≤ p.2 i}
      have hS : MeasurableSet S := by
        rw [show S = {p | 0 < p.1} ∩ {p | p.1 * ∫ h, h ∂μH < 1} ∩ ⋂ i : Fin n, {p | 0 ≤ p.2 i}
          by ext p; simp [S, and_assoc]]
        exact (((isOpen_lt continuous_const continuous_fst).measurableSet).inter
          (isOpen_lt (continuous_fst.mul continuous_const) continuous_const).measurableSet).inter
          (MeasurableSet.iInter fun i ↦
            (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).measurableSet)
      have hψ : MeasurableSet {p : ℝ × (Fin n → ℝ) | 0 ≤ bgEmpPsi μH p.1 p.2 t} :=
        (isClosed_le continuous_const ((continuous_bgEmpPsi_prod μH n).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).measurableSet
      have hsub : (fun p : ℝ × (Fin n → ℝ) ↦ bgRawEstimator μH p.1 p.2) ⁻¹' Set.Ici t =
          S ∩ {p | 0 ≤ bgEmpPsi μH p.1 p.2 t} := by
        ext p; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun htp ↦ ?_, fun ⟨h, hpsi⟩ ↦
          (bgRawEstimator_ge_iff ht hc.1 h.1 hc.2 h.2.1 h.2.2).mpr hpsi⟩
        have hp : p ∈ S := by_contra fun hn ↦ by
          have hz : bgRawEstimator μH p.1 p.2 = 0 := by
            rw [bgRawEstimator_def, dite_eq_right fun h ↦ hn ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩]
          linarith
        exact ⟨hp, (bgRawEstimator_ge_iff ht hc.1 hp.1 hc.2 hp.2.1 hp.2.2).mp htp⟩
      rw [hsub]; exact hS.inter hψ
  · have hz : ∀ p : ℝ × (Fin n → ℝ), bgRawEstimator μH p.1 p.2 = 0 := fun p ↦ by
      rw [bgRawEstimator_def, dite_eq_right fun h ↦ hc ⟨h.1, h.2.2.1⟩]
    simp only [hz]; exact measurable_const

/-- Truncated one-dimensional estimator `\hat\lambda_{\mathrm{bg}}^{\langle k \rangle}`
in Algorithm 1 (line 5), clamping `bgRawEstimator` onto `bgParamSpace μH lamMax ε`. -/
noncomputable def bgTruncEstimator (μH : Measure ℝ) (lamMax ε lam : ℝ) {n : ℕ}
    (D : Fin n → ℝ) : EuclideanSpace ℝ (Fin 1) :=
  bgTrueParam1 (min (bgRawEstimator μH lam D) ((∫ h, h ∂μH)⁻¹ - ε - lamMax))

/-- Unapplied characterization of `bgTruncEstimator`. -/
theorem bgTruncEstimator_def (μH : Measure ℝ) (lamMax ε lam : ℝ) {n : ℕ} :
    bgTruncEstimator μH lamMax ε lam (n := n) = fun D ↦
      bgTrueParam1 (min (bgRawEstimator μH lam D) ((∫ h, h ∂μH)⁻¹ - ε - lamMax)) := by rfl

/-- Coordinate evaluation of `bgTruncEstimator`. -/
@[simp] theorem bgTruncEstimator_apply (μH : Measure ℝ) (lamMax ε lam : ℝ) {n : ℕ}
    (D : Fin n → ℝ) (i : Fin 1) : bgTruncEstimator μH lamMax ε lam D i =
      min (bgRawEstimator μH lam D) ((∫ h, h ∂μH)⁻¹ - ε - lamMax) := by
  rw [bgTruncEstimator, bgTrueParam1_apply]

/-- Coordinate `0` evaluation of `bgTruncEstimator`. -/
theorem bgTruncEstimator_zero (μH : Measure ℝ) (lamMax ε lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    bgTruncEstimator μH lamMax ε lam D 0 =
      min (bgRawEstimator μH lam D) ((∫ h, h ∂μH)⁻¹ - ε - lamMax) :=
  bgTruncEstimator_apply μH lamMax ε lam D 0

/-- Feasibility of `bgTruncEstimator` in `bgParamSpace μH lamMax ε`. -/
theorem bgTruncEstimator_mem_bgParamSpace {μH : Measure ℝ} {lamMax ε : ℝ}
    (hε : 0 ≤ (∫ h, h ∂μH)⁻¹ - ε - lamMax) (lam : ℝ) {n : ℕ} (D : Fin n → ℝ) :
    bgTruncEstimator μH lamMax ε lam D ∈ bgParamSpace μH lamMax ε := by
  rw [mem_bgParamSpace_iff, bgTruncEstimator_zero]
  exact ⟨le_min (bgRawEstimator_nonneg μH lam D) hε, min_le_right _ _⟩

/-- Joint measurability of `(lam, D) ↦ bgTruncEstimator μH lamMax ε lam D`. -/
theorem measurable_bgTruncEstimator_prod (μH : Measure ℝ) (lamMax ε : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ bgTruncEstimator μH lamMax ε p.1 p.2) := by
  have hcont : Continuous bgTrueParam1 := by
    rw [bgTrueParam1_def]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  exact hcont.measurable.comp
    ((continuous_id.min continuous_const).measurable.comp (measurable_bgRawEstimator_prod μH n))

/-! ### Part 3: Algorithm 1 (`alg:background`) Recovery Burn-In -/

private lemma mg1RegenTop_lt_of_lt_of_ne_top {w₁ Λ : ℝ} {r k : ℕ} {u : mg1EpochStepSpace}
    (hrk : r < k) (hfin : mg1RegenTop w₁ Λ k u ≠ ⊤) :
    mg1RegenTop w₁ Λ r u < mg1RegenTop w₁ Λ k u := by
  obtain ⟨_, hs, htop, _⟩ := exists_succVisit_eq_of_regen_ne_top
    (ne_top_of_le_ne_top hfin (mg1RegenTop_mono w₁ Λ hrk.le u))
  obtain ⟨_, hs', htop', _⟩ := exists_succVisit_eq_of_regen_ne_top
    (ne_top_of_le_ne_top hfin (mg1RegenTop_mono w₁ Λ hrk u))
  have hlt := successiveVisit_lt_succ (by rw [hs]; exact WithTop.coe_ne_top); rw [hs, hs'] at hlt
  have hr_lt : mg1RegenTop w₁ Λ r u < mg1RegenTop w₁ Λ (r + 1) u := by
    rw [htop, htop']; exact Nat.cast_lt.mpr (by have := Nat.cast_lt.mp hlt; omega)
  exact lt_of_lt_of_le hr_lt (mg1RegenTop_mono w₁ Λ hrk u)

private lemma measurable_mg1RegenNat_local (w₁ Λ : ℝ) (r : ℕ) :
    Measurable (mg1RegenNat w₁ Λ r) := by
  rw [mg1RegenNat_def]
  exact (measurable_lindleyRegenTime measurable_pi_apply r).comp (measurable_mg1WaitPath w₁ Λ)

/-- Almost-sure existence of a tagged sojourn time `≤ w` started from any initial wait `w₁`
whenever `0 < μH (Set.Iic w)`, `0 < Λ`, `mg1TrafficIntensity Λ μH < 1`, and `0 < p`. -/
theorem ae_exists_mmg1TaggedSojournFromWait_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {w Λ p : ℝ}
    (hw_pos : 0 < μH (Set.Iic w)) (hΛ : 0 < Λ) (hrho : mg1TrafficIntensity Λ μH < 1)
    (hp : 0 < p) (w₁ : ℝ) :
    ∀ᵐ v ∂(mmg1BaseLaw μH), ∃ m : ℕ, mmg1TaggedSojournFromWait w₁ Λ p v m ≤ w := by
  have _ : IsProbabilityMeasure (mmg1BaseLaw μH) := isProbabilityMeasure_mmg1BaseLaw μH
  have _ : IsProbabilityMeasure (mg1BaseLaw μH) := isProbabilityMeasure_mg1BaseLaw μH
  have _ : IsProbabilityMeasure mmg1MarkLaw := isProbabilityMeasure_mmg1MarkLaw
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P := mmg1BaseLaw μH
  let q : ℝ := min p 1
  have hq0 : 0 < q := lt_min hp zero_lt_one
  have hq1 : q ≤ 1 := min_le_right p 1
  have hqp : q ≤ p := min_le_left p 1
  have hw_nn : 0 ≤ w := by_contra fun hlt ↦ absurd (hw_pos.trans_le ((measure_mono fun x hx ↦
    lt_of_le_of_lt hx (lt_of_not_ge hlt)).trans_eq hsupp)) (lt_irrefl 0)
  let Hr (r : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
    if taggedRegenTop w₁ Λ r v = ⊤ then w + 1 else max 0 (v.1 (mg1RegenNat w₁ Λ r v.1)).1
  let Mr (r : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
    if taggedRegenTop w₁ Λ r v = ⊤ then q else v.2 (mg1RegenNat w₁ Λ r v.1)
  let F (r : ℕ) : Set mmg1EpochStepSpace := {v | w < Hr r v ∨ q ≤ Mr r v}
  let A (k : ℕ) : Set mmg1EpochStepSpace := {v | ∀ r < k, v ∈ F r}
  have hHr_meas (r : ℕ) : Measurable (Hr r) := by
    let _ : DiscreteMeasurableSpace ℕ := inferInstance
    have hval1 : Measurable (fun p : ℕ × mmg1EpochStepSpace ↦ max 0 (p.2.1 p.1).1) :=
      measurable_from_prod_countable_right fun n ↦
        measurable_const.max (measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst))
    exact Measurable.ite (isStoppingTime_taggedRegenTop w₁ Λ r).measurableSet_eq_top
      measurable_const (hval1.comp (((measurable_mg1RegenNat_local w₁ Λ r).comp
        measurable_fst).prodMk measurable_id))
  have hMr_meas (r : ℕ) : Measurable (Mr r) := by
    let _ : DiscreteMeasurableSpace ℕ := inferInstance
    have hval2 : Measurable (fun p : ℕ × mmg1EpochStepSpace ↦ p.2.2 p.1) :=
      measurable_from_prod_countable_right fun n ↦ (measurable_pi_apply n).comp measurable_snd
    exact Measurable.ite (isStoppingTime_taggedRegenTop w₁ Λ r).measurableSet_eq_top
      measurable_const (hval2.comp (((measurable_mg1RegenNat_local w₁ Λ r).comp
        measurable_fst).prodMk measurable_id))
  have hF_meas (r : ℕ) : MeasurableSet (F r) :=
    ((hHr_meas r) measurableSet_Ioi).union ((hMr_meas r) measurableSet_Ici)
  have hF_stopped {r k : ℕ} (hrk : r < k) :
      MeasurableSet[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace] (F r) := by
    rw [(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSet]
    refine ⟨by rw [iSup_taggedPrefixFiltration_eq]; exact hF_meas r, fun m ↦ ?_⟩
    have heq : F r ∩ {v | taggedRegenTop w₁ Λ k v ≤ (m : WithTop ℕ)} =
        ⋃ a ∈ Finset.range m, ({v | taggedRegenTop w₁ Λ r v = (a : WithTop ℕ)} ∩
          {v | taggedRegenTop w₁ Λ k v ≤ (m : WithTop ℕ)} ∩
          {v | w < max 0 (v.1 a).1 ∨ q ≤ v.2 a}) := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_range, exists_prop, F]
      refine ⟨fun ⟨hFv, hkm⟩ ↦ ?_, fun ⟨a, _, ⟨hra, hkm⟩, hwa⟩ ↦ ?_⟩
      · have hlt : taggedRegenTop w₁ Λ r v < taggedRegenTop w₁ Λ k v := by
          rw [taggedRegenTop_apply, taggedRegenTop_apply]
          exact mg1RegenTop_lt_of_lt_of_ne_top hrk
            (ne_top_of_le_ne_top WithTop.coe_ne_top (by rwa [← taggedRegenTop_apply]))
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        have hne : taggedRegenTop w₁ Λ r v ≠ ⊤ := ha ▸ WithTop.coe_ne_top
        have hnat : mg1RegenNat w₁ Λ r v.1 = a := by
          rw [mg1RegenNat_apply, lindleyRegenTime_def, ← mg1RegenTop_apply,
            ← taggedRegenTop_apply, ← ha]; rfl
        refine ⟨a, Nat.cast_lt.mp (ha ▸ hlt.trans_le hkm), ⟨ha.symm, hkm⟩, ?_⟩
        simpa [Hr, Mr, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hnat] using hFv
      · have hne : taggedRegenTop w₁ Λ r v ≠ ⊤ := hra ▸ WithTop.coe_ne_top
        have hnat : mg1RegenNat w₁ Λ r v.1 = a := by
          rw [mg1RegenNat_apply, lindleyRegenTime_def, ← mg1RegenTop_apply,
            ← taggedRegenTop_apply, hra]; rfl
        exact ⟨by simpa [Hr, Mr, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hnat] using hwa, hkm⟩
    change MeasurableSet[taggedPrefixFiltration m]
      (F r ∩ {v | taggedRegenTop w₁ Λ k v ≤ (m : WithTop ℕ)})
    rw [heq]; refine MeasurableSet.biUnion (Set.to_countable _) fun a ha ↦ ?_
    have ha_lt := Finset.mem_range.mp ha
    have htag : MeasurableSet[taggedPrefixFiltration m] {v : mmg1EpochStepSpace | q ≤ v.2 a} := by
      rw [show {v : mmg1EpochStepSpace | q ≤ v.2 a} = {v | v.2 a < q}ᶜ by
        ext v; simp [not_lt]]
      exact (measurableSet_lt_coord2_tagged q ha_lt).compl
    exact ((taggedPrefixFiltration.mono ha_lt.le _
      (measurableSet_taggedRegenTop_eq w₁ Λ r a)).inter
      (isStoppingTime_taggedRegenTop w₁ Λ k m)).inter
      (((measurable_const.max (measurable_fst.comp (measurable_coord1_tagged ha_lt)))
        measurableSet_Ioi).union htag)
  have hA_stopped (k : ℕ) :
      MeasurableSet[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace] (A k) := by
    rw [show A k = ⋂ r ∈ Finset.range k, F r by ext; simp [A]]
    exact MeasurableSet.biInter (Set.to_countable _) fun r hr ↦ hF_stopped (Finset.mem_range.mp hr)
  let B : Set mmg1EpochStepSpace := {v | w < max 0 (v.1 0).1 ∨ q ≤ v.2 0}
  have hB_meas : MeasurableSet B := by
    rw [show B = {v : mmg1EpochStepSpace | w < max 0 (v.1 0).1} ∪
        {v : mmg1EpochStepSpace | q ≤ v.2 0} by ext; simp [B]]
    exact (measurableSet_lt measurable_const (measurable_const.max
      (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)))).union
      (measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_snd))
  let c : ℝ≥0∞ := 1 - μH (Set.Iic w) * ENNReal.ofReal q
  have hPB : P B = c := by
    let S₁ : Set mg1EpochStepSpace := {u | (u 0).1 ≤ w}
    let S₂ : Set (ℕ → ℝ) := {b | b 0 < q}
    have hS₁ : (mg1BaseLaw μH) S₁ = μH (Set.Iic w) := by
      have hmap : (mg1BaseLaw μH).map (Prod.fst ∘ fun u : mg1EpochStepSpace ↦ u 0) = μH := by
        rw [← Measure.map_map measurable_fst (measurable_pi_apply 0),
          show (mg1BaseLaw μH).map (fun u : mg1EpochStepSpace ↦ u 0) = μH.prod (expMeasure 1) by
            rw [mg1BaseLaw_def]; exact (measurePreserving_eval_infinitePi _ 0).map_eq,
          Measure.map_fst_prod]; simp
      rw [show S₁ = (Prod.fst ∘ fun u : mg1EpochStepSpace ↦ u 0) ⁻¹' Set.Iic w by ext; simp [S₁],
        ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply 0)) measurableSet_Iic, hmap]
    have hS₂ : mmg1MarkLaw S₂ = ENNReal.ofReal q := by
      have _ : IsProbabilityMeasure unitUniformMeasure := isProbabilityMeasure_unitUniformMeasure
      have hmap : mmg1MarkLaw.map (fun b : ℕ → ℝ ↦ b 0) = unitUniformMeasure := by
        rw [mmg1MarkLaw_def]; exact (measurePreserving_eval_infinitePi _ 0).map_eq
      rw [show S₂ = (fun b : ℕ → ℝ ↦ b 0) ⁻¹' Set.Iio q by ext; simp [S₂],
        ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio, hmap,
        unitUniformMeasure_Iio hq0.le hq1]
    have hBc : Bᶜ = S₁ ×ˢ S₂ := by
      ext v; simp [B, S₁, S₂, hw_nn, not_lt, not_le]
    have hPBc : P Bᶜ = μH (Set.Iic w) * ENNReal.ofReal q := by
      rw [hBc]; dsimp only [P]; rw [mmg1BaseLaw_def, Measure.prod_prod, hS₁, hS₂]
    rw [← compl_compl B, measure_compl hB_meas.compl (measure_ne_top P _), measure_univ, hPBc]
  have hc_lt1 : c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (mul_ne_zero hw_pos.ne' (ENNReal.ofReal_pos.mpr hq0).ne')
  have hPA (k : ℕ) : P (A k) = c ^ k := by
    induction k with
    | zero => rw [show A 0 = Set.univ from by ext; simp [A], measure_univ, pow_zero]
    | succ k ih =>
      have hAk_ae : A (k + 1) =ᵐ[P] A k ∩ taggedShiftAtRegen w₁ Λ k ⁻¹' B := by
        filter_upwards [(ae_taggedRegenTop_ne_top hsupp hH1 w₁ hΛ hrho).mono fun v hv ↦ hv k]
          with v hv
        have hHr_eq : Hr k v = max 0 ((taggedShiftAtRegen w₁ Λ k v).1 0).1 := by
          dsimp only [Hr]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, taggedShiftAtRegen_apply]
          dsimp only; rw [shiftAtRegen_apply, add_zero]
        have hMr_eq : Mr k v = (taggedShiftAtRegen w₁ Λ k v).2 0 := by
          dsimp only [Mr]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, taggedShiftAtRegen_apply]
          dsimp only; rw [add_zero]
        have hsucc : v ∈ A (k + 1) ↔ v ∈ A k ∧ v ∈ F k := by
          simp only [A, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨fun r hr ↦ h r (hr.trans (Nat.lt_succ_self k)), h k (Nat.lt_succ_self k)⟩,
            fun ⟨h1, h2⟩ r hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (h1 r) (fun e ↦ e ▸ h2)⟩
        simp only [hsucc, Set.mem_inter_iff, Set.mem_preimage, F, B, Set.mem_ofPred_eq,
          hHr_eq, hMr_eq]
      have hY_meas : Measurable[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace]
          ((A k).indicator (fun _ ↦ (1 : ℝ))) := (@measurable_const _ _ _
        (isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace (1 : ℝ)).indicator (hA_stopped k)
      have hinter := (indepFun_stopped_comp_taggedShiftAtRegen hsupp hH1 w₁ hΛ hrho k hY_meas
        ((measurable_const (a := (1 : ℝ))).indicator hB_meas)).measure_inter_preimage_eq_mul
        (s := ({1} : Set ℝ)) (t := ({1} : Set ℝ))
        (measurableSet_singleton 1) (measurableSet_singleton 1)
      rw [show (A k).indicator (fun _ ↦ (1 : ℝ)) ⁻¹' {1} = A k by ext v; simp [Set.indicator],
        show (B.indicator (fun _ ↦ (1 : ℝ)) ∘ taggedShiftAtRegen w₁ Λ k) ⁻¹' {1} =
          taggedShiftAtRegen w₁ Λ k ⁻¹' B by ext v; simp [Set.indicator]] at hinter
      rw [measure_congr hAk_ae, hinter, (measurePreserving_taggedShiftAtRegen hsupp hH1 w₁ hΛ hrho
        k).measure_preimage hB_meas.nullMeasurableSet, ih, hPB, pow_succ]
  have hP_inter : P (⋂ k : ℕ, A k) = 0 := le_antisymm (le_of_tendsto_of_tendsto'
    tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc_lt1) fun k ↦
      (measure_mono (Set.iInter_subset A k)).trans_eq (hPA k)) bot_le
  have hae_not : ∀ᵐ v ∂P, v ∉ ⋂ k : ℕ, A k := by
    rw [ae_iff, show {v : mmg1EpochStepSpace | ¬ v ∉ ⋂ k : ℕ, A k} = ⋂ k : ℕ, A k by ext; simp,
      hP_inter]
  filter_upwards [ae_taggedRegenTop_ne_top hsupp hH1 w₁ hΛ hrho, hae_not] with v hfin hnot
  simp only [Set.mem_iInter, not_forall, A, Set.mem_ofPred_eq, F, not_or, not_lt, not_le] at hnot
  obtain ⟨k, r, _, hHr_le, hMr_lt⟩ := hnot
  have hr_ne_top : taggedRegenTop w₁ Λ r v ≠ ⊤ := hfin r
  have hr_ne : mg1RegenTop w₁ Λ r v.1 ≠ ⊤ := by rwa [← taggedRegenTop_apply]
  let R : ℕ := mg1RegenNat w₁ Λ r v.1
  have hmark : v.2 R < p := lt_of_lt_of_le
    (by simpa [Mr, ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne_top] using hMr_lt) hqp
  refine ⟨Nat.count (fun j ↦ v.2 j < p) R, ?_⟩
  rw [mmg1TaggedSojournFromWait_apply, mmg1TaggedIdxFromWait_apply, Nat.nth_count hmark,
    mg1SojournFromWait_apply, mg1WaitFromWait_at_regen_eq_zero hr_ne, zero_add]
  simpa [Hr, ite_eq_right_iff.mpr fun h ↦ absurd h hr_ne_top] using hHr_le

/-- Almost-sure tagged recovery burn-in termination at rate `lamMin` with unobserved background
rate `lamBg` from any initial delay `d₀`. -/
theorem ae_exists_mmg1TaggedSojournFromDelay_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {w lamMin lamBg : ℝ}
    (hw_pos : 0 < μH (Set.Iic w)) (hlamMin : 0 < lamMin) (hlamBg : 0 ≤ lamBg)
    (hrho : mg1TrafficIntensity (lamMin + lamBg) μH < 1) (d₀ : ℝ) :
    ∀ᵐ v ∂(mmg1BaseLaw μH), ∃ m : ℕ, mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w := by
  have _ : IsProbabilityMeasure (mmg1BaseLaw μH) := isProbabilityMeasure_mmg1BaseLaw μH
  let P := mmg1BaseLaw μH
  let X : mmg1EpochStepSpace → (ℝ × ℝ) × ℝ := fun v ↦ (v.1 0, v.2 0)
  let Y : mmg1EpochStepSpace → mmg1EpochStepSpace :=
    fun v ↦ (shift (ℝ × ℝ) v.1, shift ℝ v.2)
  have hX_meas : Measurable X :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)
  have hY_meas : Measurable Y :=
    (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (j + 1)).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (j + 1)).comp measurable_snd)
  have hmap_prod : P.map (fun v ↦ (X v, Y v)) = (P.map X).prod P := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp
      (indepFun_coord0_shift_mmg1BaseLaw μH), (measurePreserving_shift_mmg1BaseLaw μH).map_eq]
  let Bad : Set (((ℝ × ℝ) × ℝ) × mmg1EpochStepSpace) :=
    {p | ∀ m : ℕ, w < mmg1TaggedSojournFromWait
      (max 0 (d₀ - p.1.1.2 / (lamMin + lamBg))) (lamMin + lamBg) (mmg1TagProb lamMin lamBg) p.2 m}
  have hBad_meas : MeasurableSet Bad := by
    rw [show Bad = ⋂ m : ℕ, {p : ((ℝ × ℝ) × ℝ) × mmg1EpochStepSpace |
        w < mmg1TaggedSojournFromWait (max 0 (d₀ - p.1.1.2 / (lamMin + lamBg)))
          (lamMin + lamBg) (mmg1TagProb lamMin lamBg) p.2 m} by ext; simp [Bad]]
    exact MeasurableSet.iInter fun m ↦ ((measurable_mmg1TaggedSojournFromWait_tuple m).comp
      ((measurable_const.max (measurable_const.sub
        (measurable_fst.fst.snd.div_const (lamMin + lamBg)))).prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))) measurableSet_Ioi
  rw [ae_iff, show {v : mmg1EpochStepSpace |
        ¬ ∃ m : ℕ, mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w} =
      (fun v ↦ (X v, Y v)) ⁻¹' Bad by
      ext v
      have hY_eq : Y v = (fun j ↦ v.1 (j + 1), fun j ↦ v.2 (j + 1)) :=
        Prod.ext (funext fun j ↦ shift_apply v.1 j) (funext fun j ↦ shift_apply v.2 j)
      simp only [Set.mem_ofPred_eq, not_exists, not_le, Set.mem_preimage, Bad, X, hY_eq,
        mmg1TaggedSojournFromDelay_eq_fromWait],
    ← Measure.map_apply (hX_meas.prodMk hY_meas) hBad_meas, hmap_prod, Measure.prod_apply hBad_meas]
  have hzero_slice (x : (ℝ × ℝ) × ℝ) : P (Prod.mk x ⁻¹' Bad) = 0 := by
    have hae := ae_exists_mmg1TaggedSojournFromWait_le hsupp hH1 hw_pos
      (add_pos_of_pos_of_nonneg hlamMin hlamBg) hrho (mmg1TagProb_pos hlamMin hlamBg)
      (max 0 (d₀ - x.1.2 / (lamMin + lamBg)))
    rw [ae_iff] at hae; convert hae using 2; ext v; simp [Bad]
  simp [hzero_slice]

/-- Number of extra tagged recovery packets generated at rate `lamMin` (with unobserved background
rate `lamBg`) in Algorithm 1. -/
noncomputable def bgRecoveryCount (w lamMin lamBg d₀ : ℝ) (v : mmg1EpochStepSpace) : ℕ :=
  @ite ℕ (d₀ ≤ w) (Classical.propDecidable _) 0
    (@ite ℕ (∃ m : ℕ, mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w)
      (Classical.propDecidable _)
      (sInf {m : ℕ | mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w} + 1) 0)

/-- Definitional unfolding of `bgRecoveryCount`. -/
theorem bgRecoveryCount_def (w lamMin lamBg d₀ : ℝ) (v : mmg1EpochStepSpace) :
    bgRecoveryCount w lamMin lamBg d₀ v = @ite ℕ (d₀ ≤ w) (Classical.propDecidable _) 0
      (@ite ℕ (∃ m : ℕ, mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w)
        (Classical.propDecidable _)
        (sInf {m : ℕ | mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w} + 1) 0) := by rfl

/-- Zero recovery packets are generated whenever `d₀ ≤ w`. -/
theorem bgRecoveryCount_of_le {w lamMin lamBg d₀ : ℝ} (hd₀ : d₀ ≤ w) (v : mmg1EpochStepSpace) :
    bgRecoveryCount w lamMin lamBg d₀ v = 0 := by
  rw [bgRecoveryCount_def, ite_eq_left_iff.mpr fun h ↦ absurd hd₀ h]

/-- Joint measurability of `(d₀, v) ↦ bgRecoveryCount w lamMin lamBg d₀ v` on
`ℝ × mmg1EpochStepSpace`. -/
theorem measurable_bgRecoveryCount_prod (w lamMin lamBg : ℝ) :
    Measurable (fun p : ℝ × mmg1EpochStepSpace ↦ bgRecoveryCount w lamMin lamBg p.1 p.2) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hS (m : ℕ) : Measurable (fun p : ℝ × mmg1EpochStepSpace ↦
      mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 m) :=
    (measurable_mmg1TaggedSojournFromDelay_prod m).comp
      (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hgt : MeasurableSet {p : ℝ × mmg1EpochStepSpace | w < p.1} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet
  cases k with
  | zero =>
    rw [show (fun p : ℝ × mmg1EpochStepSpace ↦ bgRecoveryCount w lamMin lamBg p.1 p.2) ⁻¹' {0} =
        {p | p.1 ≤ w} ∪
          ({p | w < p.1} ∩ ⋂ m : ℕ, {p | w < mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 m})
        by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
      by_cases hp : p.1 ≤ w
      · simp [bgRecoveryCount_of_le hp, hp]
      · rw [bgRecoveryCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
        simp only [hp, false_or]
        split_ifs with hex
        · obtain ⟨m, hm⟩ := hex
          exact ⟨fun h0 ↦ h0.elim, fun ⟨_, ha⟩ ↦ absurd hm (not_le_of_gt (ha m))⟩
        · exact ⟨fun _ ↦ ⟨lt_of_not_ge hp, fun m ↦ lt_of_not_ge fun hm ↦ hex ⟨m, hm⟩⟩,
            fun _ ↦ rfl⟩]
    exact (isClosed_le continuous_fst continuous_const).measurableSet.union
      (hgt.inter (MeasurableSet.iInter fun m ↦ (hS m) measurableSet_Ioi))
  | succ m =>
    rw [show (fun p : ℝ × mmg1EpochStepSpace ↦ bgRecoveryCount w lamMin lamBg p.1 p.2) ⁻¹'
          {m + 1} =
        {p | w < p.1} ∩
          (⋂ j ∈ Finset.range m, {p | w < mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 j}) ∩
          {p | mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 m ≤ w} by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_ofPred_eq]
      by_cases hp : p.1 ≤ w
      · simp [bgRecoveryCount_of_le hp, not_lt_of_ge hp]
      · rw [bgRecoveryCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]; split_ifs with hex
        · obtain ⟨m₀, hm₀⟩ := hex
          have hne : Set.Nonempty
              {k : ℕ | mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 k ≤ w} := ⟨m₀, hm₀⟩
          rw [Nat.succ_inj]; refine ⟨fun e ↦ ⟨⟨lt_of_not_ge hp, fun j hj ↦ lt_of_not_ge fun hle ↦
              Nat.not_lt_of_ge (Nat.sInf_le hle) (e ▸ hj)⟩, e ▸ Nat.sInf_mem hne⟩,
            fun ⟨⟨_, hj⟩, hm⟩ ↦ le_antisymm (Nat.sInf_le hm) (by
              by_contra hlt; push Not at hlt; exact not_le_of_gt (hj _ hlt) (Nat.sInf_mem hne))⟩
        · exact ⟨fun h0 ↦ h0.elim, fun ⟨_, hm⟩ ↦ absurd ⟨m, hm⟩ hex⟩]
    exact (hgt.inter (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦
      (hS j) measurableSet_Ioi)).inter ((hS m) measurableSet_Iic)

/-- Post-recovery initial packet delay passed to the next Algorithm 1 iteration. -/
noncomputable def bgNextInitDelay (w lamMin lamBg d₀ : ℝ) (v : mmg1EpochStepSpace) : ℝ :=
  @ite ℝ (d₀ ≤ w) (Classical.propDecidable _) d₀
    (@ite ℝ (∃ m : ℕ, mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w)
      (Classical.propDecidable _)
      (mmg1TaggedSojournFromDelay d₀ lamMin lamBg v
        (sInf {m : ℕ | mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w})) 0)

/-- Definitional unfolding of `bgNextInitDelay`. -/
theorem bgNextInitDelay_def (w lamMin lamBg d₀ : ℝ) (v : mmg1EpochStepSpace) :
    bgNextInitDelay w lamMin lamBg d₀ v = @ite ℝ (d₀ ≤ w) (Classical.propDecidable _) d₀
      (@ite ℝ (∃ m : ℕ, mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w)
        (Classical.propDecidable _)
        (mmg1TaggedSojournFromDelay d₀ lamMin lamBg v
          (sInf {m : ℕ | mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w})) 0) := by rfl

/-- When `d₀ ≤ w`, `bgNextInitDelay w lamMin lamBg d₀ v` equals `d₀`. -/
theorem bgNextInitDelay_of_le {w lamMin lamBg d₀ : ℝ} (hd₀ : d₀ ≤ w) (v : mmg1EpochStepSpace) :
    bgNextInitDelay w lamMin lamBg d₀ v = d₀ := by
  rw [bgNextInitDelay_def, ite_eq_left_iff.mpr fun h ↦ absurd hd₀ h]

/-- For `0 ≤ d₀` and `0 ≤ w`, `bgNextInitDelay w lamMin lamBg d₀ v` always lies in `[0, w]`. -/
theorem bgNextInitDelay_mem_Icc {w lamMin lamBg d₀ : ℝ} (hd₀ : 0 ≤ d₀) (hw : 0 ≤ w)
    (v : mmg1EpochStepSpace) : bgNextInitDelay w lamMin lamBg d₀ v ∈ Set.Icc 0 w := by
  rw [bgNextInitDelay_def]; split_ifs with hle hex
  · exact ⟨hd₀, hle⟩
  · obtain ⟨m₀, hm₀⟩ := hex; exact ⟨mmg1TaggedSojournFromDelay_nonneg d₀ lamMin lamBg v _,
      Nat.sInf_mem (⟨m₀, hm₀⟩ : Set.Nonempty
        {m : ℕ | mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w})⟩
  · exact ⟨le_rfl, hw⟩

/-- Almost-sure hitting characterization of `bgNextInitDelay` and `bgRecoveryCount` for `w < d₀`.
-/
theorem bgNextInitDelay_ae_eq_find {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH1 : Integrable id μH) {w lamMin lamBg d₀ : ℝ}
    (hw_pos : 0 < μH (Set.Iic w)) (hlamMin : 0 < lamMin) (hlamBg : 0 ≤ lamBg)
    (hrho : mg1TrafficIntensity (lamMin + lamBg) μH < 1) (hd₀ : w < d₀) :
    ∀ᵐ v ∂(mmg1BaseLaw μH), ∃ m : ℕ, mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w ∧
      (∀ j < m, w < mmg1TaggedSojournFromDelay d₀ lamMin lamBg v j) ∧
      bgNextInitDelay w lamMin lamBg d₀ v = mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ∧
      bgRecoveryCount w lamMin lamBg d₀ v = m + 1 := by
  filter_upwards [ae_exists_mmg1TaggedSojournFromDelay_le hsupp hH1 hw_pos hlamMin hlamBg hrho d₀]
    with v hex
  obtain ⟨m₀, hm₀⟩ := hex; have hnot : ¬ d₀ ≤ w := not_le_of_gt hd₀
  have hne : Set.Nonempty {m : ℕ | mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w} := ⟨m₀, hm₀⟩
  refine ⟨sInf {m : ℕ | mmg1TaggedSojournFromDelay d₀ lamMin lamBg v m ≤ w}, Nat.sInf_mem hne,
    fun j hj ↦ lt_of_not_ge fun hle ↦ Nat.not_lt_of_ge (Nat.sInf_le hle) hj, ?_, ?_⟩
  · rw [bgNextInitDelay_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    split_ifs with hex <;> [rfl; exact absurd ⟨m₀, hm₀⟩ hex]
  · rw [bgRecoveryCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    split_ifs with hex <;> [rfl; exact absurd ⟨m₀, hm₀⟩ hex]

/-- Joint measurability of `(d₀, v) ↦ bgNextInitDelay w lamMin lamBg d₀ v` on
`ℝ × mmg1EpochStepSpace`. -/
theorem measurable_bgNextInitDelay_prod (w lamMin lamBg : ℝ) :
    Measurable (fun p : ℝ × mmg1EpochStepSpace ↦ bgNextInitDelay w lamMin lamBg p.1 p.2) := by
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  let F : ℕ × (ℝ × mmg1EpochStepSpace) → ℝ := fun ⟨k, p⟩ ↦
    if k = 0 then 0 else mmg1TaggedSojournFromDelay p.1 lamMin lamBg p.2 (k - 1)
  have hF_meas : Measurable F := by
    refine measurable_from_prod_countable_right fun k ↦ ?_
    cases k with
    | zero => simp [F]
    | succ m =>
      dsimp only [F]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (measurable_mmg1TaggedSojournFromDelay_prod m).comp
        (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have hite : Measurable (fun p : ℝ × mmg1EpochStepSpace ↦
      if p.1 ≤ w then p.1 else F (bgRecoveryCount w lamMin lamBg p.1 p.2, p)) :=
    Measurable.ite (isClosed_le continuous_fst continuous_const).measurableSet measurable_fst
      (hF_meas.comp ((measurable_bgRecoveryCount_prod w lamMin lamBg).prodMk measurable_id))
  rwa [show (fun p : ℝ × mmg1EpochStepSpace ↦
      if p.1 ≤ w then p.1 else F (bgRecoveryCount w lamMin lamBg p.1 p.2, p)) =
      fun p : ℝ × mmg1EpochStepSpace ↦ bgNextInitDelay w lamMin lamBg p.1 p.2 by
    ext p; by_cases hp : p.1 ≤ w
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, bgNextInitDelay_of_le hp]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, bgNextInitDelay_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hp, bgRecoveryCount_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hp]; split_ifs <;> simp [F]] at hite

end Papers.arxiv_2610_13142
