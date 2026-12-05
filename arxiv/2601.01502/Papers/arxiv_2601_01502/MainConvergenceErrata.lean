module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01502.Defs
public import Papers.arxiv_2601_01502.MainConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Counterexamples for Unguarded Claims in Theorem 1 and Claim 1

This module constructs concrete, non-degenerate stochastic variational inequality instances on
`ℝ` satisfying all standing assumptions of `arXiv:2601.01502` (Assumptions 1–5, strong monotonicity,
Lipschitz continuity, and buffer-size conditions) that certify the necessity of the explicit regime
conditions and constant repairs in `MainConvergence.lean`:

1. `erratum_mu_le_Lbar_counterexample`: on the compact convex set `X = Set.Icc 0 1 ⊂ ℝ`, the
   strongly monotone Lipschitz operator `F x = x + 10` has unique VI solution `xStar = 0`,
   generalized strong monotonicity parameter `μ = 10` (`⟨F x, x - 0⟩ ≥ 10 * ‖x - 0‖ ^ 2` for all
   `x ∈ [0, 1]`), and Lipschitz constants `L = L1Tilde = 1` (`Lbar = 2 < μ = 10`), showing that
   the inequality `μ ≤ Lbar` used at `main-paper-template.tex:694` (`eq:numerical_bound`) is an
   additional hypothesis on generalized strong monotonicity parameters on bounded domains rather
   than an automatic consequence of the VI assumptions.
2. `erratum_main_error_high_noise_counterexample`: on `X = ℝ` with i.i.d. Rademacher additive noise
   of large variance (`Q₀ = μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) <
   1 / 4`), `p_2` is sufficiently negative that `2 + p_2 * Real.log T_2 < -1` and the entire
   right-hand side of Eq. `eq:main_bound` (`main-paper-template.tex:358-360`) is strictly negative
   at epoch `k = 2`, whereas `E[‖x_{T_2 + 1}^{(2)} - xStar‖ ^ 2] ≥ 0`, certifying the necessity of
   the regime condition `1 ≤ Q₀` (`p_k ≥ 1`).
3. `erratum_claim_eta_nonmonotone_counterexample`: when `Q₀ ∈ (1 / 2, 1)`, `0 < p_1 < p_2 < 1`
   (`p_k` increases rather than decreases with `k`), and an explicit Markovian VI instance on `ℝ`
   satisfies all standing assumptions and the buffer lower bound of Theorem 1 yet violates
   Claim 1 (`claim:eta`, `main-paper-template.tex:698-703, 866`) at epoch `k = 2`.
4. `erratum_main_error_det_rate_counterexample`: on `X = ℝ` with `F x = x`, `xStar = 0`, `x₁ = 1`,
   `D = 2`, and multiplicative Rademacher noise `Ftilde x ε = (1 + 20 * ε) * x` (with tiny positive
   mixing constants `CM, CB > 0` and `ρ ∈ (0, 1)` so `τ_M > 0`), all standing hypotheses of
   Theorem 1 (including `1 ≤ Q₀`, `μ ≤ Lbar`, `μ ≤ 18 * C`, and the buffer bound) hold at epoch
   `k = 30`, yet in Case I (`η_k = 3 * μ / (16 * (ζ ^ 2 + 16 * Lbar ^ 2))`) the exact expected
   squared error `(1 - 2 * η_k + 401 * η_k ^ 2) ^ T_k` strictly exceeds the unguarded Eq.
   `eq:main_bound` upper bound whose deterministic base has denominator `8 * (α_k + 1)` instead of
   `16 * (α_k + 1)` (`main-paper-template.tex:358, 741`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2601_01502

section BoundaryGSMCExample

/-- Counterexample showing that on a compact convex domain `X = Set.Icc (0 : ℝ) 1`, generalized
strong monotonicity at the boundary VI solution `xStar = 0` (`IsGenStronglyMonotone X F xStar μ`)
does not imply `μ ≤ combinedLipschitz L L1Tilde`: for `F x = x + 10` and `Ftilde x _ = x + 10`,
`xStar = 0` solves the VI on `[0, 1]`, `F` is `1`-Lipschitz, `Ftilde` is `1`-Lipschitz in `x`,
`F` is `10`-generalized strongly monotone at `0` on `[0, 1]`, and `combinedLipschitz 1 1 = 2 < 10`.
This shows `μ ≤ combinedLipschitz L L1Tilde` must be stated explicitly when `IsGenStronglyMonotone`
is used on constrained domains. -/
theorem erratum_mu_le_Lbar_counterexample :
    let X : Set ℝ := Set.Icc 0 1
    let F : ℝ → ℝ := fun x ↦ x + 10
    let Ftilde : ℝ → Unit → ℝ := fun x _ ↦ x + 10
    let xStar : ℝ := 0
    let L : ℝ := 1
    let L1Tilde : ℝ := 1
    let μ : ℝ := 10
    IsClosed X ∧
    Convex ℝ X ∧
    IsVISolution X F xStar ∧
    IsLipschitzOnSet X F L ∧
    IsStochasticLipschitz1 Ftilde L1Tilde ∧
    IsGenStronglyMonotone X F xStar μ ∧
    combinedLipschitz L L1Tilde < μ := by
  intro X F Ftilde xStar L L1Tilde μ
  refine ⟨isClosed_Icc, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [X, xStar], fun y hy ↦ ?_⟩
    simp only [X, Set.mem_Icc] at hy
    simp only [F, xStar, sub_zero, RCLike.inner_apply, conj_trivial]
    nlinarith [hy.1]
  · intro x _ y _
    simp [F, L]
  · intro x y _
    simp [Ftilde, L1Tilde]
  · intro x hx
    simp only [X, Set.mem_Icc] at hx
    simp only [F, xStar, μ, sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2]
  · rw [combinedLipschitz_def]
    norm_num [L, L1Tilde, μ]

end BoundaryGSMCExample

section RademacherInfrastructure

/-- Uniform Rademacher probability measure `(1 / 2) δ_{-1} + (1 / 2) δ_1` on `ℝ`. -/
def rademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

instance instIsProbabilityMeasureRademacherLaw : IsProbabilityMeasure rademacherLaw := by
  refine ⟨?_⟩
  simp only [rademacherLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

theorem integral_rademacherLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℝ → E) :
    ∫ z, g z ∂rademacherLaw = (1 / 2 : ℝ) • g (-1) + (1 / 2 : ℝ) • g 1 := by
  have hint1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (a := (-1 : ℝ)) (by simp)).smul_measure (by norm_num)
  have hint2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure (by norm_num)
  rw [rademacherLaw, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- Infinite i.i.d. product of Rademacher laws on `ℕ → ℝ` via Mathlib's `Measure.infinitePi`. -/
def rademacherStreamMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherLaw)

instance instIsProbabilityMeasureRademacherStream :
    IsProbabilityMeasure rademacherStreamMeasure := by
  dsimp [rademacherStreamMeasure]
  infer_instance

/-- Natural coordinate filtration on `ℕ → ℝ` where `ℱ n` is generated by coordinates `1, ..., n`
(`ℱ 0 = ⊥`). -/
def coordFiltration :
    Filtration ℕ (MeasurableSpace.pi (m := fun _ : ℕ ↦ (inferInstance : MeasurableSpace ℝ))) where
  seq n := ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance
  mono' _ _ hmn := biSup_mono (Finset.Icc_subset_Icc_right hmn)
  le' _ := iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

theorem coord_adapted (n : ℕ) :
    Measurable[coordFiltration (n + 1)] (fun ω : ℕ → ℝ ↦ ω (n + 1)) := by
  have hmem : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  exact Measurable.mono (comap_measurable _)
    (le_biSup (fun k ↦ MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance) hmem) le_rfl

private lemma indepFun_coord_gt {m t' : ℕ} (hgt : m < t') :
    Indep (coordFiltration m)
      (MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω t') inferInstance)
      rademacherStreamMeasure := by
  have hindep : iIndep (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance)
      rademacherStreamMeasure :=
    (ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ rademacherLaw) (X := fun (_ : ℕ) (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)).iIndep
  have hdisj : Disjoint ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) ({t'} : Set ℕ) := by
    rw [Set.disjoint_singleton_right, Finset.mem_coe, Finset.mem_Icc]
    omega
  have hind := indep_iSup_of_disjoint
    (fun k ↦ (measurable_pi_apply k).comap_le) hindep hdisj
  have hright : (⨆ k ∈ ({t'} : Set ℕ),
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance) =
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω t') inferInstance := by
    simp
  rw [hright] at hind
  simpa [coordFiltration] using hind

private lemma map_coord_rademacher (n : ℕ) :
    rademacherStreamMeasure.map (fun ω : ℕ → ℝ ↦ ω n) = rademacherLaw := by
  simpa [rademacherStreamMeasure] using
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherLaw) n).map_eq

theorem condExp_coord_gt_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m t' : ℕ} (hgt : m < t')
    {g : ℝ → E} (hg : StronglyMeasurable g) :
    rademacherStreamMeasure[fun ω ↦ g (ω t') | coordFiltration m] =ᵐ[rademacherStreamMeasure]
      fun _ ↦ ∫ z, g z ∂rademacherLaw := by
  set mY := MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω t') inferInstance
  have hmY_le : mY ≤ MeasurableSpace.pi := (measurable_pi_apply t').comap_le
  have hg_mY : StronglyMeasurable[mY] (fun ω : ℕ → ℝ ↦ g (ω t')) :=
    hg.comp_measurable (comap_measurable _)
  have hind : Indep mY (coordFiltration m) rademacherStreamMeasure :=
    (indepFun_coord_gt hgt).symm
  have hce := condExp_indep_eq hmY_le (coordFiltration.le m) hg_mY hind
  have hint_eq : ∫ ω, g (ω t') ∂rademacherStreamMeasure = ∫ z, g z ∂rademacherLaw := by
    rw [← map_coord_rademacher t',
      integral_map (measurable_pi_apply t').aemeasurable
        (by rw [map_coord_rademacher]; exact hg.aestronglyMeasurable)]
  filter_upwards [hce] with ω hω
  rw [hω, hint_eq]

end RademacherInfrastructure

section HighNoiseAndClaimEtaCounterexamples

/-- Counterexample showing that when the signal-to-noise ratio
`Q₀ = μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2))` takes values below `1`,
the logarithmic exponent bound can become negative: on `X = ℝ` with `F x = x`,
`Ftilde x z = x + 100 * z` under i.i.d. Rademacher noise `z_n ∈ {-1, 1}`, `xStar = 0`, `xInit ≡ 0`,
`D = 1`, `CM = 20 / 9`, `CB = 0`, `ρ₁ = ρ₂ = 1 / 2`, `B = 4`, and epoch `k = 2`, all standing VI
and mixing hypotheses (`μ ≤ Lbar`, `μ ≤ 18 * C`, `0 ≤ τ_M`, and `A * Real.log A ≤ B`) hold, yet
`2 + p₂ * Real.log 4 < -2` drives the entire unguarded error bound right-hand side strictly below
`0` while the expected squared error is nonnegative. -/
theorem erratum_main_error_high_noise_counterexample :
    let P := rademacherStreamMeasure
    let ℱ := coordFiltration
    let X : Set ℝ := Set.univ
    let F : ℝ → ℝ := id
    let Ftilde : ℝ → ℝ → ℝ := fun x z ↦ x + 100 * z
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    let xStar : ℝ := 0
    let xInit : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
    let L : ℝ := 1
    let L1Tilde : ℝ := 1
    let μ : ℝ := 1
    let σ : ℝ := 200
    let ζ : ℝ := 0
    let CM : ℝ := 20 / 9
    let CB : ℝ := 0
    let ρ1 : ℝ := 1 / 2
    let ρ2 : ℝ := 1 / 2
    let D : ℝ := 1
    let B : ℕ := 4
    let k : ℕ := 2
    let Lbar := combinedLipschitz L L1Tilde
    let C := combinedMixingConst CM CB
    let ρ := max ρ1 ρ2
    let M := detPrefactor C CM μ
    let τM := effectiveMixingTime C μ ρ
    let T_k := epochSteps k
    let τk := replayGap B k
    let αk := alphaParam τM (τk : ℝ)
    let p1 := logExponent μ M D σ ‖F xStar‖ 1
    let pk := logExponent μ M D σ ‖F xStar‖ k
    let A := 32 * p1 * τM * (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
    let η : ℕ → ℝ := fun j ↦
      merStepSize μ ζ Lbar (logExponent μ M D σ ‖F xStar‖ j) (epochSteps j : ℝ)
    IsClosed X ∧ Convex ℝ X ∧ IsVISolution X F xStar ∧
    IsLipschitzOnSet X F L ∧ IsGenStronglyMonotone X F xStar μ ∧ μ ≤ Lbar ∧
    IsStochasticLipschitz1 Ftilde L1Tilde ∧ (∀ n, 1 ≤ n → Measurable[ℱ n] (ξ n)) ∧
    HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ ∧
    HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1 ∧
    HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2 ∧
    HasBoundedDomainAndInit X xStar (xInit k) D ∧
    μ ≤ 18 * C ∧ 0 ≤ τM ∧ A * Real.log A ≤ (B : ℝ) ∧
    M * (1 + 3 * μ ^ 2 / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) +
      20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
      (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * (αk + 1) *
        (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) <
      ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P := by
  intro P ℱ X F Ftilde ξ xStar xInit L L1Tilde μ σ ζ CM CB ρ1 ρ2 D B k
    Lbar C ρ M τM T_k τk αk p1 pk A η
  have hC_eq : C = 1 / 18 := by
    simp only [C, combinedMixingConst_def, CM, CB]; norm_num
  have hτM_eq : τM = 0 := by
    dsimp only [τM]; rw [effectiveMixingTime_def, hC_eq]; norm_num [μ]
  have hα_eq : αk = 0 := by
    dsimp only [αk]; rw [alphaParam_def, hτM_eq, zero_div]
  have hA_eq : A = 0 := by
    dsimp only [A]; rw [hτM_eq]; ring
  have hM_eq : M = 800 / 9 := by
    dsimp only [M]; rw [detPrefactor_def, hC_eq]; norm_num [CM, μ]
  have hTk_eq : T_k = 4 := by dsimp only [T_k]; rw [epochSteps_def]; norm_num [k]
  have hτk_eq : τk = 1 := by dsimp only [τk]; rw [replayGap_def]; norm_num [B, k]
  have hmean_ftilde : ∀ x : ℝ, ∫ z : ℝ, Ftilde x z ∂rademacherLaw = x := by
    intro x
    rw [integral_rademacherLaw (fun z ↦ x + 100 * z)]
    simp only [smul_eq_mul]; ring
  have hce_ftilde : ∀ (x : ℝ) (t t' : ℕ), 1 ≤ t → t ≤ t' →
      P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)] =ᵐ[P] fun _ ↦ x := by
    intro x t t' ht htt'
    have hgt : t - 1 < t' := by omega
    have hg : StronglyMeasurable (fun z : ℝ ↦ Ftilde x z) :=
      stronglyMeasurable_const.add (stronglyMeasurable_const.mul stronglyMeasurable_id)
    filter_upwards [condExp_coord_gt_eq_integral hgt hg] with ω hω
    dsimp only [P, ℱ, ξ] at hω ⊢
    rw [hω, hmean_ftilde]
  refine ⟨isClosed_univ, convex_univ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Set.mem_univ _, fun y _ ↦ by simp [F, xStar]⟩
  · intro x _ y _; simp [F, L]
  · intro x _; simp [F, xStar, μ, sq]
  · simp only [Lbar, combinedLipschitz_def, L, L1Tilde, μ]; norm_num
  · intro x₁ x₂ z; simp [Ftilde, L1Tilde]
  · intro n hn
    dsimp only [ℱ, ξ]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact coord_adapted m
  · intro x _ t t' ht htt'
    have hgt : t - 1 < t' := by omega
    have hce1 := hce_ftilde x t t' ht htt'
    have hsq_eq : (fun ω' : ℕ → ℝ ↦
        ‖Ftilde x (ξ t' ω') - (P[fun ω'' ↦ Ftilde x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2) =ᵐ[P]
        fun ω' ↦ (100 * ω' t') ^ 2 := by
      filter_upwards [hce1] with ω' hω'
      rw [hω']
      simp only [Ftilde, ξ, Real.norm_eq_abs, sq_abs]
      ring
    have hce2 := condExp_congr_ae (μ := P) (m := ℱ (t - 1)) hsq_eq
    have hg_sq : StronglyMeasurable (fun z : ℝ ↦ (100 * z) ^ 2) :=
      (stronglyMeasurable_const.mul stronglyMeasurable_id).pow 2
    have hce3 := condExp_coord_gt_eq_integral hgt hg_sq
    filter_upwards [hce2, hce3] with ω h2 h3
    dsimp only [P, ℱ] at h2 h3 ⊢
    rw [h2, h3, integral_rademacherLaw (fun z : ℝ ↦ (100 * z) ^ 2)]
    norm_num [σ, ζ]
  · intro t t' ht htt'
    filter_upwards [hce_ftilde xStar t t' ht htt'] with ω hω
    rw [hω]
    simp only [F, id_eq, sub_self, norm_zero]
    positivity
  · intro x _ y _ t t' ht htt'
    filter_upwards [hce_ftilde x t t' ht htt', hce_ftilde y t t' ht htt'] with ω hx hy
    rw [hx, hy]
    simp only [F, id_eq, sub_self, zero_sub, neg_add_cancel, norm_zero]
    positivity
  · refine ⟨Set.mem_univ _, by norm_num [xStar, D], fun _ ↦ Set.mem_univ _,
      fun _ ↦ by norm_num [xInit, D]⟩
  · rw [hC_eq]; norm_num [μ]
  · rw [hτM_eq]
  · rw [hA_eq]; norm_num [B]
  · have hint_nn : 0 ≤ ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω)
        k (T_k + 1) - xStar‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_lt_of_le ?_ hint_nn
    rw [hM_eq, hα_eq, hTk_eq, hτk_eq, hτM_eq]
    have hpk_lt : 2 + pk * Real.log (4 : ℝ) < -2 := by
      dsimp only [pk]
      rw [logExponent_def, hM_eq]
      have hlog4 : Real.log (4 : ℝ) = Real.log (2 ^ 2 : ℝ) := by norm_num
      have hlog_pos : 0 < Real.log (2 ^ 2 : ℝ) := Real.log_pos (by norm_num)
      rw [show (2 ^ k : ℝ) = (2 ^ 2 : ℝ) by norm_num [k], hlog4]
      have harg : μ ^ 2 * (800 / 9) * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) =
          (8100 : ℝ)⁻¹ := by
        simp only [F, xStar, μ, D, σ, id_eq, norm_zero]
        have hmax1 : max (1 : ℝ) (1 ^ 2) = 1 := by norm_num
        rw [hmax1]
        norm_num
      rw [harg, Real.log_inv]
      have hmul : (1 + (Real.log (2 ^ 2 : ℝ))⁻¹ * (-Real.log 8100)) *
          Real.log (2 ^ 2 : ℝ) = Real.log (2 ^ 2 : ℝ) - Real.log 8100 := by
        field_simp [hlog_pos.ne']
        ring
      rw [hmul]
      have hexp4 : Real.exp 6 < 8100 := by
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        calc Real.exp 6 = Real.exp ((6 : ℕ) * 1) := by norm_num
          _ = (Real.exp 1) ^ 6 := Real.exp_nat_mul 1 6
          _ < 3 ^ 6 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
          _ = 729 := by norm_num
          _ < 8100 := by norm_num
      have hlog8100 : 6 < Real.log 8100 := by
        rw [← Real.log_exp 6]
        exact Real.log_lt_log (Real.exp_pos 6) hexp4
      have hlog4_lt : Real.log (2 ^ 2 : ℝ) < 2 := by
        have he2 : (4 : ℝ) < Real.exp 2 := by
          have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          calc (4 : ℝ) < 2.71 ^ 2 := by norm_num
            _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he1 (by norm_num) (by omega)
            _ = Real.exp ((2 : ℕ) * 1) := (Real.exp_nat_mul 1 2).symm
            _ = Real.exp 2 := by norm_num
        rw [show (2 ^ 2 : ℝ) = 4 by norm_num, ← Real.log_exp 2]
        exact Real.log_lt_log (by norm_num) he2
      linarith
    have hLbar_eq : Lbar = 2 := by simp only [Lbar, combinedLipschitz_def, L, L1Tilde]; norm_num
    have hρ_eq : ρ = 1 / 2 := by dsimp only [ρ]; norm_num [ρ1, ρ2]
    rw [hLbar_eq, hρ_eq]
    simp only [F, xStar, id_eq, norm_zero, μ, ζ, D, σ, CM]
    norm_num
    have hdet_bound : (800 / 9 : ℝ) * (515 / 512 : ℝ) ^ (-(4 : ℝ)) * 2 ≤ 200 := by
      have hr : (515 / 512 : ℝ) ^ (-(4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      linarith
    linarith

/-- Counterexample showing that when `Q₀ ∈ (1 / 2, 1)`, `p_k` increases rather than decreases with
`k` and the step-size inequality `η_k ≤ 3 * μ / (8 * (α_k + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))` fails:
on `X = ℝ` with `F x = x`, `Ftilde x z = x + (σ / √2) * z` under i.i.d. Rademacher noise
`z_n ∈ {-1, 1}`, `xStar = 0`, `D = 1`, `ζ = 0`, `L = L1Tilde = 1` (`Lbar = 2`), `CM = 0`,
`CB = 2 / 9`, `ρ₁ = ρ₂ = 1 / 2` (so `C = 2 / 9`, `M = 26 / 9`, `τ_M = 2`), and
`σ = √(26 * exp(-1 / 10000) / 81)` (so `Q₀ = (1 / 2) * exp(1 / 10000) ∈ (1 / 2, 1)`), all
standing VI and mixing hypotheses (`μ ≤ Lbar`, `μ ≤ 18 * C`, `A * Real.log A ≤ B`) hold for
`B = 4` and epoch `k = 2` (`T_2 = 4`, `τ_2 = 1`, `α_2 = 2`), yet `0 < p₁ < p₂` and
`3 * μ / (8 * (α_2 + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) = 3 / 1536 < 3 / 1024 = η_2`. -/
theorem erratum_claim_eta_nonmonotone_counterexample :
    let P := rademacherStreamMeasure
    let ℱ := coordFiltration
    let X : Set ℝ := Set.univ
    let F : ℝ → ℝ := id
    let xStar : ℝ := 0
    let xInit : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
    let L : ℝ := 1
    let L1Tilde : ℝ := 1
    let μ : ℝ := 1
    let ζ : ℝ := 0
    let CM : ℝ := 0
    let CB : ℝ := 2 / 9
    let ρ1 : ℝ := (2 : ℝ)⁻¹
    let ρ2 : ℝ := (2 : ℝ)⁻¹
    let D : ℝ := 1
    let C := combinedMixingConst CM CB
    let ρ := max ρ1 ρ2
    let Lbar := combinedLipschitz L L1Tilde
    let M := detPrefactor C CM μ
    let σ : ℝ := Real.sqrt (26 * Real.exp (-(1 / 10000 : ℝ)) / 81)
    let Ftilde : ℝ → ℝ → ℝ := fun x z ↦ x + (σ / Real.sqrt 2) * z
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    let τM := effectiveMixingTime C μ ρ
    let B : ℕ := 4
    let k : ℕ := 2
    let αk := alphaParam τM (replayGap B k : ℝ)
    let p1 := logExponent μ M D σ ‖F xStar‖ 1
    let pk := logExponent μ M D σ ‖F xStar‖ k
    let A := 32 * p1 * τM * (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
    IsClosed X ∧ Convex ℝ X ∧ IsVISolution X F xStar ∧ IsLipschitzOnSet X F L ∧
    IsGenStronglyMonotone X F xStar μ ∧ μ ≤ Lbar ∧ IsStochasticLipschitz1 Ftilde L1Tilde ∧
    (∀ n, 1 ≤ n → Measurable[ℱ n] (ξ n)) ∧ HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ ∧
    HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1 ∧ HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2 ∧
    HasBoundedDomainAndInit X xStar (xInit k) D ∧ 0 < p1 ∧ p1 < pk ∧
    1 ≤ k ∧ 2 ^ k ≤ B ∧ 2 ^ k ∣ B ∧ μ ≤ 18 * C ∧ A * Real.log A ≤ (B : ℝ) ∧
    3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) <
      merStepSize μ ζ Lbar pk (epochSteps k : ℝ) := by
  intro P ℱ X F xStar xInit L L1Tilde μ ζ CM CB ρ1 ρ2 D C ρ Lbar M σ Ftilde ξ
    τM B k αk p1 pk A
  have hC_eq : C = 2 / 9 := by simp only [C, combinedMixingConst_def, CM, CB]; norm_num
  have hρ_eq : ρ = (2 : ℝ)⁻¹ := by dsimp only [ρ]; norm_num [ρ1, ρ2]
  have hLbar_eq : Lbar = 2 := by simp only [Lbar, combinedLipschitz_def, L, L1Tilde]; norm_num
  have hM_eq : M = 26 / 9 := by dsimp only [M]; rw [detPrefactor_def, hC_eq]; norm_num [CM, μ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hτM_eq : τM = 2 := by
    dsimp only [τM]; rw [effectiveMixingTime_def, hC_eq, hρ_eq]
    have h18 : 18 * (2 / 9 : ℝ) / μ = (2 : ℝ) ^ 2 := by norm_num [μ]
    have hinv : 1 / (2 : ℝ)⁻¹ = 2 := by norm_num
    rw [h18, hinv, Real.log_pow]
    field_simp [hlog2_pos.ne']; ring
  have hTk_eq : epochSteps k = 4 := by rw [epochSteps_def]; norm_num [k]
  have hτk_eq : replayGap B k = 1 := by rw [replayGap_def]; norm_num [B, k]
  have hα_eq : αk = 2 := by dsimp only [αk]; rw [alphaParam_def, hτM_eq, hτk_eq]; norm_num
  have hσ_sq : σ ^ 2 = 26 * Real.exp (-(1 / 10000 : ℝ)) / 81 := Real.sq_sqrt (by positivity)
  have hQ_eq : μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) =
      (2 : ℝ)⁻¹ * Real.exp (1 / 10000) := by
    rw [hM_eq, hσ_sq, Real.exp_neg]
    simp only [F, xStar, id_eq, norm_zero, μ, D]
    have hmax1 : max (1 : ℝ) (1 ^ 2) = 1 := by norm_num
    rw [hmax1]
    field_simp [(Real.exp_pos (1 / 10000)).ne']
    ring
  have hlogQ : Real.log (μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2))) =
      1 / 10000 - Real.log 2 := by
    rw [hQ_eq, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  have hp1_eq : p1 = (1 / 10000 : ℝ) / Real.log 2 := by
    dsimp only [p1]; rw [logExponent_def, hlogQ, pow_one]
    field_simp [hlog2_pos.ne']; ring
  have hpk_eq : pk = 1 / 2 + (1 / 20000 : ℝ) / Real.log 2 := by
    dsimp only [pk]; rw [logExponent_def, hlogQ]
    have hlog4 : Real.log (2 ^ k : ℝ) = 2 * Real.log 2 := by
      rw [Real.log_pow]; norm_num [k]
    rw [hlog4]
    field_simp [hlog2_pos.ne']; ring
  have hp1_pos : 0 < p1 := by rw [hp1_eq]; positivity
  have hp1_lt_pk : p1 < pk := by
    rw [hp1_eq, hpk_eq]
    have h1 : (1 / 10000 : ℝ) / Real.log 2 < (1 / 10000 : ℝ) / (69 / 100) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog2_gt
    have h2 : (0 : ℝ) < (1 / 20000 : ℝ) / Real.log 2 := by positivity
    linarith
  have hmean_ftilde : ∀ x : ℝ, ∫ z : ℝ, Ftilde x z ∂rademacherLaw = x := by
    intro x
    rw [integral_rademacherLaw (fun z ↦ x + (σ / Real.sqrt 2) * z)]
    simp only [smul_eq_mul]; ring
  have hce_ftilde : ∀ (x : ℝ) (t t' : ℕ), 1 ≤ t → t ≤ t' →
      P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)] =ᵐ[P] fun _ ↦ x := by
    intro x t t' ht htt'
    have hgt : t - 1 < t' := by omega
    have hg : StronglyMeasurable (fun z : ℝ ↦ Ftilde x z) :=
      stronglyMeasurable_const.add (stronglyMeasurable_const.mul stronglyMeasurable_id)
    filter_upwards [condExp_coord_gt_eq_integral hgt hg] with ω hω
    dsimp only [P, ℱ, ξ] at hω ⊢
    rw [hω, hmean_ftilde]
  refine ⟨isClosed_univ, convex_univ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hp1_pos, hp1_lt_pk, by norm_num [k], by norm_num [B, k], by norm_num [B, k],
    by rw [hC_eq]; norm_num [μ], ?_, ?_⟩
  · exact ⟨Set.mem_univ _, fun y _ ↦ by simp [F, xStar]⟩
  · intro x _ y _; simp [F, L]
  · intro x _; simp [F, xStar, μ, sq]
  · rw [hLbar_eq]; norm_num [μ]
  · intro x₁ x₂ z; simp [Ftilde, L1Tilde]
  · intro n hn
    dsimp only [ℱ, ξ]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact coord_adapted m
  · intro x _ t t' ht htt'
    have hgt : t - 1 < t' := by omega
    have hce1 := hce_ftilde x t t' ht htt'
    have hsq_eq : (fun ω' : ℕ → ℝ ↦
        ‖Ftilde x (ξ t' ω') - (P[fun ω'' ↦ Ftilde x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2) =ᵐ[P]
        fun ω' ↦ ((σ / Real.sqrt 2) * ω' t') ^ 2 := by
      filter_upwards [hce1] with ω' hω'
      rw [hω']
      simp only [Ftilde, ξ, Real.norm_eq_abs, sq_abs]
      ring
    have hce2 := condExp_congr_ae (μ := P) (m := ℱ (t - 1)) hsq_eq
    have hg_sq : StronglyMeasurable (fun z : ℝ ↦ ((σ / Real.sqrt 2) * z) ^ 2) :=
      (stronglyMeasurable_const.mul stronglyMeasurable_id).pow 2
    have hce3 := condExp_coord_gt_eq_integral hgt hg_sq
    filter_upwards [hce2, hce3] with ω h2 h3
    dsimp only [P, ℱ] at h2 h3 ⊢
    rw [h2, h3, integral_rademacherLaw (fun z : ℝ ↦ ((σ / Real.sqrt 2) * z) ^ 2)]
    simp only [smul_eq_mul, ζ]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hval : (1 / 2 : ℝ) * ((σ / Real.sqrt 2) * (-1)) ^ 2 +
        (1 / 2 : ℝ) * ((σ / Real.sqrt 2) * 1) ^ 2 = σ ^ 2 / 2 := by
      rw [mul_pow, mul_pow, div_pow, hsq2]; ring
    rw [hval]
    linarith [sq_nonneg ‖x - xStar‖]
  · intro t t' ht htt'
    filter_upwards [hce_ftilde xStar t t' ht htt'] with ω hω
    rw [hω]; simp only [F, id_eq, sub_self, norm_zero]; positivity
  · intro x _ y _ t t' ht htt'
    filter_upwards [hce_ftilde x t t' ht htt', hce_ftilde y t t' ht htt'] with ω hx hy
    rw [hx, hy]; simp only [F, id_eq, sub_self, zero_sub, neg_add_cancel, norm_zero]
    positivity
  · refine ⟨Set.mem_univ _, by norm_num [xStar, D], fun _ ↦ Set.mem_univ _,
      fun _ ↦ by norm_num [xInit, D]⟩
  · have hA_pos : 0 < A := by
      dsimp only [A]; rw [hτM_eq, hLbar_eq]; simp only [ζ, μ]; positivity
    have hA_lt1 : A < 1 := by
      dsimp only [A]; rw [hτM_eq, hLbar_eq, hp1_eq]
      simp only [ζ, μ]
      have hdiv : (1 / 10000 : ℝ) / Real.log 2 < (1 / 10000 : ℝ) / (69 / 100) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog2_gt
      linarith
    have hlogA_neg : Real.log A < 0 := Real.log_neg hA_pos hA_lt1
    have hprod_neg : A * Real.log A < 0 := mul_neg_of_pos_of_neg hA_pos hlogA_neg
    exact hprod_neg.le.trans (by norm_num [B])
  · rw [merStepSize_def, hTk_eq, hα_eq, hLbar_eq]
    simp only [μ, ζ]
    refine lt_min (by norm_num) ?_
    have hpk_ge : (1 / 2 : ℝ) ≤ pk := by
      rw [hpk_eq]; linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 20000) hlog2_pos]
    have hlog4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlog4]
    calc (3 : ℝ) * 1 / (8 * (2 + 1) * (0 ^ 2 + 16 * 2 ^ 2))
        = 3 / 1536 := by norm_num
      _ < (1 / 2 : ℝ) * (2 * (69 / 100)) / (1 * 4) := by norm_num
      _ < pk * (2 * Real.log 2) / (1 * ((4 : ℕ) : ℝ)) := by
          have hnum : (1 / 2 : ℝ) * (2 * (69 / 100)) < pk * (2 * Real.log 2) :=
            mul_lt_mul' hpk_ge (by linarith) (by norm_num) (by linarith)
          simp only [Nat.cast_ofNat]
          linarith

end HighNoiseAndClaimEtaCounterexamples

section DeterministicRateCounterexample

/-- Rademacher sign `+1 / -1` attached to a Boolean sample `b : Bool`. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
private lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

private lemma abs_one_add_twenty_boolSign_le (b : Bool) : |1 + 20 * boolSign b| ≤ 21 := by
  cases b <;> norm_num [boolSign]

private lemma measurable_ge_zero_bool : Measurable (fun x : ℝ ↦ decide (0 ≤ x)) :=
  measurable_to_countable' fun b ↦ by
    cases b
    · have heq : (fun x : ℝ ↦ decide (0 ≤ x)) ⁻¹' {false} = Set.Iio 0 := by
        ext x; simp
      rw [heq]; exact measurableSet_Iio
    · have heq : (fun x : ℝ ↦ decide (0 ≤ x)) ⁻¹' {true} = Set.Ici 0 := by
        ext x; simp
      rw [heq]; exact measurableSet_Ici

private lemma boolSign_decide_ae :
    ∀ᵐ z ∂rademacherLaw, boolSign (decide (0 ≤ z)) = z := by
  rw [ae_iff]
  simp [rademacherLaw, boolSign]

private lemma boolSign_coord_ae (n : ℕ) :
    ∀ᵐ ω ∂rademacherStreamMeasure, boolSign (decide (0 ≤ ω n)) = ω n := by
  have hlaw := boolSign_decide_ae
  rw [← map_coord_rademacher n] at hlaw
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hlaw

/-- Exact second-moment lower bound for unconstrained 1D stochastic approximation
`x_{t+1} = x_t - η * ((1 + 20 * boolSign b₁(t)) * x_t + σ * boolSign b₂(t))` driven by independent
Rademacher coordinates under `rademacherStreamMeasure`:
`E[x_t ^ 2] ≥ (1 - 2 * η + 401 * η ^ 2) ^ t` when `x_0 = 1`. -/
private lemma rademacher_mult_add_second_moment_ge (η σ : ℝ)
    (hquad : 0 ≤ 1 - 2 * η + 401 * η ^ 2) :
    ∀ t : ℕ,
      (1 - 2 * η + 401 * η ^ 2) ^ t ≤
        ∫ ω, (saEpochIterates (Set.univ : Set ℝ)
          (fun (x : ℝ) (z : Bool × Bool) ↦
            (1 + 20 * boolSign z.1) * x + σ * boolSign z.2) η 1
          (fun m ↦ (decide (0 ≤ ω (2 * (m + 1) + 1)), decide (0 ≤ ω (2 * (m + 1) + 2))))
          t) ^ 2 ∂rademacherStreamMeasure := by
  set Xseq : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦
    saEpochIterates (Set.univ : Set ℝ)
      (fun (x : ℝ) (z : Bool × Bool) ↦ (1 + 20 * boolSign z.1) * x + σ * boolSign z.2) η 1
      (fun m ↦ (decide (0 ≤ ω (2 * (m + 1) + 1)), decide (0 ≤ ω (2 * (m + 1) + 2)))) t
  set s1 : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ boolSign (decide (0 ≤ ω (2 * (t + 1) + 1)))
  set s2 : ℕ → (ℕ → ℝ) → ℝ := fun t ω ↦ boolSign (decide (0 ≤ ω (2 * (t + 1) + 2)))
  have hs_meas_base : Measurable (fun x : ℝ ↦ boolSign (decide (0 ≤ x))) :=
    (measurable_of_countable boolSign).comp measurable_ge_zero_bool
  have hX_rec : ∀ t ω, Xseq (t + 1) ω =
      (1 - η * (1 + 20 * s1 t ω)) * Xseq t ω - η * σ * s2 t ω := by
    intro t ω
    dsimp only [Xseq, s1, s2]
    rw [saEpochIterates_succ, viProjStep_def, Metric.nearestPointProj_of_mem (Set.mem_univ _),
      smul_eq_mul]
    ring
  have hX_adapt : ∀ t : ℕ, Measurable[coordFiltration (2 * t + 2)] (Xseq t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have heq : Xseq (t + 1) = fun ω ↦
          (1 - η * (1 + 20 * s1 t ω)) * Xseq t ω - η * σ * s2 t ω :=
        funext (hX_rec t)
      rw [heq]
      have h1 : Measurable[coordFiltration (2 * (t + 1) + 2)] (Xseq t) :=
        ih.mono (coordFiltration.mono (by omega)) le_rfl
      have hc1 : Measurable[coordFiltration (2 * (t + 1) + 2)] (s1 t) := by
        have hm : Measurable[coordFiltration (2 * (t + 1) + 1)] (fun ω : ℕ → ℝ ↦
            ω (2 * (t + 1) + 1)) := coord_adapted (2 * (t + 1))
        exact (hs_meas_base.comp hm).mono (coordFiltration.mono (by omega)) le_rfl
      have hc2 : Measurable[coordFiltration (2 * (t + 1) + 2)] (s2 t) := by
        have hm : Measurable[coordFiltration (2 * (t + 1) + 2)] (fun ω : ℕ → ℝ ↦
            ω (2 * (t + 1) + 2)) := by
          simpa [show 2 * (t + 1) + 1 + 1 = 2 * (t + 1) + 2 by omega] using
            coord_adapted (2 * (t + 1) + 1)
        exact hs_meas_base.comp hm
      exact ((measurable_const.sub (measurable_const.mul
        (measurable_const.add (measurable_const.mul hc1)))).mul h1).sub
        (measurable_const.mul hc2)
  have hX_bound : ∀ t ω, |Xseq t ω| ≤ (1 + 21 * |η| + |η| * |σ|) ^ t := by
    intro t
    induction t with
    | zero => intro ω; simp [Xseq]
    | succ t ih =>
      intro ω
      rw [hX_rec t ω]
      have hpow_ge1 : (1 : ℝ) ≤ (1 + 21 * |η| + |η| * |σ|) ^ t :=
        one_le_pow₀ (by linarith [abs_nonneg η, mul_nonneg (abs_nonneg η) (abs_nonneg σ)])
      have hc_coef : |1 - η * (1 + 20 * s1 t ω)| ≤ 1 + 21 * |η| := by
        calc |1 - η * (1 + 20 * s1 t ω)|
            ≤ |1| + |η * (1 + 20 * s1 t ω)| := abs_sub _ _
          _ = 1 + |η| * |1 + 20 * s1 t ω| := by rw [abs_one, abs_mul]
          _ ≤ 1 + |η| * 21 := add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (abs_one_add_twenty_boolSign_le _) (abs_nonneg _))
          _ = 1 + 21 * |η| := by ring
      have hs2_abs : |s2 t ω| = 1 := by
        dsimp only [s2]; cases decide (0 ≤ ω (2 * (t + 1) + 2)) <;> norm_num [boolSign]
      calc |(1 - η * (1 + 20 * s1 t ω)) * Xseq t ω - η * σ * s2 t ω|
          ≤ |(1 - η * (1 + 20 * s1 t ω)) * Xseq t ω| + |η * σ * s2 t ω| := abs_sub _ _
        _ = |1 - η * (1 + 20 * s1 t ω)| * |Xseq t ω| + |η| * |σ| * |s2 t ω| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ (1 + 21 * |η|) * (1 + 21 * |η| + |η| * |σ|) ^ t +
              |η| * |σ| * (1 + 21 * |η| + |η| * |σ|) ^ t := by
            rw [hs2_abs, mul_one]
            exact add_le_add (mul_le_mul hc_coef (ih ω) (abs_nonneg _) (by positivity))
              (le_mul_of_one_le_right (by positivity) hpow_ge1)
        _ = (1 + 21 * |η| + |η| * |σ|) ^ (t + 1) := by rw [pow_succ]; ring
  have hmean_zero : ∫ z : ℝ, boolSign (decide (0 ≤ z)) ∂rademacherLaw = 0 := by
    have heq : ∫ z : ℝ, boolSign (decide (0 ≤ z)) ∂rademacherLaw = ∫ z : ℝ, z ∂rademacherLaw :=
      integral_congr_ae boolSign_decide_ae
    rw [heq, integral_rademacherLaw (fun z : ℝ ↦ z)]; norm_num
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hind1 : IndepFun (Xseq t) (s1 t) rademacherStreamMeasure := by
      have hind_raw : IndepFun (Xseq t) (fun ω : ℕ → ℝ ↦ ω (2 * (t + 1) + 1))
          rademacherStreamMeasure := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left
          (indepFun_coord_gt (m := 2 * t + 2) (t' := 2 * (t + 1) + 1) (by omega))
          (hX_adapt t).comap_le
      exact hind_raw.comp measurable_id hs_meas_base
    set A_rv : (ℕ → ℝ) → ℝ := fun ω ↦ (1 - η * (1 + 20 * s1 t ω)) * Xseq t ω
    have hind_pair : IndepFun A_rv (s2 t) rademacherStreamMeasure := by
      have hm_left : Measurable[coordFiltration (2 * (t + 1) + 1)] A_rv := by
        have hXt' : Measurable[coordFiltration (2 * (t + 1) + 1)] (Xseq t) :=
          (hX_adapt t).mono (coordFiltration.mono (by omega)) le_rfl
        have hc1 : Measurable[coordFiltration (2 * (t + 1) + 1)] (s1 t) :=
          hs_meas_base.comp (coord_adapted (2 * (t + 1)))
        exact (measurable_const.sub (measurable_const.mul
          (measurable_const.add (measurable_const.mul hc1)))).mul hXt'
      have hind_raw : IndepFun A_rv (fun ω : ℕ → ℝ ↦ ω (2 * (t + 1) + 2))
          rademacherStreamMeasure := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left
          (indepFun_coord_gt (m := 2 * (t + 1) + 1) (t' := 2 * (t + 1) + 2) (by omega))
          hm_left.comap_le
      exact hind_raw.comp measurable_id hs_meas_base
    have hA_meas : Measurable A_rv :=
      (measurable_const.sub (measurable_const.mul
        (measurable_const.add (measurable_const.mul
          (hs_meas_base.comp (measurable_pi_apply _)))))).mul
        ((hX_adapt t).mono (coordFiltration.le _) le_rfl)
    have hA_bound : ∀ ω, |A_rv ω| ≤ (1 + 21 * |η|) * (1 + 21 * |η| + |η| * |σ|) ^ t := by
      intro ω; dsimp only [A_rv]; rw [abs_mul]
      refine mul_le_mul ?_ (hX_bound t ω) (abs_nonneg _) (by positivity)
      calc |1 - η * (1 + 20 * s1 t ω)|
          ≤ |1| + |η * (1 + 20 * s1 t ω)| := abs_sub _ _
        _ = 1 + |η| * |1 + 20 * s1 t ω| := by rw [abs_one, abs_mul]
        _ ≤ 1 + |η| * 21 := add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (abs_one_add_twenty_boolSign_le _) (abs_nonneg _))
        _ = 1 + 21 * |η| := by ring
    have hA_int : Integrable A_rv rademacherStreamMeasure :=
      Integrable.of_bound hA_meas.aestronglyMeasurable
        ((1 + 21 * |η|) * (1 + 21 * |η| + |η| * |σ|) ^ t)
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hA_bound ω)
    have hA_sq_int : Integrable (fun ω ↦ (A_rv ω) ^ 2) rademacherStreamMeasure :=
      Integrable.of_bound (hA_meas.pow_const 2).aestronglyMeasurable
        (((1 + 21 * |η|) * (1 + 21 * |η| + |η| * |σ|) ^ t) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hA_bound ω) 2)
    have hs2_meas : Measurable (s2 t) := hs_meas_base.comp (measurable_pi_apply _)
    have hs2_int : Integrable (s2 t) rademacherStreamMeasure :=
      Integrable.of_bound hs2_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [s2]; rw [Real.norm_eq_abs]
          cases decide (0 ≤ ω (2 * (t + 1) + 2)) <;> norm_num [boolSign])
    have hs2_zero : ∫ ω, s2 t ω ∂rademacherStreamMeasure = 0 := by
      dsimp only [s2]
      have hmap : ∫ z : ℝ, boolSign (decide (0 ≤ z)) ∂(rademacherStreamMeasure.map
          (fun ω : ℕ → ℝ ↦ ω (2 * (t + 1) + 2))) =
          ∫ ω : ℕ → ℝ, boolSign (decide (0 ≤ ω (2 * (t + 1) + 2))) ∂rademacherStreamMeasure :=
        integral_map (measurable_pi_apply (2 * (t + 1) + 2)).aemeasurable
          hs_meas_base.aestronglyMeasurable
      rw [← hmap, map_coord_rademacher]
      exact hmean_zero
    have hcross2_zero : ∫ ω, A_rv ω * s2 t ω ∂rademacherStreamMeasure = 0 := by
      have hind_mul := hind_pair.integral_mul_eq_mul_integral hA_meas.aestronglyMeasurable
        hs2_meas.aestronglyMeasurable
      simp only [Pi.mul_apply] at hind_mul
      rw [hind_mul, hs2_zero, mul_zero]
    have hge_Asq : ∫ ω, (A_rv ω) ^ 2 ∂rademacherStreamMeasure ≤
        ∫ ω, (Xseq (t + 1) ω) ^ 2 ∂rademacherStreamMeasure := by
      have hdecomp : ∀ ω, (Xseq (t + 1) ω) ^ 2 =
          (A_rv ω) ^ 2 - (2 * η * σ) * (A_rv ω * s2 t ω) + (η * σ) ^ 2 := by
        intro ω; rw [hX_rec t ω]
        have hsq1 : (s2 t ω) ^ 2 = 1 := boolSign_sq _
        dsimp only [A_rv]; linear_combination (η * σ) ^ 2 * hsq1
      have hint_cross : Integrable (fun ω ↦ A_rv ω * s2 t ω) rademacherStreamMeasure :=
        hind_pair.integrable_mul hA_int hs2_int
      have hint_diff : Integrable
          (fun ω ↦ (A_rv ω) ^ 2 - (2 * η * σ) * (A_rv ω * s2 t ω))
          rademacherStreamMeasure :=
        hA_sq_int.sub (hint_cross.const_mul (2 * η * σ))
      simp_rw [hdecomp]
      rw [integral_add hint_diff (integrable_const _),
        integral_sub hA_sq_int (hint_cross.const_mul (2 * η * σ)),
        integral_const_mul, hcross2_zero, mul_zero, sub_zero,
        integral_const, probReal_univ, one_smul]
      linarith [sq_nonneg (η * σ)]
    have hAsq_eval : ∫ ω, (A_rv ω) ^ 2 ∂rademacherStreamMeasure =
        (1 - 2 * η + 401 * η ^ 2) * ∫ ω, (Xseq t ω) ^ 2 ∂rademacherStreamMeasure := by
      have hind_sq : IndepFun (fun ω ↦ (Xseq t ω) ^ 2)
          (fun ω : ℕ → ℝ ↦ (1 - η * (1 + 20 * s1 t ω)) ^ 2) rademacherStreamMeasure :=
        hind1.comp (measurable_id.pow_const 2)
          ((measurable_const.sub (measurable_const.mul
            (measurable_const.add (measurable_const.mul measurable_id)))).pow_const 2)
      have heq_mul : (fun ω ↦ (A_rv ω) ^ 2) =
          fun ω ↦ (Xseq t ω) ^ 2 * (1 - η * (1 + 20 * s1 t ω)) ^ 2 := by
        ext ω; dsimp only [A_rv]; ring
      have hind_mul := hind_sq.integral_mul_eq_mul_integral
        (((hX_adapt t).mono (coordFiltration.le _) le_rfl).pow_const 2).aestronglyMeasurable
        (((measurable_const.sub (measurable_const.mul
          (measurable_const.add (measurable_const.mul
            (hs_meas_base.comp (measurable_pi_apply _)))))).pow_const 2)).aestronglyMeasurable
      simp only [Pi.mul_apply] at hind_mul
      rw [heq_mul, hind_mul]
      have hfac : ∫ ω : ℕ → ℝ, (1 - η * (1 + 20 * s1 t ω)) ^ 2 ∂rademacherStreamMeasure =
          1 - 2 * η + 401 * η ^ 2 := by
        have hae_eq : ∀ᵐ ω ∂rademacherStreamMeasure,
            (1 - η * (1 + 20 * s1 t ω)) ^ 2 =
              (1 - η * (1 + 20 * ω (2 * (t + 1) + 1))) ^ 2 := by
          filter_upwards [boolSign_coord_ae (2 * (t + 1) + 1)] with ω hω
          dsimp only [s1]; rw [hω]
        rw [integral_congr_ae hae_eq]
        let g : ℝ → ℝ := fun z ↦ (1 - η * (1 + 20 * z)) ^ 2
        have hg : StronglyMeasurable g :=
          ((stronglyMeasurable_const.sub (stronglyMeasurable_const.mul
            (stronglyMeasurable_const.add (stronglyMeasurable_const.mul
              stronglyMeasurable_id)))).pow 2)
        have hmap : ∫ z : ℝ, g z ∂(rademacherStreamMeasure.map
            (fun ω : ℕ → ℝ ↦ ω (2 * (t + 1) + 1))) =
            ∫ ω : ℕ → ℝ, g (ω (2 * (t + 1) + 1)) ∂rademacherStreamMeasure :=
          integral_map (measurable_pi_apply (2 * (t + 1) + 1)).aemeasurable hg.aestronglyMeasurable
        change ∫ ω : ℕ → ℝ, g (ω (2 * (t + 1) + 1)) ∂rademacherStreamMeasure = _
        rw [← hmap, map_coord_rademacher, integral_rademacherLaw g]
        dsimp only [g]; simp only [smul_eq_mul]; ring
      rw [hfac, mul_comm]
    rw [pow_succ']
    calc (1 - 2 * η + 401 * η ^ 2) * (1 - 2 * η + 401 * η ^ 2) ^ t
        ≤ (1 - 2 * η + 401 * η ^ 2) * ∫ ω, (Xseq t ω) ^ 2 ∂rademacherStreamMeasure :=
          mul_le_mul_of_nonneg_left ih hquad
      _ = ∫ ω, (A_rv ω) ^ 2 ∂rademacherStreamMeasure := hAsq_eval.symm
      _ ≤ ∫ ω, (Xseq (t + 1) ω) ^ 2 ∂rademacherStreamMeasure := hge_Asq

/-- Counterexample showing that replacing the deterministic decay base denominator `16 * (α_k + 1)`
by `8 * (α_k + 1)` yields a false error bound: on `X = ℝ` with `F x = x`, `xStar = 0`,
`xInit ≡ 1`, `D = 2`, and multiplicative-plus-tiny-additive Rademacher oracle `Ftilde x (b₁, b₂) =
(1 + 20 * boolSign b₁) * x + (σ / √2) * boolSign b₂` on `Ξ = Bool × Bool` (`L = 1`, `L1Tilde = 21`,
`Lbar = 22`, `μ = 1`, `ζ = 20 * √2`, `CM = 0`, `CB = (1 / 18) * 2 ^ (1 / 1000)`, `ρ₁ = ρ₂ = 1 / 2`,
so `C = (1 / 18) * 2 ^ (1 / 1000)`, `τ_M = 1 / 1000`, `M < 3`), all standing VI and mixing
hypotheses, all explicit regime hypotheses (`1 ≤ Q₀`, `μ ≤ Lbar`, `μ ≤ 18 * C`,
`A * Real.log A ≤ B`), and the step-size bound
`η_k ≤ 3 * μ / (8 * (α_k + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))` hold at epoch `k = 30` with
`B = 2 ^ 30` (`T_k = 2 ^ 30`, `τ_k = 1`, `α_k = 1 / 1000`), yet the expected squared error strictly
exceeds the right-hand side with denominator `8 * (α_k + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)`. -/
theorem erratum_main_error_det_rate_counterexample :
    let P := rademacherStreamMeasure
    let ℱ : Filtration ℕ
        (MeasurableSpace.pi (m := fun _ : ℕ ↦ (inferInstance : MeasurableSpace ℝ))) :=
      { seq := fun n ↦ coordFiltration (2 * n + 2)
        mono' := fun _ _ hmn ↦ coordFiltration.mono (by omega)
        le' := fun n ↦ coordFiltration.le (2 * n + 2) }
    let X : Set ℝ := Set.univ
    let F : ℝ → ℝ := id
    let σ : ℝ := Real.exp (-131072)
    let Ftilde : ℝ → Bool × Bool → ℝ :=
      fun x z ↦ (1 + 20 * boolSign z.1) * x + (σ / Real.sqrt 2) * boolSign z.2
    let ξ : ℕ → (ℕ → ℝ) → Bool × Bool :=
      fun n ω ↦ (decide (0 ≤ ω (2 * n + 1)), decide (0 ≤ ω (2 * n + 2)))
    let xStar : ℝ := 0
    let xInit : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 1
    let L : ℝ := 1
    let L1Tilde : ℝ := 21
    let μ : ℝ := 1
    let ζ : ℝ := 20 * Real.sqrt 2
    let CM : ℝ := 0
    let CB : ℝ := (1 / 18 : ℝ) * (2 : ℝ) ^ (1 / 1000 : ℝ)
    let ρ1 : ℝ := (2 : ℝ)⁻¹
    let ρ2 : ℝ := (2 : ℝ)⁻¹
    let D : ℝ := 2
    let B : ℕ := 2 ^ 30
    let k : ℕ := 30
    let Lbar := combinedLipschitz L L1Tilde
    let C := combinedMixingConst CM CB
    let ρ := max ρ1 ρ2
    let M := detPrefactor C CM μ
    let τM := effectiveMixingTime C μ ρ
    let T_k := epochSteps k
    let τk := replayGap B k
    let αk := alphaParam τM (τk : ℝ)
    let p1 := logExponent μ M D σ ‖F xStar‖ 1
    let pk := logExponent μ M D σ ‖F xStar‖ k
    let A := 32 * p1 * τM * (ζ ^ 2 + 16 * Lbar ^ 2) / (3 * μ ^ 2)
    let η : ℕ → ℝ := fun j ↦
      merStepSize μ ζ Lbar (logExponent μ M D σ ‖F xStar‖ j) (epochSteps j : ℝ)
    IsClosed X ∧
    Convex ℝ X ∧
    IsVISolution X F xStar ∧
    IsLipschitzOnSet X F L ∧
    IsGenStronglyMonotone X F xStar μ ∧
    μ ≤ Lbar ∧
    IsStochasticLipschitz1 Ftilde L1Tilde ∧
    (∀ n, Measurable[ℱ n] (ξ n)) ∧
    HasStateDependentNoise P ℱ X Ftilde ξ xStar σ ζ ∧
    HasOptimalBiasDecay P ℱ F Ftilde ξ xStar CM ρ1 ∧
    HasDiffBiasDecay P ℱ X F Ftilde ξ CB ρ2 ∧
    HasBoundedDomainAndInit X xStar (xInit k) D ∧
    1 ≤ k ∧
    2 ^ k ≤ B ∧
    2 ^ k ∣ B ∧
    μ ≤ 18 * C ∧
    1 ≤ μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2)) ∧
    A * Real.log A ≤ (B : ℝ) ∧
    η k ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) ∧
    M * (1 + 3 * μ ^ 2 / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) +
      20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
      (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * ((Nat.ceil αk : ℝ) + 1) *
        (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) <
      ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P := by
  intro P ℱ X F σ Ftilde ξ xStar xInit L L1Tilde μ ζ CM CB ρ1 ρ2 D B k
    Lbar C ρ M τM T_k τk αk p1 pk A η
  have hζ_sq : ζ ^ 2 = 800 := by
    dsimp only [ζ]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hLbar_eq : Lbar = 22 := by simp only [Lbar, combinedLipschitz_def, L, L1Tilde]; norm_num
  have hC_eq : C = (1 / 18 : ℝ) * (2 : ℝ) ^ (1 / 1000 : ℝ) := by
    simp only [C, combinedMixingConst_def, CM, CB]
    ring
  have hρ_eq : ρ = (2 : ℝ)⁻¹ := by dsimp only [ρ]; norm_num [ρ1, ρ2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hτM_eq : τM = 1 / 1000 := by
    dsimp only [τM]; rw [effectiveMixingTime_def, hC_eq, hρ_eq]
    have h18 : 18 * ((1 / 18 : ℝ) * (2 : ℝ) ^ (1 / 1000 : ℝ)) / μ = (2 : ℝ) ^ (1 / 1000 : ℝ) := by
      simp only [μ, div_one]; ring
    have hinv : 1 / (2 : ℝ)⁻¹ = 2 := by norm_num
    rw [h18, hinv, Real.log_rpow (by norm_num)]
    field_simp [hlog2_pos.ne']
  have hTk_eq : T_k = 2 ^ 30 := by dsimp only [T_k]; rw [epochSteps_def]
  have hτk_eq : τk = 1 := by
    dsimp only [τk, B, k]; rw [replayGap_def]
    exact Nat.div_self (pow_pos Nat.zero_lt_two 30)
  have hα_eq : αk = 1 / 1000 := by dsimp only [αk]; rw [alphaParam_def, hτM_eq, hτk_eq]; norm_num
  have h2rpow_lt2 : (2 : ℝ) ^ (1 / 1000 : ℝ) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
      (by norm_num : (1 / 1000 : ℝ) < 1)
  have h2rpow_gt1 : 1 < (2 : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hM_gt2 : 2 < M := by
    dsimp only [M]; rw [detPrefactor_def, hC_eq]
    simp only [CM, μ]
    set r0 : ℝ := (2 : ℝ) ^ (1 / 1000 : ℝ)
    have hr0_pos : 0 < r0 := lt_trans zero_lt_one h2rpow_gt1
    have hm1 : 2 + 4 * ((1 / 18 : ℝ) * r0) / 1 ≤
        max (2 + 4 * ((1 / 18 : ℝ) * r0) / 1) (40 * 0 / 1) := le_max_left _ _
    linarith
  have hM_lt3 : M < 3 := by
    dsimp only [M]; rw [detPrefactor_def, hC_eq]
    simp only [CM, μ]
    set r0 : ℝ := (2 : ℝ) ^ (1 / 1000 : ℝ)
    have hr0_lt2 : r0 < 2 := h2rpow_lt2
    exact max_lt (by linarith) (by norm_num)
  have hσ_pos : 0 < σ := Real.exp_pos _
  have hσ_sq : σ ^ 2 = Real.exp (-262144) := by
    dsimp only [σ]; rw [sq, ← Real.exp_add]; norm_num
  set Q₀ := μ ^ 2 * M * max 1 (D ^ 2) / (3 * (6 * σ ^ 2 + 4 * ‖F xStar‖ ^ 2))
  have hQ_gt : Real.exp 262141 < Q₀ := by
    dsimp only [Q₀]; rw [hσ_sq]
    simp only [F, xStar, id_eq, norm_zero, μ, D]
    have hmax4 : max (1 : ℝ) (2 ^ 2) = 4 := by norm_num
    rw [hmax4]
    have h1 : Real.exp (-(3 : ℝ)) < 4 * M / 18 := by
      have he3 : (8 : ℝ) < Real.exp 3 := by
        have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by omega)
          _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_nat_mul 1 3).symm
          _ = Real.exp 3 := by norm_num
      rw [Real.exp_neg]
      have hinv : (Real.exp 3)⁻¹ < (8 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he3
      linarith
    set E0 : ℝ := Real.exp (-262144) with hE0_def
    have hE0_pos : 0 < E0 := Real.exp_pos _
    calc Real.exp 262141
        = Real.exp (-(3 : ℝ)) * E0⁻¹ := by
          rw [hE0_def, Real.exp_neg 262144, inv_inv, ← Real.exp_add]
          congr 1; norm_num
      _ < (4 * M / 18) * E0⁻¹ :=
          mul_lt_mul_of_pos_right h1 (inv_pos.mpr hE0_pos)
      _ = 1 ^ 2 * M * 4 / (3 * (6 * E0 + 4 * 0 ^ 2)) := by ring
  have hQ_lt : Q₀ < Real.exp 262144 := by
    dsimp only [Q₀]; rw [hσ_sq]
    simp only [F, xStar, id_eq, norm_zero, μ, D]
    have hmax4 : max (1 : ℝ) (2 ^ 2) = 4 := by norm_num
    rw [hmax4]
    set E1 : ℝ := Real.exp 262144 with hE1_def
    have hE1_pos : 0 < E1 := Real.exp_pos _
    have hE_inv : Real.exp (-262144) = E1⁻¹ := by rw [hE1_def, Real.exp_neg]
    rw [hE_inv]
    calc 1 ^ 2 * M * 4 / (3 * (6 * E1⁻¹ + 4 * 0 ^ 2))
        = (2 * M / 9) * E1 := by field_simp [hE1_pos.ne']; ring
      _ < 1 * E1 := mul_lt_mul_of_pos_right (by linarith) hE1_pos
      _ = E1 := one_mul _
  have hQ_ge1 : 1 ≤ Q₀ := (Real.one_le_exp (by norm_num)).trans hQ_gt.le
  have hlogQ_gt : (262141 : ℝ) < Real.log Q₀ := by
    rw [← Real.log_exp 262141]
    exact Real.log_lt_log (Real.exp_pos _) hQ_gt
  have hlogQ_lt : Real.log Q₀ < 262144 := by
    rw [← Real.log_exp 262144]
    exact Real.log_lt_log (zero_lt_one.trans_le hQ_ge1) hQ_lt
  have hce_ftilde : ∀ (x : ℝ) (t t' : ℕ), 1 ≤ t → t ≤ t' →
      P[fun ω' ↦ Ftilde x (ξ t' ω') | ℱ (t - 1)] =ᵐ[P] fun _ ↦ x := by
    intro x t t' ht htt'
    have hgt1 : 2 * (t - 1) + 2 < 2 * t' + 1 := by omega
    have hgt2 : 2 * (t - 1) + 2 < 2 * t' + 2 := by omega
    have hint_c : ∀ m : ℕ, Integrable (fun ω : ℕ → ℝ ↦ ω m) P := by
      intro m
      have hm : Integrable id rademacherLaw := by
        refine Integrable.of_bound stronglyMeasurable_id.aestronglyMeasurable 1 ?_
        rw [ae_iff]; simp [rademacherLaw]
      rw [← map_coord_rademacher m] at hm
      exact (integrable_map_measure hm.1 (measurable_pi_apply m).aemeasurable).mp hm
    have hce1 := condExp_coord_gt_eq_integral hgt1 stronglyMeasurable_id
    have hce2 := condExp_coord_gt_eq_integral hgt2 stronglyMeasurable_id
    have hmean0 : ∫ z : ℝ, z ∂rademacherLaw = 0 := by
      rw [integral_rademacherLaw (fun z : ℝ ↦ z)]; norm_num
    have hae_lin : (fun ω' : ℕ → ℝ ↦ Ftilde x (ξ t' ω')) =ᵐ[P]
        fun ω' ↦ x + ((20 * x) * ω' (2 * t' + 1) + (σ / Real.sqrt 2) * ω' (2 * t' + 2)) := by
      filter_upwards [boolSign_coord_ae (2 * t' + 1), boolSign_coord_ae (2 * t' + 2)]
        with ω' h1 h2
      dsimp only [Ftilde, ξ]
      rw [h1, h2]; ring
    have hint_lin1 : Integrable (fun ω' : ℕ → ℝ ↦ (20 * x) * ω' (2 * t' + 1)) P :=
      (hint_c (2 * t' + 1)).const_mul (20 * x)
    have hint_lin2 : Integrable (fun ω' : ℕ → ℝ ↦ (σ / Real.sqrt 2) * ω' (2 * t' + 2)) P :=
      (hint_c (2 * t' + 2)).const_mul (σ / Real.sqrt 2)
    have hcongr := condExp_congr_ae (μ := P) (m := ℱ (t - 1)) hae_lin
    have hce_sum :
        P[fun ω' : ℕ → ℝ ↦ x + ((20 * x) * ω' (2 * t' + 1) + (σ / Real.sqrt 2) * ω' (2 * t' + 2)) |
          ℱ (t - 1)] =ᵐ[P] fun _ ↦ x := by
      have hadd1 := condExp_add (integrable_const x) (hint_lin1.add hint_lin2) (ℱ (t - 1))
      have hadd2 := condExp_add hint_lin1 hint_lin2 (ℱ (t - 1))
      have hsm1 := condExp_smul (20 * x) (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1)) (ℱ (t - 1)) (μ := P)
      have hsm2 :=
        condExp_smul (σ / Real.sqrt 2) (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 2)) (ℱ (t - 1)) (μ := P)
      have hadd1' :
          P[fun ω' ↦ x + ((20 * x) * ω' (2 * t' + 1) + (σ / Real.sqrt 2) * ω' (2 * t' + 2)) |
            ℱ (t - 1)] =ᵐ[P]
          P[fun _ ↦ x | ℱ (t - 1)] +
            P[fun ω' ↦ (20 * x) * ω' (2 * t' + 1) + (σ / Real.sqrt 2) * ω' (2 * t' + 2) |
              ℱ (t - 1)] := hadd1
      have hadd2' :
          P[fun ω' ↦ (20 * x) * ω' (2 * t' + 1) + (σ / Real.sqrt 2) * ω' (2 * t' + 2) |
            ℱ (t - 1)] =ᵐ[P]
          P[fun ω' ↦ (20 * x) * ω' (2 * t' + 1) | ℱ (t - 1)] +
            P[fun ω' ↦ (σ / Real.sqrt 2) * ω' (2 * t' + 2) | ℱ (t - 1)] := hadd2
      have hsm1' : P[fun ω' ↦ (20 * x) * ω' (2 * t' + 1) | ℱ (t - 1)] =ᵐ[P]
          (20 * x) • P[fun ω' ↦ ω' (2 * t' + 1) | ℱ (t - 1)] := hsm1
      have hsm2' : P[fun ω' ↦ (σ / Real.sqrt 2) * ω' (2 * t' + 2) | ℱ (t - 1)] =ᵐ[P]
          (σ / Real.sqrt 2) • P[fun ω' ↦ ω' (2 * t' + 2) | ℱ (t - 1)] := hsm2
      filter_upwards [hadd1', hadd2', hsm1', hsm2', hce1, hce2]
        with ω ha1 ha2 hs1 hs2 hc1 hc2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hs1 hs2
      rw [ha1, condExp_const (ℱ.le (t - 1)) x, ha2, hs1, hs2]
      dsimp only [ℱ]
      change x + (20 * x *
        P[fun ω' ↦ id (ω' (2 * t' + 1)) | coordFiltration (2 * (t - 1) + 2)] ω +
        σ / Real.sqrt 2 *
          P[fun ω' ↦ id (ω' (2 * t' + 2)) | coordFiltration (2 * (t - 1) + 2)] ω) = x
      rw [hc1, hc2]; simp only [id_eq, hmean0]; ring
    exact hcongr.trans hce_sum
  have hp1_ub : p1 < 2 ^ 19 := by
    dsimp only [p1]; rw [logExponent_def, pow_one]
    change 1 + (Real.log 2)⁻¹ * Real.log Q₀ < 2 ^ 19
    have h1 : (Real.log 2)⁻¹ * Real.log Q₀ < (69 / 100 : ℝ)⁻¹ * 262144 :=
      mul_lt_mul'' (inv_strictAnti₀ (by norm_num) hlog2_gt) hlogQ_lt
        (inv_nonneg.mpr hlog2_pos.le) (Real.log_nonneg hQ_ge1)
    linarith
  have hB_ok : A * Real.log A ≤ (B : ℝ) := by
    have hA_pos : 0 < A := by
      dsimp only [A, p1]; rw [logExponent_def, hτM_eq, hLbar_eq, hζ_sq]
      simp only [μ, pow_one]
      have hpos_p1 : 0 < 1 + (Real.log 2)⁻¹ * Real.log Q₀ := by
        linarith [mul_nonneg (inv_nonneg.mpr hlog2_pos.le) (Real.log_nonneg hQ_ge1)]
      positivity
    have hA_ub : A < 2 ^ 26 := by
      dsimp only [A]; rw [hτM_eq, hLbar_eq, hζ_sq]; simp only [μ]
      calc 32 * p1 * (1 / 1000) * (800 + 16 * 22 ^ 2) / (3 * 1 ^ 2)
          = (34176 / 375 : ℝ) * p1 := by ring
        _ < (34176 / 375 : ℝ) * (2 ^ 19 : ℝ) := mul_lt_mul_of_pos_left hp1_ub (by norm_num)
        _ < 2 ^ 26 := by norm_num
    rcases le_or_gt A 1 with hle1 | hgt1
    · have hneg : Real.log A ≤ 0 := Real.log_nonpos hA_pos.le hle1
      have hprod : A * Real.log A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_pos.le hneg
      exact hprod.trans (by norm_num [B])
    · have hA_ub2' : A < 35000000 := by
        dsimp only [A]; rw [hτM_eq, hLbar_eq, hζ_sq]; simp only [μ]
        have hp1_ub2 : p1 < 380000 := by
          dsimp only [p1]; rw [logExponent_def, pow_one]
          change 1 + (Real.log 2)⁻¹ * Real.log Q₀ < 380000
          have h1 : (Real.log 2)⁻¹ * Real.log Q₀ < (69 / 100 : ℝ)⁻¹ * 262144 :=
            mul_lt_mul'' (inv_strictAnti₀ (by norm_num) hlog2_gt) hlogQ_lt
              (inv_nonneg.mpr hlog2_pos.le) (Real.log_nonneg hQ_ge1)
          linarith
        calc 32 * p1 * (1 / 1000) * (800 + 16 * 22 ^ 2) / (3 * 1 ^ 2)
            = (34176 / 375 : ℝ) * p1 := by ring
          _ < (34176 / 375 : ℝ) * (380000 : ℝ) := mul_lt_mul_of_pos_left hp1_ub2 (by norm_num)
          _ < 35000000 := by norm_num
      have hlogA : Real.log A < 26 := by
        have hl : Real.log A < Real.log (2 ^ 26 : ℝ) := Real.log_lt_log hA_pos hA_ub
        rw [Real.log_pow] at hl
        norm_num at hl
        nlinarith [hlog2_lt]
      calc A * Real.log A ≤ (35000000 : ℝ) * 26 :=
            mul_le_mul hA_ub2'.le hlogA.le (Real.log_pos hgt1).le (by norm_num)
        _ ≤ (1073741824 : ℝ) := by norm_num
        _ = (B : ℝ) := by dsimp only [B]; norm_num
  have hlogTk_pos : 0 < Real.log (T_k : ℝ) := by
    rw [hTk_eq]; exact Real.log_pos (by norm_num)
  have hpk_log_eq : pk * Real.log (T_k : ℝ) = Real.log (T_k : ℝ) + Real.log Q₀ := by
    dsimp only [pk]; rw [logExponent_def, hTk_eq]
    have hcast : ((2 ^ 30 : ℕ) : ℝ) = (2 ^ k : ℝ) := by norm_num [k]
    rw [hcast]
    have hlpos : 0 < Real.log (2 ^ k : ℝ) := by rw [← hcast]; exact Real.log_pos (by norm_num)
    field_simp [hlpos.ne']; ring
  have hηk_eq : η k = 1 / 45568 := by
    dsimp only [η]; rw [merStepSize_def, hLbar_eq]
    change min (3 * μ / (16 * (ζ ^ 2 + 16 * 22 ^ 2)))
      (pk * Real.log (T_k : ℝ) / (μ * (T_k : ℝ))) = 1 / 45568
    have hleft : 3 * μ / (16 * (ζ ^ 2 + 16 * 22 ^ 2)) = 1 / 45568 := by
      rw [hζ_sq]; norm_num [μ]
    rw [hleft, min_eq_left_iff, hpk_log_eq, hTk_eq]
    simp only [μ, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlog_pos' : 0 < Real.log (2 ^ 30 : ℝ) := Real.log_pos (by norm_num)
    have h2_30 : ((2 : ℝ) ^ 30) = 1073741824 := by norm_num
    rw [h2_30] at hlog_pos' ⊢
    have hmul_rhs : (1 / 45568 : ℝ) * 1073741824 < 23564 := by norm_num
    rw [le_div_iff₀ (by norm_num)]
    linarith [hlogQ_gt, hlog_pos', hmul_rhs]
  have hclaim_eta_ok : η k ≤ 3 * μ / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)) := by
    rw [hηk_eq, hα_eq, hLbar_eq, hζ_sq]; norm_num [μ]
  refine ⟨isClosed_univ, convex_univ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num [k], le_rfl, dvd_rfl, ?_, hQ_ge1, hB_ok, hclaim_eta_ok, ?_⟩
  · exact ⟨Set.mem_univ _, fun y _ ↦ by simp [F, xStar]⟩
  · intro x _ y _; simp [F, L]
  · intro x _; simp [F, xStar, μ, sq]
  · rw [hLbar_eq]; norm_num [μ]
  · intro x₁ x₂ z
    dsimp only [Ftilde, L1Tilde]
    have hsub : (1 + 20 * boolSign z.1) * x₁ + (σ / Real.sqrt 2) * boolSign z.2 -
        ((1 + 20 * boolSign z.1) * x₂ + (σ / Real.sqrt 2) * boolSign z.2) =
        (1 + 20 * boolSign z.1) * (x₁ - x₂) := by ring
    rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_one_add_twenty_boolSign_le z.1) (abs_nonneg _)
  · intro n
    dsimp only [ξ]
    have hm1 : Measurable[ℱ n] (fun ω : ℕ → ℝ ↦ ω (2 * n + 1)) :=
      (coord_adapted (2 * n)).mono (coordFiltration.mono (by omega)) le_rfl
    have hm2 : Measurable[ℱ n] (fun ω : ℕ → ℝ ↦ ω (2 * n + 2)) := by
      simpa [show 2 * n + 1 + 1 = 2 * n + 2 by omega] using coord_adapted (2 * n + 1)
    exact (measurable_ge_zero_bool.comp hm1).prodMk (measurable_ge_zero_bool.comp hm2)
  · intro x _ t t' ht htt'
    have hce_x := hce_ftilde x t t' ht htt'
    have hsq_eq : (fun ω' : ℕ → ℝ ↦
        ‖Ftilde x (ξ t' ω') - (P[fun ω'' ↦ Ftilde x (ξ t' ω'') | ℱ (t - 1)]) ω'‖ ^ 2) =ᵐ[P]
        fun ω' ↦ (400 * x ^ 2 + σ ^ 2 / 2) +
          (40 * x * (σ / Real.sqrt 2)) * (ω' (2 * t' + 1) * ω' (2 * t' + 2)) := by
      filter_upwards [hce_x, boolSign_coord_ae (2 * t' + 1), boolSign_coord_ae (2 * t' + 2)]
        with ω' hce h1 h2
      rw [hce]
      dsimp only [Ftilde, ξ]
      rw [Real.norm_eq_abs, sq_abs]
      have hs1_sq : (boolSign (decide (0 ≤ ω' (2 * t' + 1)))) ^ 2 = 1 := boolSign_sq _
      have hs2_sq : (boolSign (decide (0 ≤ ω' (2 * t' + 2)))) ^ 2 = 1 := boolSign_sq _
      have hprod : boolSign (decide (0 ≤ ω' (2 * t' + 1))) *
          boolSign (decide (0 ≤ ω' (2 * t' + 2))) = ω' (2 * t' + 1) * ω' (2 * t' + 2) := by
        rw [h1, h2]
      have hsq_div2 : (σ / Real.sqrt 2) ^ 2 = σ ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
      calc ((1 + 20 * boolSign (decide (0 ≤ ω' (2 * t' + 1)))) * x +
              (σ / Real.sqrt 2) * boolSign (decide (0 ≤ ω' (2 * t' + 2))) - x) ^ 2
          = 400 * x ^ 2 * (boolSign (decide (0 ≤ ω' (2 * t' + 1)))) ^ 2 +
              (σ / Real.sqrt 2) ^ 2 * (boolSign (decide (0 ≤ ω' (2 * t' + 2)))) ^ 2 +
              (40 * x * (σ / Real.sqrt 2)) * (boolSign (decide (0 ≤ ω' (2 * t' + 1))) *
                boolSign (decide (0 ≤ ω' (2 * t' + 2)))) := by ring
        _ = (400 * x ^ 2 + σ ^ 2 / 2) +
              (40 * x * (σ / Real.sqrt 2)) * (ω' (2 * t' + 1) * ω' (2 * t' + 2)) := by
            rw [hs1_sq, hs2_sq, hsq_div2, hprod]; ring
    have hprod_int : Integrable (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2)) P := by
      have hm_prod : Measurable (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2)) :=
        (measurable_pi_apply (2 * t' + 1)).mul (measurable_pi_apply (2 * t' + 2))
      refine Integrable.of_bound hm_prod.aestronglyMeasurable 1 ?_
      filter_upwards [boolSign_coord_ae (2 * t' + 1), boolSign_coord_ae (2 * t' + 2)]
        with ω' h1 h2
      rw [← h1, ← h2, Real.norm_eq_abs, abs_mul]
      cases decide (0 ≤ ω' (2 * t' + 1)) <;> cases decide (0 ≤ ω' (2 * t' + 2)) <;>
        norm_num [boolSign]
    have hce_prod_zero :
        P[fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2) | ℱ (t - 1)] =ᵐ[P] 0 := by
      have hm_le : ℱ (t - 1) ≤ coordFiltration (2 * t' + 1) := coordFiltration.mono (by omega)
      have htower := condExp_condExp_of_le hm_le (coordFiltration.le (2 * t' + 1))
        (f := fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2)) (μ := P)
      have hc2_int : Integrable (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 2)) P := by
        have hm2' : Measurable (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 2)) :=
          measurable_pi_apply (2 * t' + 2)
        refine Integrable.of_bound hm2'.aestronglyMeasurable 1 ?_
        filter_upwards [boolSign_coord_ae (2 * t' + 2)] with ω' h2
        rw [← h2, Real.norm_eq_abs]
        cases decide (0 ≤ ω' (2 * t' + 2)) <;> norm_num [boolSign]
      have hm1_meas : StronglyMeasurable[coordFiltration (2 * t' + 1)]
          (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1)) :=
        (coord_adapted (2 * t')).stronglyMeasurable
      have hpull := condExp_stronglyMeasurable_mul_of_bound (coordFiltration.le (2 * t' + 1))
        hm1_meas hc2_int 1
        (by
          filter_upwards [boolSign_coord_ae (2 * t' + 1)] with ω' h1
          rw [← h1, Real.norm_eq_abs]
          cases decide (0 ≤ ω' (2 * t' + 1)) <;> norm_num [boolSign])
      have hce2 := condExp_coord_gt_eq_integral (m := 2 * t' + 1) (t' := 2 * t' + 2) (by omega)
        stronglyMeasurable_id
      have hmean0 : ∫ z : ℝ, z ∂rademacherLaw = 0 := by
        rw [integral_rademacherLaw (fun z : ℝ ↦ z)]; norm_num
      have hinner0 :
          P[fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2) |
            coordFiltration (2 * t' + 1)] =ᵐ[P] 0 := by
        have hpull' :
            P[fun ω'' : ℕ → ℝ ↦ ω'' (2 * t' + 1) * ω'' (2 * t' + 2) |
              coordFiltration (2 * t' + 1)] =ᵐ[P]
              (fun ω'' : ℕ → ℝ ↦ ω'' (2 * t' + 1)) *
                P[fun ω'' : ℕ → ℝ ↦ ω'' (2 * t' + 2) | coordFiltration (2 * t' + 1)] := hpull
        filter_upwards [hpull', hce2] with ω' hp hc
        simp only [Pi.mul_apply, Pi.zero_apply] at hp ⊢
        rw [hp]
        change ω' (2 * t' + 1) * P[fun ω'' : ℕ → ℝ ↦ id (ω'' (2 * t' + 2)) |
          coordFiltration (2 * t' + 1)] ω' = 0
        rw [hc]; simp only [id_eq, hmean0, mul_zero]
      have hz0 : (P[0 | ℱ (t - 1)] : (ℕ → ℝ) → ℝ) =ᵐ[P] 0 :=
        Filter.Eventually.of_forall
          (fun ω' ↦ congrFun (condExp_zero (μ := P) (m := ℱ (t - 1))) ω')
      filter_upwards [htower.symm, condExp_congr_ae (m := ℱ (t - 1)) hinner0, hz0]
        with ω' ht hc hz
      rw [ht, hc, hz]
    have hce_congr := condExp_congr_ae (μ := P) (m := ℱ (t - 1)) hsq_eq
    have hadd_f : (fun ω' : ℕ → ℝ ↦ (400 * x ^ 2 + σ ^ 2 / 2) +
        (40 * x * (σ / Real.sqrt 2)) * (ω' (2 * t' + 1) * ω' (2 * t' + 2))) =
        (fun _ : ℕ → ℝ ↦ 400 * x ^ 2 + σ ^ 2 / 2) +
          (40 * x * (σ / Real.sqrt 2)) •
            (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2)) := by
      ext ω'; simp [smul_eq_mul]
    have hce_add : P[fun ω' : ℕ → ℝ ↦ (400 * x ^ 2 + σ ^ 2 / 2) +
        (40 * x * (σ / Real.sqrt 2)) * (ω' (2 * t' + 1) * ω' (2 * t' + 2)) | ℱ (t - 1)] =ᵐ[P]
        P[fun _ : ℕ → ℝ ↦ 400 * x ^ 2 + σ ^ 2 / 2 | ℱ (t - 1)] +
          P[(40 * x * (σ / Real.sqrt 2)) •
            fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2) | ℱ (t - 1)] := by
      rw [hadd_f]
      exact condExp_add (integrable_const (400 * x ^ 2 + σ ^ 2 / 2))
        (hprod_int.const_mul (40 * x * (σ / Real.sqrt 2))) (ℱ (t - 1))
    have hce_smul := condExp_smul (40 * x * (σ / Real.sqrt 2))
      (fun ω' : ℕ → ℝ ↦ ω' (2 * t' + 1) * ω' (2 * t' + 2)) (ℱ (t - 1)) (μ := P)
    filter_upwards [hce_congr, hce_add, hce_smul, hce_prod_zero] with ω h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 h3 h4
    rw [h1, h2, condExp_const (ℱ.le (t - 1)) _, h3, h4, mul_zero, add_zero, hζ_sq]
    simp only [xStar, sub_zero, Real.norm_eq_abs, sq_abs]
    linarith
  · intro t t' ht htt'
    filter_upwards [hce_ftilde xStar t t' ht htt'] with ω hω
    rw [hω]; simp only [F, id_eq, sub_self, norm_zero]; positivity
  · intro x _ y _ t t' ht htt'
    filter_upwards [hce_ftilde x t t' ht htt', hce_ftilde y t t' ht htt'] with ω hx hy
    rw [hx, hy]; simp only [F, id_eq, sub_self, zero_sub, neg_add_cancel, norm_zero]
    positivity
  · refine ⟨Set.mem_univ _, by norm_num [xStar, D], fun _ ↦ Set.mem_univ _,
      fun _ ↦ by norm_num [xInit, D]⟩
  · rw [hC_eq]; simp only [μ]
    calc (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 1000 : ℝ) := h2rpow_gt1.le
      _ = 18 * ((1 / 18 : ℝ) * (2 : ℝ) ^ (1 / 1000 : ℝ)) := by ring
  · -- Final inequality: RHS_unguarded < LHS_exact
    obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 2 ^ 30 := ⟨2 ^ 30, rfl⟩
    have hTk_N : T_k = N := hTk_eq.trans hN_eq.symm
    have hdiv1 : B / 2 ^ k = 1 := by
      dsimp only [B, k]; exact Nat.div_self (pow_pos Nat.zero_lt_two 30)
    have hmer_eq : ∀ (ω : ℕ → ℝ) (m : ℕ),
        merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (m + 1) =
          saEpochIterates (Set.univ : Set ℝ)
            (fun (x : ℝ) (z : Bool × Bool) ↦
              (1 + 20 * boolSign z.1) * x + (σ / Real.sqrt 2) * boolSign z.2)
            (1 / 45568) 1
            (fun s ↦ (decide (0 ≤ ω (2 * (s + 1) + 1)), decide (0 ≤ ω (2 * (s + 1) + 2))))
            m := by
      intro ω m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [merIterate_succ _ _ _ _ _ _ _ (by omega : 1 ≤ m + 1), saEpochIterates_succ, ih,
          hηk_eq, hdiv1, mul_one]
    have hlhs_eq : ∫ ω, ‖merIterate X Ftilde B η (fun j ↦ xInit j ω) (fun n ↦ ξ n ω) k (T_k + 1) -
        xStar‖ ^ 2 ∂P =
        ∫ ω, (saEpochIterates (Set.univ : Set ℝ)
          (fun (x : ℝ) (z : Bool × Bool) ↦
            (1 + 20 * boolSign z.1) * x + (σ / Real.sqrt 2) * boolSign z.2)
          (1 / 45568) 1
          (fun m ↦ (decide (0 ≤ ω (2 * (m + 1) + 1)), decide (0 ≤ ω (2 * (m + 1) + 2))))
          N) ^ 2 ∂rademacherStreamMeasure := by
      rw [hTk_N]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hmer_eq ω N]
      change ‖_ - (0 : ℝ)‖ ^ 2 = _
      rw [sub_zero, Real.norm_eq_abs, sq_abs]
    rw [hlhs_eq]
    have hquad_pos : 0 ≤ 1 - 2 * (1 / 45568 : ℝ) + 401 * (1 / 45568 : ℝ) ^ 2 := by norm_num
    have hlhs_ge := rademacher_mult_add_second_moment_ge (1 / 45568) (σ / Real.sqrt 2) hquad_pos N
    -- 2. Compare the unguarded RHS against `(1 - 2 u + 401 u^2)^N`
    let u : ℝ := 1 / 45568
    let base8 : ℝ := 1 + 3 * (1 : ℝ) ^ 2 / (8 * (1 / 1000 + 1) * (800 + 16 * 22 ^ 2))
    have hN_real : (N : ℝ) = 1073741824 := by rw [hN_eq]; norm_num
    have hbase8_pos : 0 < base8 := by dsimp only [base8]; norm_num
    have hpow_base8_pos : 0 < base8 ^ N := pow_pos hbase8_pos _
    have hbern : 150 ≤ ((1 - 2 * u + 401 * u ^ 2) * base8) ^ N := by
      have hbase_prod : 1 + 300 * u ^ 2 ≤ (1 - 2 * u + 401 * u ^ 2) * base8 := by
        dsimp only [u, base8]; norm_num
      have hb1 : (1 : ℝ) + (N : ℝ) * (300 * u ^ 2) ≤ (1 + 300 * u ^ 2) ^ N :=
        one_add_mul_le_pow (by dsimp only [u]; norm_num) N
      have hb2 : (1 + 300 * u ^ 2) ^ N ≤
          ((1 - 2 * u + 401 * u ^ 2) * base8) ^ N :=
        pow_le_pow_left₀ (by dsimp only [u]; norm_num) hbase_prod N
      have hnum150 : (150 : ℝ) ≤ 1 + (N : ℝ) * (300 * u ^ 2) := by
        rw [hN_real]; dsimp only [u]; norm_num
      exact hnum150.trans (hb1.trans hb2)
    have hdet_lt : M * (1 + 3 * μ ^ 2 / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
        (D ^ 2 + 1) < (1 / 2 : ℝ) * (1 - 2 * u + 401 * u ^ 2) ^ N := by
      rw [hα_eq, hLbar_eq, hTk_N, hζ_sq]
      simp only [μ, D]
      change M * base8 ^ (-(N : ℝ)) * (2 ^ 2 + 1) < (1 / 2 : ℝ) * (1 - 2 * u + 401 * u ^ 2) ^ N
      have hpow_base8_N : 0 < base8 ^ N := hpow_base8_pos
      have hbern_N : 150 ≤ ((1 - 2 * u + 401 * u ^ 2) * base8) ^ N := hbern
      rw [Real.rpow_neg hbase8_pos.le, Real.rpow_natCast]
      have hM5 : M * 5 < 15 := by linarith [hM_lt3]
      have hMD : M * (base8 ^ N)⁻¹ * (2 ^ 2 + 1) < 15 * (base8 ^ N)⁻¹ := by
        have hfive : (2 : ℝ) ^ 2 + 1 = 5 := by norm_num
        rw [hfive, mul_right_comm]
        exact mul_lt_mul_of_pos_right hM5 (inv_pos.mpr hpow_base8_N)
      refine hMD.trans_le ?_
      rw [mul_pow] at hbern_N
      have hmul : 150 * (base8 ^ N)⁻¹ ≤ (1 - 2 * u + 401 * u ^ 2) ^ N := by
        calc 150 * (base8 ^ N)⁻¹
            ≤ ((1 - 2 * u + 401 * u ^ 2) ^ N * base8 ^ N) * (base8 ^ N)⁻¹ :=
              mul_le_mul_of_nonneg_right hbern_N (inv_nonneg.mpr hpow_base8_N.le)
          _ = (1 - 2 * u + 401 * u ^ 2) ^ N :=
              mul_inv_cancel_right₀ hpow_base8_N.ne' _
      calc 15 * (base8 ^ N)⁻¹
          ≤ 75 * (base8 ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hpow_base8_N.le)
        _ = (1 / 2 : ℝ) * (150 * (base8 ^ N)⁻¹) := by
            rw [← mul_assoc]; norm_num
        _ ≤ (1 / 2 : ℝ) * (1 - 2 * u + 401 * u ^ 2) ^ N :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
    have hceil_eq : Nat.ceil αk = 1 := by
      rw [hα_eq]
      exact (Nat.ceil_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩
    have hbase8_exp : base8 ^ N ≤ Real.exp 110000 := by
      have hb_le : base8 ≤ Real.exp (1 / 10000) := by
        have h1 : base8 ≤ 1 / 10000 + 1 := by dsimp only [base8]; norm_num
        exact h1.trans (Real.add_one_le_exp (1 / 10000))
      calc base8 ^ N
          ≤ (Real.exp (1 / 10000)) ^ N :=
            pow_le_pow_left₀ hbase8_pos.le hb_le _
        _ = Real.exp ((N : ℝ) * (1 / 10000 : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp 110000 := Real.exp_le_exp.mpr (by rw [hN_real]; norm_num)
    have hlhs_exp_lb : Real.exp (-110000) ≤ (1 - 2 * u + 401 * u ^ 2) ^ N := by
      have hinv_ge : Real.exp (-110000) ≤ (base8 ^ N)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hpow_base8_pos hbase8_exp
      rw [mul_pow] at hbern
      calc Real.exp (-110000) = 1 * Real.exp (-110000) := (one_mul _).symm
        _ ≤ 150 * Real.exp (-110000) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
        _ ≤ 150 * (base8 ^ N)⁻¹ := mul_le_mul_of_nonneg_left hinv_ge (by norm_num)
        _ ≤ ((1 - 2 * u + 401 * u ^ 2) ^ N * base8 ^ N) * (base8 ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_right hbern (inv_nonneg.mpr hpow_base8_pos.le)
        _ = (1 - 2 * u + 401 * u ^ 2) ^ N :=
            mul_inv_cancel_right₀ hpow_base8_pos.ne' _
    have hstoch_lt :
        20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
          (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * ((Nat.ceil αk : ℝ) + 1) *
            (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) <
        (1 / 2 : ℝ) * (1 - 2 * u + 401 * u ^ 2) ^ N := by
      rw [hceil_eq, hpk_log_eq, hTk_N, hσ_sq]
      simp only [CM, F, xStar, id_eq, norm_zero, μ, zero_pow (by decide : 2 ≠ 0),
        zero_mul, zero_div, mul_zero, zero_add, add_zero, Nat.cast_one]
      have hlogTk_ub : Real.log (N : ℝ) < 30 := by
        rw [hN_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        norm_num
        nlinarith [hlog2_lt]
      have hcoef_ub : 3 * (2 + (Real.log (N : ℝ) + Real.log Q₀)) /
          (1 ^ 2 * (N : ℝ)) * (1 + 1) * 6 < 1 := by
        have hsum_ub : 2 + (Real.log (N : ℝ) + Real.log Q₀) < 524288 := by
          linarith [hlogTk_ub, hlogQ_lt]
        have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_real]; norm_num
        calc 3 * (2 + (Real.log (N : ℝ) + Real.log Q₀)) /
              (1 ^ 2 * (N : ℝ)) * (1 + 1) * 6
            < 3 * (524288 : ℝ) / (1 ^ 2 * (N : ℝ)) * (1 + 1) * 6 := by
              refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ?_ (by norm_num))
                (by norm_num)
              exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsum_ub (by norm_num))
                (by linarith)
          _ < 1 := by rw [hN_real]; norm_num
      calc 3 * (2 + (Real.log (N : ℝ) + Real.log Q₀)) /
            (1 ^ 2 * (N : ℝ)) * (1 + 1) * (6 * Real.exp (-262144))
          = (3 * (2 + (Real.log (N : ℝ) + Real.log Q₀)) /
              (1 ^ 2 * (N : ℝ)) * (1 + 1) * 6) * Real.exp (-262144) :=
            (mul_assoc _ 6 _).symm
        _ < 1 * Real.exp (-262144) :=
            mul_lt_mul_of_pos_right hcoef_ub (Real.exp_pos _)
        _ = Real.exp (-262144) := one_mul _
        _ < (1 / 2 : ℝ) * Real.exp (-110000) := by
            have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have hexp_diff : Real.exp (-262144) * 2 <
                Real.exp (-262144) * Real.exp 1 :=
              mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
            rw [← Real.exp_add] at hexp_diff
            have hexp_le : Real.exp (-262144 + 1) ≤ Real.exp (-110000) :=
              Real.exp_le_exp.mpr (by norm_num)
            have hlt2 : Real.exp (-262144) * 2 < Real.exp (-110000) :=
              hexp_diff.trans_le hexp_le
            calc Real.exp (-262144)
                = (1 / 2 : ℝ) * (Real.exp (-262144) * 2) := by
                  rw [mul_comm _ (2 : ℝ), ← mul_assoc]; norm_num
              _ < (1 / 2 : ℝ) * Real.exp (-110000) :=
                  mul_lt_mul_of_pos_left hlt2 (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (1 - 2 * u + 401 * u ^ 2) ^ N :=
            mul_le_mul_of_nonneg_left hlhs_exp_lb (by norm_num)
    have hsum_lt :
        M * (1 + 3 * μ ^ 2 / (8 * (αk + 1) * (ζ ^ 2 + 16 * Lbar ^ 2))) ^ (-(T_k : ℝ)) *
            (D ^ 2 + 1) +
          20 * (CM * ρ ^ (τM + (τk : ℝ) - 1) / μ) * (1 + 3 / (128 * (αk + 1))) +
          (3 * (2 + pk * Real.log (T_k : ℝ)) / (μ ^ 2 * (T_k : ℝ))) * ((Nat.ceil αk : ℝ) + 1) *
            (6 * σ ^ 2 + 25 * CM ^ 2 * ρ ^ (2 * (τk - 1)) + 4 * ‖F xStar‖ ^ 2) <
        (1 - 2 * u + 401 * u ^ 2) ^ N := by
      have hadd := add_lt_add hdet_lt hstoch_lt
      have hhalves : (1 / 2 : ℝ) * (1 - 2 * u + 401 * u ^ 2) ^ N +
          (1 / 2 : ℝ) * (1 - 2 * u + 401 * u ^ 2) ^ N =
          (1 - 2 * u + 401 * u ^ 2) ^ N := by
        rw [← add_mul]; norm_num
      rw [hhalves] at hadd
      rwa [add_assoc]
    exact hsum_lt.trans_le hlhs_ge

end DeterministicRateCounterexample

end Papers.arxiv_2601_01502
