module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2610_07162.Defs

/-!
# Market Filtration Adaptedness, OCE Risk Measures, and Payoff Regularity

This module formalizes the discrete-time market measurability properties, nominal deep-hedging
Optimized Certainty Equivalent (OCE) risk theory, closed-form CVaR / entropic / Mean--CVaR
variational identities, contingent-claim Lipschitz bounds, and smooth softplus CVaR approximations
of `arXiv:2610.07162v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_07162.measurable_pathPrefix_of_adapted`,
  `Papers.arxiv_2610_07162.measurable_holdingsAt_of_adapted`,
  `Papers.arxiv_2610_07162.measurable_pnl_of_adapted`,
  `Papers.arxiv_2610_07162.measurable_pnlWithCost_of_adapted`
* `Papers.arxiv_2610_07162.dhLoss_integral_inf_eq_oceRisk`,
  `Papers.arxiv_2610_07162.IsOCELoss.continuous`, `Papers.arxiv_2610_07162.oceRisk_zero`,
  `Papers.arxiv_2610_07162.bcfOCERisk`, `Papers.arxiv_2610_07162.isConvexRiskMeasure_bcfOCERisk`
* `Papers.arxiv_2610_07162.isOCELoss_cvarOCELoss`,
  `Papers.arxiv_2610_07162.oceRisk_cvarOCELoss_eq_expectedShortfall`,
  `Papers.arxiv_2610_07162.isOCELoss_entropicOCELoss`,
  `Papers.arxiv_2610_07162.oceRisk_entropicOCELoss_eq_entropicRisk`
* `Papers.arxiv_2610_07162.isOCELoss_mixedOCELoss`,
  `Papers.arxiv_2610_07162.oceRisk_mixedOCELoss_eq`,
  `Papers.arxiv_2610_07162.oceRisk_meanCVaR_eq`
* `Papers.arxiv_2610_07162.lipschitzWith_europeanCallPayoff`,
  `Papers.arxiv_2610_07162.lipschitzWith_asianCallPayoff`,
  `Papers.arxiv_2610_07162.smoothCVaROCELoss`,
  `Papers.arxiv_2610_07162.isOCELoss_smoothCVaROCELoss`,
  `Papers.arxiv_2610_07162.tendsto_smoothCVaROCELoss_atTop`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  `\label{sec:short-setup}`, `\label{eq:pnl-transaction-cost}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_07162

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Filtered Probability Space Adaptedness -/

section MarketMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {r d T k : ℕ}

private lemma prevHoldingsAt_eq (δ : HedgingArchitecture r d T k)
    (θ : Fin T → Fin k → ℝ) (X : Fin d → Fin (T + 1) → ℝ) (t : Fin T) :
    prevHoldingsAt δ θ X t = if t.val = 0 then 0
      else holdingsAt δ θ X ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) t.isLt⟩ := rfl

variable {X : Ω → Fin d → Fin (T + 1) → ℝ} {δ : HedgingArchitecture r d T k}
  {θ : Fin T → Fin k → ℝ}

/-- If each coordinate $X_t^i$ is $\mathcal{F}_t$-measurable, then the history prefix $X_{0:t}$ is
$\mathcal{F}_t$-measurable. -/
theorem measurable_pathPrefix_of_adapted (ℱ : Filtration (Fin (T + 1)) mΩ)
    (hX : ∀ i t, Measurable[ℱ t] (fun ω ↦ X ω i t)) (t : Fin (T + 1)) :
    Measurable[ℱ t] (fun ω ↦ pathPrefix (X ω) t) := by
  let _ : MeasurableSpace Ω := ℱ t
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun s ↦ ?_
  let s' : Fin (T + 1) := ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.succ_le_of_lt t.isLt)⟩
  exact (hX i s').mono (ℱ.mono (Fin.mk_le_of_le_val (Nat.le_of_lt_succ s.isLt))) le_rfl

/-- If $X$ is adapted to $\mathcal{F}$ and each policy map $\delta_t^{\theta_t}$ is measurable,
then the holdings $\delta_t^\theta(X_{0:t})$ at date $t$ are $\mathcal{F}_t$-measurable. -/
theorem measurable_holdingsAt_of_adapted (ℱ : Filtration (Fin (T + 1)) mΩ)
    (hX : ∀ i t, Measurable[ℱ t] (fun ω ↦ X ω i t)) (hδ : ∀ t, Measurable (δ t (θ t))) (t : Fin T) :
    Measurable[ℱ t.castSucc] (fun ω ↦ holdingsAt δ θ (X ω) t) :=
  (hδ t).comp (measurable_pathPrefix_of_adapted ℱ hX t.castSucc)

/-- Previous-date holdings $\delta_{t-1}^\theta(X_{0:t-1})$ with $\delta_{-1}^\theta = 0$ are
$\mathcal{F}_t$-measurable whenever $X$ is adapted and each $\delta_t^{\theta_t}$ is measurable. -/
theorem measurable_prevHoldingsAt_of_adapted (ℱ : Filtration (Fin (T + 1)) mΩ)
    (hX : ∀ i t, Measurable[ℱ t] (fun ω ↦ X ω i t)) (hδ : ∀ t, Measurable (δ t (θ t))) (t : Fin T) :
    Measurable[ℱ t.castSucc] (fun ω ↦ prevHoldingsAt δ θ (X ω) t) := by
  simp_rw [prevHoldingsAt_eq]; split_ifs with ht
  · let _ : MeasurableSpace Ω := ℱ t.castSucc; exact measurable_const
  · let t' : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) t.isLt⟩
    exact (measurable_holdingsAt_of_adapted ℱ hX hδ t').mono
      (ℱ.mono (Fin.castSucc_le_castSucc_iff.mpr (Nat.pred_le t.val))) le_rfl

private lemma measurable_trajectory_last (ℱ : Filtration (Fin (T + 1)) mΩ)
    (hX : ∀ i t, Measurable[ℱ t] (fun ω ↦ X ω i t)) : Measurable[ℱ (Fin.last T)] X := by
  let _ : MeasurableSpace Ω := ℱ (Fin.last T)
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
    (hX i t).mono (ℱ.mono (Fin.le_last t)) le_rfl

/-- If $X$ is adapted to $\mathcal{F}$, each $\delta_t^{\theta_t}$ is measurable, and $\Phi$ is
measurable, then terminal profit and loss $\mathrm{PnL}(\theta, X)$ is
$\mathcal{F}_T$-measurable. -/
theorem measurable_pnl_of_adapted (ℱ : Filtration (Fin (T + 1)) mΩ) (hr : r ≤ d) (p₀ : ℝ)
    (hX : ∀ i t, Measurable[ℱ t] (fun ω ↦ X ω i t)) (hδ : ∀ t, Measurable (δ t (θ t)))
    {Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ} (hΦ : Measurable Φ) :
    Measurable[ℱ (Fin.last T)] (fun ω ↦ pnl hr p₀ δ Φ θ (X ω)) := by
  have hhold : ∀ t : Fin T, Measurable[ℱ (Fin.last T)] (fun ω ↦ holdingsAt δ θ (X ω) t) :=
    fun t ↦ (measurable_holdingsAt_of_adapted ℱ hX hδ t).mono (ℱ.mono (Fin.le_last _)) le_rfl
  have htraj := measurable_trajectory_last ℱ hX
  let _ : MeasurableSpace Ω := ℱ (Fin.last T)
  simp_rw [pnl_def, assetPrices_apply]
  refine (measurable_const.add (Finset.measurable_sum Finset.univ fun t _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_)).sub (hΦ.comp htraj)
  exact (measurable_pi_iff.mp (hhold t) j).mul
    (((hX (Fin.castLE hr j) t.succ).mono (ℱ.mono (Fin.le_last _)) le_rfl).sub
      ((hX (Fin.castLE hr j) t.castSucc).mono (ℱ.mono (Fin.le_last _)) le_rfl))

/-- Cumulative proportional transaction costs $\mathrm{TC}_c(\theta, X)$ are
$\mathcal{F}_T$-measurable whenever $X$ is adapted and each $\delta_t^{\theta_t}$ is measurable. -/
theorem measurable_transactionCost_of_adapted (ℱ : Filtration (Fin (T + 1)) mΩ) (hr : r ≤ d)
    (c : ℝ) (hX : ∀ i t, Measurable[ℱ t] (fun ω ↦ X ω i t)) (hδ : ∀ t, Measurable (δ t (θ t))) :
    Measurable[ℱ (Fin.last T)] (fun ω ↦ transactionCost hr c δ θ (X ω)) := by
  have hhold : ∀ t : Fin T, Measurable[ℱ (Fin.last T)] (fun ω ↦ holdingsAt δ θ (X ω) t) :=
    fun t ↦ (measurable_holdingsAt_of_adapted ℱ hX hδ t).mono (ℱ.mono (Fin.le_last _)) le_rfl
  have hprev : ∀ t : Fin T, Measurable[ℱ (Fin.last T)] (fun ω ↦ prevHoldingsAt δ θ (X ω) t) :=
    fun t ↦ (measurable_prevHoldingsAt_of_adapted ℱ hX hδ t).mono (ℱ.mono (Fin.le_last _)) le_rfl
  let _ : MeasurableSpace Ω := ℱ (Fin.last T)
  simp_rw [transactionCost_def, assetPrices_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact (continuous_abs.measurable.comp
    ((hX (Fin.castLE hr j) t.castSucc).mono (ℱ.mono (Fin.le_last _)) le_rfl)).mul
    (continuous_abs.measurable.comp
      ((measurable_pi_iff.mp (hhold t) j).sub (measurable_pi_iff.mp (hprev t) j)))

/-- Terminal profit and loss net of proportional transaction costs $\mathrm{PnL}_c(\theta, X)$ is
$\mathcal{F}_T$-measurable whenever $X$ is adapted, each $\delta_t^{\theta_t}$ is measurable, and
$\Phi$ is measurable. -/
theorem measurable_pnlWithCost_of_adapted (ℱ : Filtration (Fin (T + 1)) mΩ) (hr : r ≤ d)
    (p₀ c : ℝ) (hX : ∀ i t, Measurable[ℱ t] (fun ω ↦ X ω i t)) (hδ : ∀ t, Measurable (δ t (θ t)))
    {Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ} (hΦ : Measurable Φ) :
    Measurable[ℱ (Fin.last T)] (fun ω ↦ pnlWithCost hr p₀ c δ Φ θ (X ω)) := by
  have hpnl := measurable_pnl_of_adapted ℱ hr p₀ hX hδ hΦ
  have htc := measurable_transactionCost_of_adapted ℱ hr c hX hδ
  let _ : MeasurableSpace Ω := ℱ (Fin.last T)
  simp_rw [pnlWithCost_def]; exact hpnl.sub htc

end MarketMeasurability

/-! ### 2. Nominal Deep-Hedging Problem and General OCE Risk Calculus -/

section OCERiskProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every normalized OCE loss $\ell : \mathbb{R} \to \mathbb{R}$ is continuous on $\mathbb{R}$. -/
theorem IsOCELoss.continuous {ℓ : ℝ → ℝ} (hℓ : IsOCELoss ℓ) : Continuous ℓ :=
  continuousOn_univ.mp (hℓ.convex.continuousOn isOpen_univ)

/-- Every normalized OCE loss $\ell : \mathbb{R} \to \mathbb{R}$ is Borel measurable. -/
theorem IsOCELoss.measurable {ℓ : ℝ → ℝ} (hℓ : IsOCELoss ℓ) : Measurable ℓ :=
  hℓ.continuous.measurable

/-- On any finite measure space, applying a normalized OCE loss $\ell$ to a shifted bounded
measurable payoff $-Z - m$ produces an integrable random variable. -/
theorem IsOCELoss.integrable_of_bdd (μ : Measure Ω) [IsFiniteMeasure μ] {ℓ : ℝ → ℝ}
    (hℓ : IsOCELoss ℓ) {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M)
    (m : ℝ) : Integrable (fun ω ↦ ℓ (-Z ω - m)) μ := by
  rcases hZ_bdd with ⟨M, hM⟩
  refine .of_bound (hℓ.measurable.comp (hZ_meas.neg.sub measurable_const)).aestronglyMeasurable
    (max |ℓ (-M - m)| |ℓ (M - m)|) (ae_of_all _ fun ω ↦ ?_)
  have hle := abs_le.mp (hM ω)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hℓ.monotone (by linarith : -M - m ≤ -Z ω - m),
      neg_abs_le (ℓ (-M - m)), le_max_left |ℓ (-M - m)| |ℓ (M - m)|],
    by linarith [hℓ.monotone (by linarith : -Z ω - m ≤ M - m),
      le_abs_self (ℓ (M - m)), le_max_right |ℓ (-M - m)| |ℓ (M - m)|]⟩

/-- For fixed hedging parameter $\theta$ under a probability measure $\mu$, minimizing expected
`dhLoss` over the offset $m \in \mathbb{R}$ recovers $\rho_\ell(\mathrm{PnL}(\theta, \cdot))$. -/
theorem dhLoss_integral_inf_eq_oceRisk {r d T k : ℕ} (hr : r ≤ d) (p₀ : ℝ)
    (δ : HedgingArchitecture r d T k) (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (ℓ : ℝ → ℝ)
    (θ : Fin T → Fin k → ℝ) (μ : Measure (Fin d → Fin (T + 1) → ℝ)) [IsProbabilityMeasure μ]
    (h_int : ∀ m : ℝ, Integrable (fun x ↦ ℓ (-pnl hr p₀ δ Φ θ x - m)) μ) :
    (⨅ m : ℝ, ∫ x, dhLoss hr p₀ δ Φ ℓ (θ, m) x ∂μ) =
      oceRisk μ ℓ (fun x ↦ pnl hr p₀ δ Φ θ x) := by
  rw [oceRisk_def]; congr 1; ext m; simp_rw [dhLoss_apply]
  rw [integral_add (integrable_const m) (h_int m), integral_const, probReal_univ, one_smul]

private lemma integral_neg_le_oceObj {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℝ → ℝ}
    (hℓ : IsOCELoss ℓ) {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (h_int : ∀ m : ℝ, Integrable (fun ω ↦ ℓ (-Z ω - m)) μ) (m : ℝ) :
    (∫ ω, -Z ω ∂μ) ≤ m + ∫ ω, ℓ (-Z ω - m) ∂μ := by
  have hZn : Integrable (fun ω ↦ -Z ω) μ := hZ.neg
  have hle : ∫ ω, (-Z ω - m) ∂μ ≤ ∫ ω, ℓ (-Z ω - m) ∂μ :=
    integral_mono (hZn.sub (integrable_const m)) (h_int m) fun ω ↦ hℓ.ge_id (-Z ω - m)
  rw [integral_sub hZn (integrable_const m), integral_const, probReal_univ, one_smul] at hle
  linarith

/-- Under a probability measure $\mu$, if $\ell$ is a normalized OCE loss and $Z$ and all shifted
losses $\ell(-Z - m)$ are integrable, then $m \mapsto m + \mathbb{E}[\ell(-Z - m)]$ is bounded
below by $\mathbb{E}[-Z]$. -/
theorem bddBelow_oceObj {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℝ → ℝ} (hℓ : IsOCELoss ℓ)
    {Z : Ω → ℝ} (hZ : Integrable Z μ) (h_int : ∀ m : ℝ, Integrable (fun ω ↦ ℓ (-Z ω - m)) μ) :
    BddBelow (Set.range fun m : ℝ ↦ m + ∫ ω, ℓ (-Z ω - m) ∂μ) :=
  ⟨∫ ω, -Z ω ∂μ, by rintro _ ⟨m, rfl⟩; exact integral_neg_le_oceObj hℓ hZ h_int m⟩

/-- Expectation lower bound $\mathbb{E}[-Z] \le \rho_\ell(Z)$ for every normalized OCE loss. -/
theorem integral_neg_le_oceRisk {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℝ → ℝ}
    (hℓ : IsOCELoss ℓ) {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (h_int : ∀ m : ℝ, Integrable (fun ω ↦ ℓ (-Z ω - m)) μ) :
    (∫ ω, -Z ω ∂μ) ≤ oceRisk μ ℓ Z :=
  oceRisk_def μ ℓ Z ▸ le_ciInf (integral_neg_le_oceObj hℓ hZ h_int)

/-- On any probability space, a normalized OCE risk measure satisfies $\rho_\ell(0) = 0$. -/
theorem oceRisk_zero (μ : Measure Ω) [IsProbabilityMeasure μ] {ℓ : ℝ → ℝ} (hℓ : IsOCELoss ℓ) :
    oceRisk μ ℓ (0 : Ω → ℝ) = 0 := by
  have h_int : ∀ m : ℝ, Integrable (fun ω : Ω ↦ ℓ (-(0 : Ω → ℝ) ω - m)) μ := fun m ↦ by simp
  refine le_antisymm ?_ (by simpa using integral_neg_le_oceRisk hℓ (integrable_zero Ω ℝ μ) h_int)
  rw [oceRisk_def]
  exact (ciInf_le (bddBelow_oceObj hℓ (integrable_zero Ω ℝ μ) h_int) 0).trans
    (by simp [hℓ.map_zero])

/-- Cash-invariance of OCE risk on payoffs: $\rho_\ell(Z + c) = \rho_\ell(Z) - c$. -/
theorem oceRisk_add_const {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℝ → ℝ} (hℓ : IsOCELoss ℓ)
    {Z : Ω → ℝ} (hZ : Integrable Z μ) (h_int : ∀ m : ℝ, Integrable (fun ω ↦ ℓ (-Z ω - m)) μ)
    (c : ℝ) : oceRisk μ ℓ (fun ω ↦ Z ω + c) = oceRisk μ ℓ Z - c := by
  have hZc : Integrable (fun ω ↦ Z ω + c) μ := hZ.add (integrable_const c)
  have h_int_c : ∀ m : ℝ, Integrable (fun ω ↦ ℓ (-(Z ω + c) - m)) μ := fun m ↦ by
    have heq : (fun ω ↦ ℓ (-(Z ω + c) - m)) = fun ω ↦ ℓ (-Z ω - (m + c)) := by
      ext ω; congr 1; ring
    exact heq ▸ h_int (m + c)
  rw [oceRisk_def, oceRisk_def]
  refine le_antisymm (le_sub_iff_add_le.mpr (le_ciInf fun m' ↦ ?_)) (le_ciInf fun m ↦ ?_)
  · have hle := ciInf_le (bddBelow_oceObj hℓ hZc h_int_c) (m' - c)
    have heq : (fun ω ↦ ℓ (-(Z ω + c) - (m' - c))) = fun ω ↦ ℓ (-Z ω - m') := by
      ext ω; congr 1; ring
    rw [heq] at hle; linarith
  · have hle := ciInf_le (bddBelow_oceObj hℓ hZ h_int) (m + c)
    have heq : (fun ω ↦ ℓ (-Z ω - (m + c))) = fun ω ↦ ℓ (-(Z ω + c) - m) := by
      ext ω; congr 1; ring
    rw [heq] at hle; linarith

/-- Almost-everywhere monotonicity of OCE risk in payoffs: if $Z_1 \le Z_2$ $\mu$-a.e., then
$\rho_\ell(Z_2) \le \rho_\ell(Z_1)$. -/
theorem oceRisk_antitone_ae {μ : Measure Ω} [IsProbabilityMeasure μ] {ℓ : ℝ → ℝ}
    (hℓ : IsOCELoss ℓ) {Z₁ Z₂ : Ω → ℝ} (hZ₂ : Integrable Z₂ μ)
    (h_int₁ : ∀ m : ℝ, Integrable (fun ω ↦ ℓ (-Z₁ ω - m)) μ)
    (h_int₂ : ∀ m : ℝ, Integrable (fun ω ↦ ℓ (-Z₂ ω - m)) μ) (hZ : Z₁ ≤ᵐ[μ] Z₂) :
    oceRisk μ ℓ Z₂ ≤ oceRisk μ ℓ Z₁ := by
  rw [oceRisk_def, oceRisk_def]
  refine le_ciInf fun m ↦ (ciInf_le (bddBelow_oceObj hℓ hZ₂ h_int₂) m).trans ?_
  linarith [integral_mono_ae (h_int₂ m) (h_int₁ m) (hZ.mono fun ω hω ↦ hℓ.monotone (by linarith))]

/-- Loss-convention OCE risk functional $X \mapsto \rho_\ell(-X)$ on $C_b(\Omega, \mathbb{R})$. -/
def bcfOCERisk [TopologicalSpace Ω] (μ : Measure Ω) (ℓ : ℝ → ℝ) (X : Ω →ᵇ ℝ) : ℝ :=
  oceRisk μ ℓ (fun ω ↦ -X ω)

theorem bcfOCERisk_def [TopologicalSpace Ω] (μ : Measure Ω) (ℓ : ℝ → ℝ) :
    bcfOCERisk μ ℓ = fun X : Ω →ᵇ ℝ ↦ oceRisk μ ℓ (fun ω ↦ -X ω) := rfl

@[simp, grind =]
theorem bcfOCERisk_apply [TopologicalSpace Ω] (μ : Measure Ω) (ℓ : ℝ → ℝ) (X : Ω →ᵇ ℝ) :
    bcfOCERisk μ ℓ X = oceRisk μ ℓ (fun ω ↦ -X ω) := rfl

/-- On any topological measurable space equipped with a Borel probability measure $\mu$, the
loss-convention OCE risk functional `bcfOCERisk μ ℓ` ($X \mapsto \rho_\ell(-X)$) associated with a
normalized OCE loss $\ell$ is a convex monetary risk measure on $C_b(\Omega, \mathbb{R})$. -/
theorem isConvexRiskMeasure_bcfOCERisk [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ℓ : ℝ → ℝ} (hℓ : IsOCELoss ℓ) :
    ProbabilityTheory.IsConvexRiskMeasure
      (BoundedContinuousFunction.const Ω (1 : ℝ)) (bcfOCERisk μ ℓ) := by
  have hbdd : ∀ f : Ω →ᵇ ℝ, ∃ M, ∀ ω, |-f ω| ≤ M := fun f ↦
    ⟨‖f‖, fun ω ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω⟩
  have hint_Z : ∀ f : Ω →ᵇ ℝ, Integrable (fun ω ↦ -f ω) μ := fun f ↦
    .of_bound f.continuous.neg.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω)
  have hint_ℓ : ∀ (f : Ω →ᵇ ℝ) (m : ℝ), Integrable (fun ω ↦ ℓ (-(-f ω) - m)) μ := fun f m ↦
    hℓ.integrable_of_bdd μ f.continuous.neg.measurable (hbdd f) m
  rw [ProbabilityTheory.isConvexRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  · rw [bcfOCERisk_apply, bcfOCERisk_apply]
    exact oceRisk_antitone_ae hℓ (hint_Z f) (hint_ℓ g) (hint_ℓ f)
      (ae_of_all _ fun ω ↦ neg_le_neg (hfg ω))
  · rw [bcfOCERisk_apply, bcfOCERisk_apply]
    have hcoe : (fun ω ↦ -(f + c • BoundedContinuousFunction.const Ω (1 : ℝ)) ω) =
        fun ω ↦ -f ω + (-c) := by ext ω; simp [neg_add_rev, add_comm]
    rw [hcoe, oceRisk_add_const hℓ (hint_Z f) (hint_ℓ f) (-c), sub_neg_eq_add]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m₁, hm₁⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (oceRisk μ ℓ fun ω ↦ -f ω) (half_pos hε))
    obtain ⟨m₂, hm₂⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (oceRisk μ ℓ fun ω ↦ -g ω) (half_pos hε))
    have hle_inf : oceRisk μ ℓ (fun ω ↦ -(a • f + b • g : Ω →ᵇ ℝ) ω) ≤
        (a * m₁ + b * m₂) + ∫ ω, ℓ (-(-(a • f + b • g : Ω →ᵇ ℝ) ω) - (a * m₁ + b * m₂)) ∂μ :=
      ciInf_le (bddBelow_oceObj hℓ (hint_Z _) (hint_ℓ _)) (a * m₁ + b * m₂)
    have hpt : ∀ ω, ℓ (-(-(a • f + b • g : Ω →ᵇ ℝ) ω) - (a * m₁ + b * m₂)) ≤
        a * ℓ (-(-f ω) - m₁) + b * ℓ (-(-g ω) - m₂) := fun ω ↦ by
      have harg : -(-(a • f + b • g : Ω →ᵇ ℝ) ω) - (a * m₁ + b * m₂) =
          a • (-(-f ω) - m₁) + b • (-(-g ω) - m₂) := by simp [smul_eq_mul]; ring
      rw [harg]; simpa [smul_eq_mul] using hℓ.convex.2 (mem_univ _) (mem_univ _) ha hb hab
    have hint_comb : ∫ ω, ℓ (-(-(a • f + b • g : Ω →ᵇ ℝ) ω) - (a * m₁ + b * m₂)) ∂μ ≤
        a * (∫ ω, ℓ (-(-f ω) - m₁) ∂μ) + b * (∫ ω, ℓ (-(-g ω) - m₂) ∂μ) := by
      calc ∫ ω, ℓ (-(-(a • f + b • g : Ω →ᵇ ℝ) ω) - (a * m₁ + b * m₂)) ∂μ
          ≤ ∫ ω, (a * ℓ (-(-f ω) - m₁) + b * ℓ (-(-g ω) - m₂)) ∂μ :=
            integral_mono (hint_ℓ _ _) (((hint_ℓ f m₁).const_mul a).add
              ((hint_ℓ g m₂).const_mul b)) hpt
        _ = a * (∫ ω, ℓ (-(-f ω) - m₁) ∂μ) + b * (∫ ω, ℓ (-(-g ω) - m₂) ∂μ) := by
            rw [integral_add ((hint_ℓ f m₁).const_mul a) ((hint_ℓ g m₂).const_mul b),
              integral_const_mul, integral_const_mul]
    have hma := mul_le_mul_of_nonneg_left hm₁.le ha
    have hmb := mul_le_mul_of_nonneg_left hm₂.le hb
    have hε_ab : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
    rw [bcfOCERisk_apply, bcfOCERisk_apply, bcfOCERisk_apply, smul_eq_mul, smul_eq_mul]
    linarith

end OCERiskProperties

/-! ### 3. Exact OCE Variational Identities: CVaR, Entropic Risk, and Mean--CVaR -/

section OCESpecializations

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For confidence level $\alpha \in (0, 1)$, the CVaR piece-wise linear loss
$\ell_\alpha(u) = \max(u, 0) / (1 - \alpha)$ is a normalized OCE loss. -/
theorem isOCELoss_cvarOCELoss {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsOCELoss (cvarOCELoss α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine ⟨?_, fun _ _ hu ↦ div_le_div_of_nonneg_right (max_le_max_right 0 hu) h1α.le,
    by simp, fun u ↦ ?_⟩
  · have heq : cvarOCELoss α = (1 - α)⁻¹ • fun u : ℝ ↦ max u 0 := by ext u; simp [div_eq_inv_mul]
    exact heq ▸ ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).smul
      (inv_nonneg.mpr h1α.le)
  · simp only [cvarOCELoss_apply]
    rcases le_total u 0 with hu | hu
    · exact hu.trans (div_nonneg (le_max_right u 0) h1α.le)
    · rw [max_eq_left hu, le_div_iff₀ h1α]; nlinarith [hα.1]

private lemma cvar_oceObj_eq_rockafellarUryasevObj {α : ℝ} {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (m : ℝ) : m + (∫ ω, cvarOCELoss α (-Z ω - m) ∂μ) =
      ProbabilityTheory.rockafellarUryasevObj (μ.map (-Z)) α m := by
  rw [ProbabilityTheory.rockafellarUryasevObj_apply,
    integral_map hZ.neg.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [cvarOCELoss_apply, div_eq_inv_mul, Pi.neg_apply, integral_const_mul]

/-- Attainment of the CVaR OCE variational infimum at $m = \mathrm{VaR}_\alpha(-Z)$ for integrable
payoff $Z$ and confidence level $\alpha \in (0, 1)$. -/
theorem oceObj_cvarOCELoss_rvValueAtRisk [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z μ) :
    ProbabilityTheory.rvValueAtRisk μ α (-Z) +
        (∫ ω, cvarOCELoss α (-Z ω - ProbabilityTheory.rvValueAtRisk μ α (-Z)) ∂μ) =
      ProbabilityTheory.rvExpectedShortfall μ α (-Z) := by
  let _ : IsProbabilityMeasure (μ.map (-Z)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.neg.aemeasurable).mpr ‹_›
  have h_id := (integrable_map_measure aestronglyMeasurable_id hZ.neg.aemeasurable).mpr hZ.neg
  rw [cvar_oceObj_eq_rockafellarUryasevObj hZ, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.rockafellarUryasevObj_valueAtRisk h_id hα

/-- Rockafellar--Uryasev OCE representation of Conditional Value-at-Risk: for $\alpha \in (0, 1)$
and any integrable payoff $Z$, $\rho_{\ell_\alpha}(Z) = \mathrm{CVaR}_\alpha(-Z)$. -/
theorem oceRisk_cvarOCELoss_eq_expectedShortfall [IsProbabilityMeasure μ] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z μ) :
    oceRisk μ (cvarOCELoss α) Z = ProbabilityTheory.rvExpectedShortfall μ α (-Z) := by
  let _ : IsProbabilityMeasure (μ.map (-Z)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.neg.aemeasurable).mpr ‹_›
  have h_id := (integrable_map_measure aestronglyMeasurable_id hZ.neg.aemeasurable).mpr hZ.neg
  have hleast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj (μ := μ.map (-Z)) h_id hα
  rw [oceRisk_def, ProbabilityTheory.rvExpectedShortfall_apply]
  simp_rw [cvar_oceObj_eq_rockafellarUryasevObj hZ]; rcases hleast.1 with ⟨m₀, hm₀⟩
  exact le_antisymm ((ciInf_le ⟨_, hleast.2⟩ m₀).trans_eq hm₀) (le_ciInf fun m ↦ hleast.2 ⟨m, rfl⟩)

/-- For risk-aversion parameter $\lambda > 0$, $\ell_\lambda(u) = (\exp(\lambda u) - 1) / \lambda$
is a normalized OCE loss. -/
theorem isOCELoss_entropicOCELoss {lam : ℝ} (hlam : 0 < lam) :
    IsOCELoss (entropicOCELoss lam) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_, by simp, fun u ↦ ?_⟩
  · simp only [entropicOCELoss_apply, smul_eq_mul]
    have harg : lam * (a * x + b * y) = a • (lam * x) + b • (lam * y) := by
      simp [smul_eq_mul]; ring
    have hexp : Real.exp (lam * (a * x + b * y)) ≤
        a * Real.exp (lam * x) + b * Real.exp (lam * y) := by
      rw [harg]; simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
    rw [div_le_iff₀ hlam]
    have hcalc : (a * ((Real.exp (lam * x) - 1) / lam) +
        b * ((Real.exp (lam * y) - 1) / lam)) * lam =
        a * Real.exp (lam * x) + b * Real.exp (lam * y) - (a + b) := by field_simp [hlam.ne']; ring
    linarith
  · exact fun _ _ hu ↦ div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hlam.le)) 1) hlam.le
  · simp only [entropicOCELoss_apply, le_div_iff₀ hlam]; linarith [Real.add_one_le_exp (lam * u)]

private lemma entropic_oceObj_eq [IsProbabilityMeasure μ] {lam : ℝ} {Z : Ω → ℝ}
    (hexp : Integrable (fun ω ↦ Real.exp (-lam * Z ω)) μ) (m : ℝ) :
    m + (∫ ω, entropicOCELoss lam (-Z ω - m) ∂μ) =
      m + (Real.exp (-lam * m) * (∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1) / lam := by
  have hrewrite : (fun ω ↦ entropicOCELoss lam (-Z ω - m)) =
      fun ω ↦ lam⁻¹ * (Real.exp (-lam * m) * Real.exp (-lam * Z ω) - 1) := by
    ext ω; simp only [entropicOCELoss_apply, div_eq_inv_mul]; congr 2
    rw [← Real.exp_add]; congr 1; ring
  rw [hrewrite, integral_const_mul,
    integral_sub (hexp.const_mul (Real.exp (-lam * m))) (integrable_const 1),
    integral_const_mul, integral_const, probReal_univ, one_smul, div_eq_inv_mul]

/-- Attainment of the entropic OCE variational infimum at
$m^\ast = \frac{1}{\lambda} \log \mathbb{E}[\exp(-\lambda Z)]$ whenever
$\mathbb{E}[\exp(-\lambda Z)] < \infty$. -/
theorem oceObj_entropicOCELoss_minimizer [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam)
    {Z : Ω → ℝ} (hexp : Integrable (fun ω ↦ Real.exp (-lam * Z ω)) μ) :
    let mStar := (1 / lam) * Real.log (∫ ω, Real.exp (-lam * Z ω) ∂μ)
    mStar + (∫ ω, entropicOCELoss lam (-Z ω - mStar) ∂μ) = mStar := by
  intro mStar
  have hE : 0 < ∫ ω, Real.exp (-lam * Z ω) ∂μ := integral_exp_pos hexp
  have hm : -lam * mStar = -Real.log (∫ ω, Real.exp (-lam * Z ω) ∂μ) := by
    dsimp [mStar]; field_simp [hlam.ne']
  rw [entropic_oceObj_eq hexp mStar, hm, Real.exp_neg, Real.exp_log hE, inv_mul_cancel₀ hE.ne',
    sub_self, zero_div, add_zero]

/-- Exponential OCE representation of entropic risk in log-moment-generating form: for
$\lambda > 0$ and $\mathbb{E}[\exp(-\lambda Z)] < \infty$,
$\rho_{\ell_\lambda}(Z) = \frac{1}{\lambda} \log \mathbb{E}[\exp(-\lambda Z)]$. -/
theorem oceRisk_entropicOCELoss_eq_log_exp [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam)
    {Z : Ω → ℝ} (hexp : Integrable (fun ω ↦ Real.exp (-lam * Z ω)) μ) :
    oceRisk μ (entropicOCELoss lam) Z = (1 / lam) * Real.log (∫ ω, Real.exp (-lam * Z ω) ∂μ) := by
  set E := ∫ ω, Real.exp (-lam * Z ω) ∂μ
  set mStar := (1 / lam) * Real.log E
  have hE : 0 < E := integral_exp_pos hexp
  have hlb : ∀ m : ℝ, mStar ≤ m + (∫ ω, entropicOCELoss lam (-Z ω - m) ∂μ) := fun m ↦ by
    rw [entropic_oceObj_eq hexp m]
    have hineq := Real.add_one_le_exp (-lam * m + Real.log E)
    rw [Real.exp_add, Real.exp_log hE] at hineq
    have hdiv : (-lam * m + Real.log E) / lam ≤ (Real.exp (-lam * m) * E - 1) / lam :=
      (div_le_div_iff_of_pos_right hlam).mpr (by linarith)
    have hsplit : (-lam * m + Real.log E) / lam = mStar - m := by
      dsimp [mStar]; field_simp [hlam.ne']; ring
    linarith
  rw [oceRisk_def]
  exact le_antisymm ((ciInf_le ⟨mStar, by rintro _ ⟨m, rfl⟩; exact hlb m⟩ mStar).trans_eq
    (oceObj_entropicOCELoss_minimizer hlam hexp)) (le_ciInf hlb)

/-- Bridge identifying the exponential OCE risk $\rho_{\ell_\lambda}(Z)$ with
`ProbabilityTheory.entropicRisk μ lam (-Z)`. -/
theorem oceRisk_entropicOCELoss_eq_entropicRisk [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam)
    {Z : Ω → ℝ} (hexp : Integrable (fun ω ↦ Real.exp (-lam * Z ω)) μ) :
    oceRisk μ (entropicOCELoss lam) Z = ProbabilityTheory.entropicRisk μ lam (-Z) := by
  have heq : (fun ω ↦ Real.exp (lam * (-Z) ω)) = fun ω ↦ Real.exp (-lam * Z ω) := by
    ext ω; simp [mul_neg]
  rw [oceRisk_entropicOCELoss_eq_log_exp hlam hexp, ProbabilityTheory.entropicRisk_apply, one_div,
    heq]

/-- Convex combinations $\ell_\omega(u) = (1 - \omega) u + \omega \ell(u)$ of the identity with a
normalized OCE loss $\ell$ remain normalized OCE losses for every $\omega \in [0, 1]$. -/
theorem isOCELoss_mixedOCELoss {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) {ℓ : ℝ → ℝ}
    (hℓ : IsOCELoss ℓ) : IsOCELoss (mixedOCELoss ω ℓ) := by
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  refine ⟨?_, fun _ _ hu ↦ add_le_add (mul_le_mul_of_nonneg_left hu h1ω)
    (mul_le_mul_of_nonneg_left (hℓ.monotone hu) hω.1), by simp [hℓ.map_zero], fun u ↦ ?_⟩
  · have heq : mixedOCELoss ω ℓ = (1 - ω) • id + ω • ℓ := by ext u; simp [smul_eq_mul]
    exact heq ▸ ((convexOn_id convex_univ).smul h1ω).add (hℓ.convex.smul hω.1)
  · simp only [mixedOCELoss_apply]; linarith [mul_le_mul_of_nonneg_left (hℓ.ge_id u) hω.1]

/-- For $\omega \in [0, 1]$, a normalized OCE loss $\ell$, and integrable $Z$ with integrable
shifted losses $\ell(-Z - m)$, the mixed OCE risk decomposes into
$(1 - \omega) \mathbb{E}[-Z] + \omega \rho_\ell(Z)$. -/
theorem oceRisk_mixedOCELoss_eq [IsProbabilityMeasure μ] {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    {ℓ : ℝ → ℝ} (hℓ : IsOCELoss ℓ) {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (h_int : ∀ m : ℝ, Integrable (fun x ↦ ℓ (-Z x - m)) μ) :
    oceRisk μ (mixedOCELoss ω ℓ) Z = (1 - ω) * (∫ x, -Z x ∂μ) + ω * oceRisk μ ℓ Z := by
  have hZn : Integrable (fun x ↦ -Z x) μ := hZ.neg
  have hobj : ∀ m : ℝ, m + (∫ x, mixedOCELoss ω ℓ (-Z x - m) ∂μ) =
      (1 - ω) * (∫ x, -Z x ∂μ) + ω * (m + ∫ x, ℓ (-Z x - m) ∂μ) := fun m ↦ by
    simp_rw [mixedOCELoss_apply]
    have h1 : Integrable (fun x ↦ (1 - ω) * (-Z x - m)) μ :=
      (hZn.sub (integrable_const m)).const_mul (1 - ω)
    have h2 : Integrable (fun x ↦ ω * ℓ (-Z x - m)) μ := (h_int m).const_mul ω
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_sub hZn (integrable_const m), integral_const, probReal_univ, one_smul]; ring
  rw [oceRisk_def, oceRisk_def]; simp_rw [hobj]
  rcases hω.1.eq_or_lt with rfl | hω_pos
  · simp
  · let c := (1 - ω) * ∫ x, -Z x ∂μ
    let g := fun m : ℝ ↦ m + ∫ x, ℓ (-Z x - m) ∂μ
    obtain ⟨B, hB⟩ := bddBelow_oceObj hℓ hZ h_int
    have hbdd_g : BddBelow (Set.range g) := ⟨B, hB⟩
    have hbdd_cg : BddBelow (Set.range fun m : ℝ ↦ c + ω * g m) := ⟨c + ω * B, by
      rintro _ ⟨m, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hB ⟨m, rfl⟩) hω_pos.le]⟩
    change (⨅ m : ℝ, (c + ω * g m)) = c + ω * (⨅ m : ℝ, g m)
    refine le_antisymm ?_ (le_ciInf fun m ↦ by
      linarith [mul_le_mul_of_nonneg_left (ciInf_le hbdd_g m) hω_pos.le])
    have hdiv : ((⨅ m : ℝ, (c + ω * g m)) - c) / ω ≤ ⨅ m : ℝ, g m :=
      le_ciInf fun m ↦ (div_le_iff₀ hω_pos).mpr (by linarith [ciInf_le hbdd_cg m])
    linarith [(div_le_iff₀ hω_pos).mp hdiv]

/-- Mean--CVaR OCE identity: for $\omega \in [0, 1]$, $\alpha \in (0, 1)$, and integrable payoff
$Z$, $\rho_{\omega,\alpha}(Z) = (1 - \omega) \mathbb{E}[-Z] + \omega\,\mathrm{CVaR}_\alpha(-Z)$. -/
theorem oceRisk_meanCVaR_eq [IsProbabilityMeasure μ] {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z μ) :
    oceRisk μ (mixedOCELoss ω (cvarOCELoss α)) Z =
      (1 - ω) * (∫ x, -Z x ∂μ) + ω * ProbabilityTheory.rvExpectedShortfall μ α (-Z) := by
  have hZn : Integrable (fun x ↦ -Z x) μ := hZ.neg
  have h_int : ∀ m : ℝ, Integrable (fun x ↦ cvarOCELoss α (-Z x - m)) μ := fun m ↦ by
    simp_rw [cvarOCELoss_apply]
    exact ((hZn.sub (integrable_const m)).sup (integrable_zero Ω ℝ μ)).div_const (1 - α)
  rw [oceRisk_mixedOCELoss_eq hω (isOCELoss_cvarOCELoss hα) hZ h_int,
    oceRisk_cvarOCELoss_eq_expectedShortfall hα hZ]

end OCESpecializations

/-! ### 4. Contingent Claims and Smooth Softplus CVaR Approximation -/

section ClaimsAndSmoothCVaR

variable {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

/-- Coordinatewise Lipschitz bound on `WeightedTrajectory κ lam p`: for $p \ge 1$ and
$\kappa_t, \lambda_i > 0$, $|X_t^i - Y_t^i| \le (\lambda_i \kappa_t)^{-1} \mathrm{dist}(X, Y)$. -/
theorem abs_toRaw_sub_le_dist (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (X Y : WeightedTrajectory κ lam p) (i : Fin d) (t : Fin (T + 1)) :
    |X.toRaw i t - Y.toRaw i t| ≤ (lam i * κ t)⁻¹ * dist X Y := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let Δ := X.toRaw - Y.toRaw
  have hsup : κ t * |Δ i t| ≤ compSupNorm κ (Δ i) := by
    rw [compSupNorm_def]; exact Finset.le_sup' (fun s ↦ κ s * |Δ i s|) (Finset.mem_univ t)
  have hterm_nonneg : ∀ j : Fin d, 0 ≤ (lam j * compSupNorm κ (Δ j)) ^ p := fun j ↦ by
    refine Real.rpow_nonneg (mul_nonneg (hlam j).le ?_) p; rw [compSupNorm_def]
    exact (mul_nonneg (hκ t).le (abs_nonneg _)).trans
      (Finset.le_sup' (fun s ↦ κ s * |Δ j s|) (Finset.mem_univ t))
  have hrpow := Real.rpow_le_rpow (hterm_nonneg i)
    (Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i))
    (one_div_nonneg.mpr hp_pos.le)
  have hbase_nonneg : 0 ≤ lam i * compSupNorm κ (Δ i) :=
    mul_nonneg (hlam i).le ((mul_nonneg (hκ t).le (abs_nonneg _)).trans hsup)
  rw [← Real.rpow_mul hbase_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
  have hdist : lam i * (κ t * |Δ i t|) ≤ dist X Y := by
    rw [dist_eq_pathDist hp hκ hlam, pathDist_def, pathNorm_def]
    exact (mul_le_mul_of_nonneg_left hsup (hlam i).le).trans hrpow
  exact (le_inv_mul_iff₀ (mul_pos (hlam i) (hκ t))).mpr (by simpa [Δ, mul_assoc] using hdist)

private lemma continuous_toRaw_weighted :
    Continuous (WeightedTrajectory.toRaw : WeightedTrajectory κ lam p → Fin d → Fin (T + 1) → ℝ) :=
  (toRawLinearEquiv (κ := κ) (lam := lam) (p := p)).toLinearMap.continuous_of_finiteDimensional

/-- Global Lipschitz continuity of `europeanCallPayoff` on `WeightedTrajectory κ lam p` with
constant $(\lambda_i \kappa_T)^{-1}$ when $p \ge 1$ and $\kappa_t, \lambda_i > 0$. -/
theorem lipschitzWith_europeanCallPayoff (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (assetIdx : Fin d) (K : ℝ) :
    LipschitzWith ⟨(lam assetIdx * κ (Fin.last T))⁻¹,
        inv_nonneg.mpr (mul_pos (hlam assetIdx) (hκ (Fin.last T))).le⟩
      (fun X : WeightedTrajectory κ lam p ↦ europeanCallPayoff assetIdx K X.toRaw) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  simp only [Real.dist_eq, europeanCallPayoff_apply]
  have hmax : |max (X.toRaw assetIdx (Fin.last T) - K) 0 -
      max (Y.toRaw assetIdx (Fin.last T) - K) 0| ≤
      |X.toRaw assetIdx (Fin.last T) - Y.toRaw assetIdx (Fin.last T)| := by
    simpa using abs_max_sub_max_le_max
      (X.toRaw assetIdx (Fin.last T) - K) 0 (Y.toRaw assetIdx (Fin.last T) - K) 0
  exact hmax.trans (abs_toRaw_sub_le_dist hp hκ hlam X Y assetIdx (Fin.last T))

/-- Borel measurability of `europeanCallPayoff` on raw trajectories $\mathbb{R}^{d(T+1)}$. -/
theorem measurable_europeanCallPayoff (assetIdx : Fin d) (K : ℝ) :
    Measurable (europeanCallPayoff assetIdx K : (Fin d → Fin (T + 1) → ℝ) → ℝ) :=
  (by simp_rw [europeanCallPayoff_apply]; fun_prop :
    Continuous fun X : Fin d → Fin (T + 1) → ℝ ↦ europeanCallPayoff assetIdx K X).measurable

/-- Borel measurability of `europeanCallPayoff` on `WeightedTrajectory κ lam p`. -/
theorem measurable_europeanCallPayoff_weighted (assetIdx : Fin d) (K : ℝ) :
    Measurable (fun X : WeightedTrajectory κ lam p ↦ europeanCallPayoff assetIdx K X.toRaw) :=
  (measurable_europeanCallPayoff assetIdx K).comp continuous_toRaw_weighted.measurable

/-- Global Lipschitz continuity of `asianCallPayoff` on `WeightedTrajectory κ lam p` with constant
$\frac{1}{T+1} \sum_{t=0}^T (\lambda_i \kappa_t)^{-1}$ when $p \ge 1$ and
$\kappa_t, \lambda_i > 0$. -/
theorem lipschitzWith_asianCallPayoff (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (assetIdx : Fin d) (K : ℝ) :
    LipschitzWith ⟨((T : ℝ) + 1)⁻¹ * ∑ t : Fin (T + 1), (lam assetIdx * κ t)⁻¹,
        mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
          inv_nonneg.mpr (mul_pos (hlam assetIdx) (hκ t)).le)⟩
      (fun X : WeightedTrajectory κ lam p ↦ asianCallPayoff assetIdx K X.toRaw) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  simp only [Real.dist_eq, asianCallPayoff_apply]
  have hT : 0 ≤ ((T : ℝ) + 1)⁻¹ := by positivity
  calc |max (((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), X.toRaw assetIdx t) - K) 0 -
          max (((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), Y.toRaw assetIdx t) - K) 0|
      ≤ |(((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), X.toRaw assetIdx t) - K) -
          (((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), Y.toRaw assetIdx t) - K)| := by
          simpa using abs_max_sub_max_le_max
            (((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), X.toRaw assetIdx t) - K) 0
            (((T : ℝ) + 1)⁻¹ * (∑ t : Fin (T + 1), Y.toRaw assetIdx t) - K) 0
    _ = ((T : ℝ) + 1)⁻¹ * |∑ t : Fin (T + 1), (X.toRaw assetIdx t - Y.toRaw assetIdx t)| := by
          rw [sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_nonneg hT]
    _ ≤ ((T : ℝ) + 1)⁻¹ * ∑ t : Fin (T + 1), (lam assetIdx * κ t)⁻¹ * dist X Y :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun t _ ↦ abs_toRaw_sub_le_dist hp hκ hlam X Y assetIdx t)) hT
    _ = (((T : ℝ) + 1)⁻¹ * ∑ t : Fin (T + 1), (lam assetIdx * κ t)⁻¹) * dist X Y := by
          rw [← Finset.sum_mul, mul_assoc]

/-- Borel measurability of `asianCallPayoff` on raw trajectories $\mathbb{R}^{d(T+1)}$. -/
theorem measurable_asianCallPayoff (assetIdx : Fin d) (K : ℝ) :
    Measurable (asianCallPayoff assetIdx K : (Fin d → Fin (T + 1) → ℝ) → ℝ) :=
  (by simp_rw [asianCallPayoff_apply]; fun_prop :
    Continuous fun X : Fin d → Fin (T + 1) → ℝ ↦ asianCallPayoff assetIdx K X).measurable

/-- Borel measurability of `asianCallPayoff` on `WeightedTrajectory κ lam p`. -/
theorem measurable_asianCallPayoff_weighted (assetIdx : Fin d) (K : ℝ) :
    Measurable (fun X : WeightedTrajectory κ lam p ↦ asianCallPayoff assetIdx K X.toRaw) :=
  (measurable_asianCallPayoff assetIdx K).comp continuous_toRaw_weighted.measurable

/-- Smooth normalized softplus CVaR OCE loss
$\ell_{\alpha,\beta}(u) = \frac{\log(\alpha + (1 - \alpha) \exp(\beta u))}{(1 - \alpha) \beta}$. -/
def smoothCVaROCELoss (α β u : ℝ) : ℝ := Real.log (α + (1 - α) * Real.exp (β * u)) / ((1 - α) * β)

@[simp, grind =]
theorem smoothCVaROCELoss_apply (α β u : ℝ) :
    smoothCVaROCELoss α β u = Real.log (α + (1 - α) * Real.exp (β * u)) / ((1 - α) * β) := rfl

private lemma smoothCVaR_arg_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (β u : ℝ) :
    0 < α + (1 - α) * Real.exp (β * u) :=
  add_pos hα.1 (mul_pos (sub_pos.mpr hα.2) (Real.exp_pos _))

/-- For every $\alpha \in (0, 1)$, $\beta \in \mathbb{R}$, and smoothness order $n$ (including
$C^\infty$ at $n = \top$), `smoothCVaROCELoss α β` is $C^n$ on $\mathbb{R}$. -/
theorem contDiff_smoothCVaROCELoss {n : WithTop ℕ∞} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (β : ℝ) : ContDiff ℝ n (smoothCVaROCELoss α β) := by
  have hinner : ContDiff ℝ n (fun u : ℝ ↦ α + (1 - α) * Real.exp (β * u)) :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  exact (hinner.log fun u ↦ (smoothCVaR_arg_pos hα β u).ne').div_const ((1 - α) * β)

private lemma hasDerivAt_smoothCVaROCELoss {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    HasDerivAt (smoothCVaROCELoss α β) ((α * Real.exp (-β * u) + (1 - α))⁻¹) u := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmul : HasDerivAt (fun x : ℝ ↦ β * x) β u := by simpa using (hasDerivAt_id u).const_mul β
  have hd : HasDerivAt (fun x : ℝ ↦ α + (1 - α) * Real.exp (β * x))
      ((1 - α) * (Real.exp (β * u) * β)) u := by
    simpa using ((hmul.exp).const_mul (1 - α)).const_add α
  have hlog : HasDerivAt (smoothCVaROCELoss α β)
      (((1 - α) * (Real.exp (β * u) * β) / (α + (1 - α) * Real.exp (β * u))) /
        ((1 - α) * β)) u := (hd.log (smoothCVaR_arg_pos hα β u).ne').div_const ((1 - α) * β)
  have hden2 : 0 < α * Real.exp (-β * u) + (1 - α) := add_pos (mul_pos hα.1 (Real.exp_pos _)) h1α
  have hrew : α + (1 - α) * Real.exp (β * u) =
      Real.exp (β * u) * (α * Real.exp (-β * u) + (1 - α)) := by
    rw [mul_add, ← mul_left_comm α, ← Real.exp_add, show β * u + -β * u = 0 by ring,
      Real.exp_zero, mul_one, mul_comm (Real.exp (β * u))]
  have heq : (((1 - α) * (Real.exp (β * u) * β) / (α + (1 - α) * Real.exp (β * u))) /
      ((1 - α) * β)) = (α * Real.exp (-β * u) + (1 - α))⁻¹ := by
    rw [hrew]; field_simp [h1α.ne', hβ.ne', (Real.exp_pos (β * u)).ne', hden2.ne']
  exact heq ▸ hlog

/-- For $\alpha \in (0, 1)$ and $\beta > 0$, `smoothCVaROCELoss α β` is a strictly convex
normalized OCE loss (`IsOCELoss`). -/
theorem isOCELoss_smoothCVaROCELoss {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β) :
    IsOCELoss (smoothCVaROCELoss α β) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hdenom : 0 < (1 - α) * β := mul_pos h1α hβ
  refine ⟨?_, fun u₁ u₂ hu ↦ ?_, by simp, fun u ↦ ?_⟩
  · have hstrict : StrictMono (deriv (smoothCVaROCELoss α β)) := fun u₁ u₂ hu ↦ by
      rw [(hasDerivAt_smoothCVaROCELoss hα hβ u₁).deriv,
        (hasDerivAt_smoothCVaROCELoss hα hβ u₂).deriv]
      have hexp : Real.exp (-β * u₂) < Real.exp (-β * u₁) := Real.exp_lt_exp.mpr (by nlinarith)
      have hdlt : α * Real.exp (-β * u₂) + (1 - α) < α * Real.exp (-β * u₁) + (1 - α) := by
        linarith [mul_lt_mul_of_pos_left hexp hα.1]
      exact inv_strictAnti₀ (add_pos (mul_pos hα.1 (Real.exp_pos _)) h1α) hdlt
    exact (hstrict.strictConvexOn_univ_of_deriv
      (contDiff_smoothCVaROCELoss (n := 0) hα β).continuous).convexOn
  · have hmono : α + (1 - α) * Real.exp (β * u₁) ≤ α + (1 - α) * Real.exp (β * u₂) := by
      linarith [mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hβ.le)) h1α.le]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (smoothCVaR_arg_pos hα β u₁) hmono) hdenom.le
  · simp only [smoothCVaROCELoss_apply, le_div_iff₀ hdenom]
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) (show Real.exp (β * u) ∈ Ioi 0 from Real.exp_pos _)
      hα.1.le h1α.le (by ring)
    simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, zero_add, Real.log_exp] at hconc
    linarith

/-- Uniform two-sided approximation bounds between `smoothCVaROCELoss α β` and `cvarOCELoss α` for
all $u \in \mathbb{R}$, $\alpha \in (0, 1)$, and $\beta > 0$. -/
theorem smoothCVaROCELoss_bounds {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : 0 < β)
    (u : ℝ) :
    cvarOCELoss α u + Real.log (min α (1 - α)) / ((1 - α) * β) ≤ smoothCVaROCELoss α β u ∧
      smoothCVaROCELoss α β u ≤ cvarOCELoss α u := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hdenom : 0 < (1 - α) * β := mul_pos h1α hβ
  have hmin_pos : 0 < min α (1 - α) := lt_min hα.1 h1α
  simp only [smoothCVaROCELoss_apply, cvarOCELoss_apply]
  constructor
  · rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu, zero_div, zero_add]
      exact div_le_div_of_nonneg_right (Real.log_le_log hmin_pos ((min_le_left α (1 - α)).trans
        (le_add_of_nonneg_right (mul_nonneg h1α.le (Real.exp_pos _).le)))) hdenom.le
    · rw [max_eq_left hu, show u / (1 - α) + Real.log (min α (1 - α)) / ((1 - α) * β) =
        (Real.log (min α (1 - α)) + β * u) / ((1 - α) * β) by field_simp [h1α.ne', hβ.ne']; ring]
      have harg : min α (1 - α) * Real.exp (β * u) ≤ α + (1 - α) * Real.exp (β * u) :=
        (mul_le_mul_of_nonneg_right (min_le_right α (1 - α)) (Real.exp_pos _).le).trans
          (le_add_of_nonneg_left hα.1.le)
      have hlog := Real.log_le_log (mul_pos hmin_pos (Real.exp_pos _)) harg
      rw [Real.log_mul hmin_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      exact div_le_div_of_nonneg_right hlog hdenom.le
  · rw [show max u 0 / (1 - α) = (β * max u 0) / ((1 - α) * β) by field_simp [h1α.ne', hβ.ne']]
    have h1 : 1 ≤ Real.exp (β * max u 0) := Real.one_le_exp (mul_nonneg hβ.le (le_max_right u 0))
    have h2 : Real.exp (β * u) ≤ Real.exp (β * max u 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left u 0) hβ.le)
    have hlog := Real.log_le_log (smoothCVaR_arg_pos hα β u)
      (by nlinarith [hα.1] : α + (1 - α) * Real.exp (β * u) ≤ Real.exp (β * max u 0))
    rw [Real.log_exp] at hlog; exact div_le_div_of_nonneg_right hlog hdenom.le

/-- As inverse temperature $\beta \to \infty$, `smoothCVaROCELoss α β u` converges pointwise to
`cvarOCELoss α u` for every $\alpha \in (0, 1)$ and $u \in \mathbb{R}$. -/
theorem tendsto_smoothCVaROCELoss_atTop {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    Tendsto (fun β : ℝ ↦ smoothCVaROCELoss α β u) atTop (𝓝 (cvarOCELoss α u)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hshift : Tendsto (fun β : ℝ ↦ cvarOCELoss α u +
      Real.log (min α (1 - α)) / ((1 - α) * β)) atTop (𝓝 (cvarOCELoss α u)) := by
    simpa [add_zero] using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := Real.log (min α (1 - α)))).div_atTop
        (Tendsto.const_mul_atTop h1α tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hshift tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (smoothCVaROCELoss_bounds hα hβ u).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (smoothCVaROCELoss_bounds hα hβ u).2

end ClaimsAndSmoothCVaR

end Papers.arxiv_2610_07162
