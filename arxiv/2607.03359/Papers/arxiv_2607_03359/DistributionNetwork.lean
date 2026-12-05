module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Ali Nikseresht,
   Jehum Cho, Yashar Ghiassi-Farrokhfal, "Dynamic Congestion Pricing in Distribution Networks
   via a Convex-Analytic Bilevel Reformulation", arXiv:2607.03359,
   https://arxiv.org/abs/2607.03359v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03359.HubOperationalModel

import Mathlib.Analysis.Convex.Basic

/-!
# Dynamic Congestion Pricing, Application SCA, and Multi-Hub Feeder Witness

Formalization of Sections IV.B--D (`subsec:energy_hub_model`, `subsec:price_design`,
`subsec:benchmark_protocol`, `fig:section_iv_compact_system`) of Baghbadorani, Nikseresht, Cho,
and Ghiassi-Farrokhfal (`arXiv:2607.03359v1`), *"Dynamic Congestion Pricing in Distribution
Networks via a Convex-Analytic Bilevel Reformulation"*, together with a concrete radial-feeder
non-vacuity witness:

1. **Effective tariffs, selection matrices, and affine price map** (`eq:effective_prices`,
   `eq:lambda_i_energy`): `effectiveBuyPrice`, `effectiveSellPrice`, `importSelectMatrix`,
   `exportSelectMatrix`, `lambdaEnergyVec`, `lambdaEnergyAffineMap`, exact billing pairing
   `inner_lambdaEnergyAffineMap_eq_billing`, symmetric net-withdrawal pricing
   ($\chi^{\rm sell} = 1$) vs. import-only surcharge pricing ($\chi^{\rm sell} = 0$), and the
   common broadcast embedding `broadcastPrice`.
2. **Leader objective, price regularization, and Standing Assumptions verification**
   (`eq:application_F`--`eq:application_sca`): `avgHubPrice`, `priceRegularization`,
   `leaderAppObj`, convexity of the leader objective and application SCA subproblem, and
   `distributionNetwork_satisfies_standingAssumptions`.
3. **Flexibility response metrics and centralized lower bound** (`eq:flex_metrics`, `L1605`):
   `flexShiftMetric`, `batteryThroughputMetric`, `flexShiftMetric_le_deviation_epigraph`, and
   `centralized_lower_bound_le_bilevel`.
4. **Concrete multi-hub multi-period radial-feeder QP witness**: an explicit
   3-bus, 2-line, 2-hub, 2-period feeder with PTDF matrix computed via
   `ElectricalNetwork.slackReducedPTDF`, positive-definite follower Hessians $Q_i = I$, full
   9-component operational polyhedra, nontrivial unpriced congestion ($C^{\mathrm{line}} = 3 > 0$),
   and a broadcast congestion adder eliminating all line congestion ($C^{\mathrm{line}} = 0$) with
   certified zero Fenchel--Young residuals.

## Main declarations

- `Papers.arxiv_2607_03359.effectiveBuyPrice`, `Papers.arxiv_2607_03359.effectiveSellPrice`,
  `Papers.arxiv_2607_03359.lambdaEnergyAffineMap`,
  `Papers.arxiv_2607_03359.inner_lambdaEnergyAffineMap_eq_billing`,
  `Papers.arxiv_2607_03359.symmetric_net_withdrawal_pricing`,
  `Papers.arxiv_2607_03359.import_only_surcharge_pricing`,
  `Papers.arxiv_2607_03359.broadcastPrice`.
- `Papers.arxiv_2607_03359.priceRegularization`, `Papers.arxiv_2607_03359.leaderAppObj`,
  `Papers.arxiv_2607_03359.convexOn_leaderAppObj`,
  `Papers.arxiv_2607_03359.inGamma0_applicationSCA`,
  `Papers.arxiv_2607_03359.convexOn_applicationSCA`,
  `Papers.arxiv_2607_03359.distributionNetwork_satisfies_standingAssumptions`.
- `Papers.arxiv_2607_03359.flexShiftMetric`,
  `Papers.arxiv_2607_03359.batteryThroughputMetric`,
  `Papers.arxiv_2607_03359.centralized_lower_bound_le_bilevel`.
- `Papers.arxiv_2607_03359.exists_radial_feeder_congestion_pricing_witness`.

## Source correspondence

Compiled source `arXiv_v1.tex` (`arXiv:2607.03359v1`):

- `subsec:energy_hub_model` & `subsec:price_design` (`eq:effective_prices`--`eq:flex_metrics`):
  `effectiveBuyPrice`, `effectiveSellPrice`, `lambdaEnergyAffineMap`, `priceRegularization`,
  `leaderAppObj`, `inGamma0_applicationSCA`, `convexOn_applicationSCA`, `flexShiftMetric`,
  `batteryThroughputMetric`.
- `subsec:benchmark_protocol` (`L1605`): `centralized_lower_bound_le_bilevel`,
  `exists_radial_feeder_congestion_pricing_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03359

open Matrix Set
open VariationalAnalysis (InGamma0 fenchelYoungGap)
open scoped BigOperators ComplexOrder InnerProductSpace

/-! ### 1. Effective Prices, Selection Matrices, and Affine Price Entry
(`eq:effective_prices`, `eq:lambda_i_energy`) -/

section EffectivePricesAndMaps

/-- Effective energy import tariff $\pi^{\mathrm{buy}}_{it} = \lambda^{\mathrm{buy}}_t +
\tau_i^{\mathrm{base}} + \delta_{it}$ (`eq:effective_prices`). -/
def effectiveBuyPrice {Time : Type*} (lamBuy : Time → ℝ) (tauBase : ℝ) (δ_i : Time → ℝ)
    (t : Time) : ℝ :=
  lamBuy t + tauBase + δ_i t

/-- Effective energy export credit $\pi^{\mathrm{sell}}_{it} = \lambda^{\mathrm{sell}}_t +
\chi^{\mathrm{sell}} \delta_{it}$ (`eq:effective_prices`). -/
def effectiveSellPrice {Time : Type*} (lamSell : Time → ℝ) (chiSell : ℝ) (δ_i : Time → ℝ)
    (t : Time) : ℝ :=
  lamSell t + chiSell * δ_i t

/-- Selection matrix $M_i^{\mathrm{in}} \in \mathbb{R}^{\mathcal{T} \times (\mathcal{T} \times 9)}$
extracting grid imports $m_{it}^{\mathrm{in}}$ from $x_i$ (`eq:lambda_i_energy`). -/
def importSelectMatrix (Time : Type*) [DecidableEq Time] : Matrix Time (Time × HubVarKind) ℝ :=
  Matrix.of fun t (s, k) ↦ if s = t ∧ k = .mIn then 1 else 0

/-- Selection matrix $M_i^{\mathrm{out}} \in \mathbb{R}^{\mathcal{T} \times (\mathcal{T} \times
9)}$ extracting grid exports $m_{it}^{\mathrm{out}}$ from $x_i$ (`eq:lambda_i_energy`). -/
def exportSelectMatrix (Time : Type*) [DecidableEq Time] : Matrix Time (Time × HubVarKind) ℝ :=
  Matrix.of fun t (s, k) ↦ if s = t ∧ k = .mOut then 1 else 0

/-- Explicit price-induced linear follower coefficient $\lambda_i(\delta_i) = \Delta t \bigl(
(M_i^{\mathrm{in}})^\top \pi^{\mathrm{buy}}_i(\delta_i) - (M_i^{\mathrm{out}})^\top
\pi^{\mathrm{sell}}_i(\delta_i)\bigr)$ (`eq:lambda_i_energy`). -/
def lambdaEnergyVec {Time : Type*} [Fintype Time] [DecidableEq Time] (dt : ℝ)
    (lamBuy lamSell : Time → ℝ) (tauBase chiSell : ℝ) (δ_i : Time → ℝ) :
    (Time × HubVarKind) → ℝ :=
  dt • ((importSelectMatrix Time)ᵀ *ᵥ effectiveBuyPrice lamBuy tauBase δ_i -
    (exportSelectMatrix Time)ᵀ *ᵥ effectiveSellPrice lamSell chiSell δ_i)

theorem lambdaEnergyVec_apply {Time : Type*} [Fintype Time] [DecidableEq Time] (dt : ℝ)
    (lamBuy lamSell : Time → ℝ) (tauBase chiSell : ℝ) (δ_i : Time → ℝ) (t : Time)
    (k : HubVarKind) :
    lambdaEnergyVec dt lamBuy lamSell tauBase chiSell δ_i (t, k) =
      match k with
      | .mIn => dt * effectiveBuyPrice lamBuy tauBase δ_i t
      | .mOut => -(dt * effectiveSellPrice lamSell chiSell δ_i t)
      | _ => 0 := by
  simp only [lambdaEnergyVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mulVec, dotProduct,
    transpose_apply, importSelectMatrix, exportSelectMatrix, Matrix.of_apply]
  cases k <;> simp [Finset.mem_univ]

/-- Linear part of `lambdaEnergyAffineMap` (`eq:lambda_i_energy`). -/
noncomputable def lambdaEnergyLinearMap {Time : Type*} [Fintype Time] (dt chiSell : ℝ) :
    EuclideanSpace ℝ Time →L[ℝ] EuclideanSpace ℝ (Time × HubVarKind) :=
  LinearMap.mkContinuous
    { toFun := fun δ_i ↦ WithLp.toLp 2 fun (t, k) ↦
        match k with
        | .mIn => dt * δ_i t
        | .mOut => -(dt * chiSell * δ_i t)
        | _ => 0
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 (funext fun (t, k) ↦ by
        cases k <;> simp <;> ring)
      map_smul' := fun r u ↦ WithLp.ofLp_injective 2 (funext fun (t, k) ↦ by
        cases k <;> simp <;> ring) }
    (|dt| * (1 + |chiSell|))
    (fun δ_i ↦ by
      have hsq : ‖(WithLp.toLp 2 (fun p : Time × HubVarKind ↦
            match p.2 with
            | .mIn => dt * δ_i p.1
            | .mOut => -(dt * chiSell * δ_i p.1)
            | _ => (0 : ℝ)) : EuclideanSpace ℝ (Time × HubVarKind))‖ ^ 2 ≤
          (|dt| * (1 + |chiSell|) * ‖δ_i‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hterm : ∀ t : Time, ∑ k : HubVarKind,
            ‖match k with
              | .mIn => dt * δ_i t
              | .mOut => -(dt * chiSell * δ_i t)
              | _ => (0 : ℝ)‖ ^ 2 =
            (dt ^ 2 * (1 + chiSell ^ 2)) * ‖δ_i t‖ ^ 2 := fun t ↦ by
          rw [sum_hubVarKind]
          simp only [Real.norm_eq_abs, sq_abs]
          ring
        simp_rw [hterm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
        have hscale : dt ^ 2 * (1 + chiSell ^ 2) ≤ (|dt| * (1 + |chiSell|)) ^ 2 := by
          have h1 : 1 + chiSell ^ 2 ≤ (1 + |chiSell|) ^ 2 := by
            nlinarith [abs_nonneg chiSell, sq_abs chiSell]
          rw [mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg dt)
        calc dt ^ 2 * (1 + chiSell ^ 2) * ‖δ_i‖ ^ 2
            ≤ (|dt| * (1 + |chiSell|)) ^ 2 * ‖δ_i‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
          _ = (|dt| * (1 + |chiSell|) * ‖δ_i‖) ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (norm_nonneg _))).1 hsq)

/-- Continuous affine map $\delta_i \mapsto \lambda_i(\delta_i)$ (`eq:lambda_i_energy`) on
`EuclideanSpace ℝ Time →ᴬ[ℝ] EuclideanSpace ℝ (Time × HubVarKind)`. -/
noncomputable def lambdaEnergyAffineMap {Time : Type*} [Fintype Time] (dt : ℝ)
    (lamBuy lamSell : Time → ℝ) (tauBase chiSell : ℝ) :
    EuclideanSpace ℝ Time →ᴬ[ℝ] EuclideanSpace ℝ (Time × HubVarKind) :=
  (lambdaEnergyLinearMap dt chiSell).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ Time)
      (WithLp.toLp 2 fun (t, k) ↦ match k with
        | .mIn => dt * (lamBuy t + tauBase)
        | .mOut => -(dt * lamSell t)
        | _ => 0)

theorem lambdaEnergyAffineMap_apply {Time : Type*} [Fintype Time] [DecidableEq Time] (dt : ℝ)
    (lamBuy lamSell : Time → ℝ) (tauBase chiSell : ℝ) (δ_i : EuclideanSpace ℝ Time) (t : Time)
    (k : HubVarKind) :
    (lambdaEnergyAffineMap dt lamBuy lamSell tauBase chiSell δ_i) (t, k) =
      lambdaEnergyVec dt lamBuy lamSell tauBase chiSell δ_i.ofLp (t, k) := by
  rw [lambdaEnergyVec_apply]
  simp only [lambdaEnergyAffineMap, ContinuousAffineMap.add_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
    Function.const_apply, PiLp.add_apply, lambdaEnergyLinearMap, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, effectiveBuyPrice, effectiveSellPrice]
  cases k <;> simp <;> ring

/-- **Exact hub energy billing identity**: $\langle x_i, \lambda_i(\delta_i) \rangle = \Delta t
\sum_t (\pi^{\mathrm{buy}}_{it} m_{it}^{\mathrm{in}} - \pi^{\mathrm{sell}}_{it}
m_{it}^{\mathrm{out}})$. -/
theorem inner_lambdaEnergyAffineMap_eq_billing {Time : Type*} [Fintype Time]
    (dt : ℝ) (lamBuy lamSell : Time → ℝ) (tauBase chiSell : ℝ)
    (x_i : EuclideanSpace ℝ (Time × HubVarKind)) (δ_i : EuclideanSpace ℝ Time) :
    ⟪x_i, lambdaEnergyAffineMap dt lamBuy lamSell tauBase chiSell δ_i⟫_ℝ =
      dt * ∑ t : Time,
        (effectiveBuyPrice lamBuy tauBase δ_i.ofLp t * x_i (t, .mIn) -
          effectiveSellPrice lamSell chiSell δ_i.ofLp t * x_i (t, .mOut)) := by
  classical
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  have hkind : ∀ t : Time, ∑ k : HubVarKind,
      (lambdaEnergyAffineMap dt lamBuy lamSell tauBase chiSell δ_i) (t, k) * x_i (t, k) =
      dt * (effectiveBuyPrice lamBuy tauBase δ_i.ofLp t * x_i (t, .mIn) -
        effectiveSellPrice lamSell chiSell δ_i.ofLp t * x_i (t, .mOut)) := fun t ↦ by
    rw [sum_hubVarKind]
    simp only [lambdaEnergyAffineMap_apply, lambdaEnergyVec_apply]
    ring
  simp_rw [hkind, ← Finset.mul_sum]

/-- **Symmetric net-withdrawal pricing ($\chi^{\mathrm{sell}} = 1$, `L1313`)**: the dynamic
congestion adder prices hub net withdrawals $w_{it} = m_{it}^{\mathrm{in}} - m_{it}^{\mathrm{out}}$
symmetrically. -/
theorem symmetric_net_withdrawal_pricing {Time : Type*} [Fintype Time]
    (dt : ℝ) (lamBuy lamSell : Time → ℝ) (tauBase : ℝ)
    (x_i : EuclideanSpace ℝ (Time × HubVarKind)) (δ_i : EuclideanSpace ℝ Time) :
    ⟪x_i, lambdaEnergyAffineMap dt lamBuy lamSell tauBase 1 δ_i -
        lambdaEnergyAffineMap dt lamBuy lamSell tauBase 1 0⟫_ℝ =
      dt * ∑ t : Time, δ_i t * netWithdrawal x_i.ofLp t := by
  rw [inner_sub_right, inner_lambdaEnergyAffineMap_eq_billing,
    inner_lambdaEnergyAffineMap_eq_billing, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [effectiveBuyPrice, effectiveSellPrice, netWithdrawal_def, WithLp.ofLp_zero,
    Pi.zero_apply, one_mul, add_zero, mul_zero]
  ring

/-- **Import-only congestion surcharge ($\chi^{\mathrm{sell}} = 0$, `L1313`)**: the dynamic
congestion adder falls strictly on grid imports $m_{it}^{\mathrm{in}}$. -/
theorem import_only_surcharge_pricing {Time : Type*} [Fintype Time] (dt : ℝ)
    (lamBuy lamSell : Time → ℝ) (tauBase : ℝ) (x_i : EuclideanSpace ℝ (Time × HubVarKind))
    (δ_i : EuclideanSpace ℝ Time) :
    ⟪x_i, lambdaEnergyAffineMap dt lamBuy lamSell tauBase 0 δ_i -
        lambdaEnergyAffineMap dt lamBuy lamSell tauBase 0 0⟫_ℝ =
      dt * ∑ t : Time, δ_i t * x_i (t, .mIn) := by
  rw [inner_sub_right, inner_lambdaEnergyAffineMap_eq_billing,
    inner_lambdaEnergyAffineMap_eq_billing, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [effectiveBuyPrice, effectiveSellPrice, WithLp.ofLp_zero, Pi.zero_apply, zero_mul,
    add_zero]
  ring

/-- Broadcast common-adder policy map $\delta_c \mapsto ((i, t) \mapsto \delta_{c, t})$ (`L1323`,
`L1605`). -/
noncomputable def broadcastPrice (Hubs Time : Type*) [Fintype Hubs] [Fintype Time] :
    EuclideanSpace ℝ Time →ᴬ[ℝ] EuclideanSpace ℝ (Hubs × Time) :=
  (LinearMap.mkContinuous
    { toFun := fun δ_c ↦ WithLp.toLp 2 fun p : Hubs × Time ↦ δ_c p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (Fintype.card Hubs : ℝ))
    (fun δ_c ↦ by
      have hsq : ‖(WithLp.toLp 2 (fun p : Hubs × Time ↦ δ_c p.2) :
            EuclideanSpace ℝ (Hubs × Time))‖ ^ 2 =
          (Real.sqrt (Fintype.card Hubs : ℝ) * ‖δ_c‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq.le)).toContinuousAffineMap

@[simp]
theorem broadcastPrice_apply {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    (δ_c : EuclideanSpace ℝ Time) (i : Hubs) (t : Time) :
    (broadcastPrice Hubs Time δ_c) (i, t) = δ_c t := rfl

end EffectivePricesAndMaps

/-! ### 2. Regularization, Application Leader Objective, SCA Convexity, and Standing Assumptions
(`eq:application_F`--`eq:application_sca`) -/

section ApplicationSCA

/-- Cross-hub mean price adder $\bar\delta_t = |\mathcal{H}|^{-1} \sum_{i \in \mathcal{H}}
\delta_{it}$ (`eq:price_regularization`). -/
noncomputable def avgHubPrice {Hubs Time : Type*} [Fintype Hubs]
    (δ : EuclideanSpace ℝ (Hubs × Time)) (t : Time) : ℝ :=
  (∑ i : Hubs, δ (i, t)) / (Fintype.card Hubs : ℝ)

/-- Dynamic price regularization $R(\delta) = \beta^{\mathrm{level}} \sum_{t, i} \delta_{it}^2 +
\beta^{\mathrm{fair}} \sum_{t, i} (\delta_{it} - \bar\delta_t)^2$ (`eq:price_regularization`). -/
noncomputable def priceRegularization {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    (βLevel βFair : ℝ) (δ : EuclideanSpace ℝ (Hubs × Time)) : ℝ :=
  βLevel * ∑ t : Time, ∑ i : Hubs, (δ (i, t)) ^ 2 +
    βFair * ∑ t : Time, ∑ i : Hubs, (δ (i, t) - avgHubPrice δ t) ^ 2

theorem priceRegularization_def {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    (βLevel βFair : ℝ) (δ : EuclideanSpace ℝ (Hubs × Time)) :
    priceRegularization βLevel βFair δ =
      βLevel * ∑ t : Time, ∑ i : Hubs, (δ (i, t)) ^ 2 +
        βFair * ∑ t : Time, ∑ i : Hubs, (δ (i, t) - avgHubPrice δ t) ^ 2 := rfl

/-- Nonnegativity of `priceRegularization` whenever `0 ≤ βLevel` and `0 ≤ βFair`. -/
theorem priceRegularization_nonneg {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    {βLevel βFair : ℝ} (hL : 0 ≤ βLevel) (hF : 0 ≤ βFair)
    (δ : EuclideanSpace ℝ (Hubs × Time)) : 0 ≤ priceRegularization βLevel βFair δ :=
  add_nonneg
    (mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hF (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Global convexity of `priceRegularization` whenever `0 ≤ βLevel` and `0 ≤ βFair`. -/
theorem convexOn_priceRegularization {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    {βLevel βFair : ℝ} (hL : 0 ≤ βLevel) (hF : 0 ≤ βFair) :
    ConvexOn ℝ Set.univ (priceRegularization (Hubs := Hubs) (Time := Time) βLevel βFair) := by
  refine ⟨convex_univ, fun δ₁ _ δ₂ _ a b ha hb hab ↦ ?_⟩
  have hsq : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := fun u v ↦ by
    have hs : (a * u + b * v) ^ 2 =
        a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by
      calc (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - a * b * (u - v) ^ 2 := by ring
        _ = a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := by rw [hab, one_mul]
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have havg : ∀ t : Time, avgHubPrice (a • δ₁ + b • δ₂) t =
      a * avgHubPrice δ₁ t + b * avgHubPrice δ₂ t := fun t ↦ by
    simp only [avgHubPrice, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hlev : ∑ t : Time, ∑ i : Hubs, ((a • δ₁ + b • δ₂) (i, t)) ^ 2 ≤
      a * ∑ t : Time, ∑ i : Hubs, (δ₁ (i, t)) ^ 2 +
        b * ∑ t : Time, ∑ i : Hubs, (δ₂ (i, t)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hsq _ _
  have hfair : ∑ t : Time, ∑ i : Hubs,
        ((a • δ₁ + b • δ₂) (i, t) - avgHubPrice (a • δ₁ + b • δ₂) t) ^ 2 ≤
      a * ∑ t : Time, ∑ i : Hubs, (δ₁ (i, t) - avgHubPrice δ₁ t) ^ 2 +
        b * ∑ t : Time, ∑ i : Hubs, (δ₂ (i, t) - avgHubPrice δ₂ t) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [havg t]
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show
      a * δ₁ (i, t) + b * δ₂ (i, t) - (a * avgHubPrice δ₁ t + b * avgHubPrice δ₂ t) =
        a * (δ₁ (i, t) - avgHubPrice δ₁ t) + b * (δ₂ (i, t) - avgHubPrice δ₂ t) by ring]
      using hsq (δ₁ (i, t) - avgHubPrice δ₁ t) (δ₂ (i, t) - avgHubPrice δ₂ t)
  simp only [priceRegularization_def, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hlev hL, mul_le_mul_of_nonneg_left hfair hF]

/-- Under `βLevel = 0` and `0 < βFair`, regularization vanishes iff all hubs see the same
period-$t$ price adder (`∀ i t, δ (i, t) = avgHubPrice δ t`). -/
theorem priceRegularization_fair_eq_zero_iff {Hubs Time : Type*} [Fintype Hubs] [Fintype Time]
    {βFair : ℝ} (hF : 0 < βFair) (δ : EuclideanSpace ℝ (Hubs × Time)) :
    priceRegularization 0 βFair δ = 0 ↔ ∀ i t, δ (i, t) = avgHubPrice δ t := by
  rw [priceRegularization_def, zero_mul, zero_add, mul_eq_zero, or_iff_right hF.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, sub_eq_zero]
  exact forall_comm

/-- On any broadcast common-adder policy `broadcastPrice Hubs Time δ_c`, the cross-hub dispersion
term vanishes identically. -/
theorem priceRegularization_broadcastPrice {Hubs Time : Type*} [Fintype Hubs] [Nonempty Hubs]
    [Fintype Time] (βLevel βFair : ℝ) (δ_c : EuclideanSpace ℝ Time) :
    priceRegularization βLevel βFair (broadcastPrice Hubs Time δ_c) =
      βLevel * (Fintype.card Hubs : ℝ) * ∑ t : Time, (δ_c t) ^ 2 := by
  have havg : ∀ t : Time, avgHubPrice (broadcastPrice Hubs Time δ_c) t = δ_c t := fun t ↦ by
    simp only [avgHubPrice, broadcastPrice_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card Hubs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp [hcard]
  simp only [priceRegularization_def, broadcastPrice_apply, havg, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- Upper-level distribution-network leader objective (`eq:application_F`):
$F(x, \delta) = J^{\mathrm{cong}}(x) + J^{\mathrm{op}}(x) + R(\delta)$. -/
noncomputable def leaderAppObj {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] (Gamma : ℝ → ℝ) (αLine αSub : ℝ) (fBg : Lines → Time → ℝ)
    (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ) (sBg : Time → ℝ) (sBarPlus sBarMinus : ℝ)
    (jOp : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind) → ℝ) (βLevel βFair : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind))
    (δ : EuclideanSpace ℝ (Hubs × Time)) : ℝ :=
  congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus x + jOp x +
    priceRegularization βLevel βFair δ

/-- Joint convexity of `leaderAppObj` in `(x, δ)` on `SCAVarSpace` (`ass:leader_convex`). -/
theorem convexOn_leaderAppObj {Hubs Time Lines : Type*} [Fintype Hubs] [Fintype Time]
    [Fintype Lines] {Gamma : ℝ → ℝ} (hGamma_conv : ConvexOn ℝ Set.univ Gamma)
    (hGamma_mono : Monotone Gamma) {αLine αSub : ℝ} (hαL : 0 ≤ αLine) (hαS : 0 ≤ αSub)
    (fBg : Lines → Time → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ) (sBg : Time → ℝ)
    (sBarPlus sBarMinus : ℝ) {jOp : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind) → ℝ}
    (hjOp : ConvexOn ℝ Set.univ jOp) {βLevel βFair : ℝ} (hβL : 0 ≤ βLevel) (hβF : 0 ≤ βFair) :
    ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs (fun _ ↦ Time × HubVarKind)
        (EuclideanSpace ℝ (Hubs × Time)) ↦
      leaderAppObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus jOp βLevel βFair
        z.fst z.snd) := by
  have hcong : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs (fun _ ↦ Time × HubVarKind)
      (EuclideanSpace ℝ (Hubs × Time)) ↦
      congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus z.fst) :=
    (convexOn_congestionObj hGamma_conv hGamma_mono hαL hαS fBg H fBar sBg sBarPlus
      sBarMinus).comp_linearMap (WithLp.fstL 2 ℝ _ _).toLinearMap
  have hop : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs (fun _ ↦ Time × HubVarKind)
      (EuclideanSpace ℝ (Hubs × Time)) ↦ jOp z.fst) :=
    hjOp.comp_linearMap (WithLp.fstL 2 ℝ _ _).toLinearMap
  have hreg : ConvexOn ℝ Set.univ (fun z : SCAVarSpace Hubs (fun _ ↦ Time × HubVarKind)
      (EuclideanSpace ℝ (Hubs × Time)) ↦ priceRegularization βLevel βFair z.snd) :=
    (convexOn_priceRegularization hβL hβF).comp_linearMap (WithLp.sndL 2 ℝ _ _).toLinearMap
  exact (hcong.add hop).add hreg

/-- **Application-level Standing Assumptions verification (`subsec:standing_assumptions`)**:
whenever each follower Hessian `Q i` is positive definite, each hub operational polyhedron
`hubFeasibleSet (params i)` is nonempty, `Gamma` is convex monotone, `0 ≤ αLine, αSub`, `jOp` is
convex, `0 ≤ βLevel, βFair`, and `δMin i ≤ δMax i`, all four Standing Assumptions (i)--(iv) hold
for any affine price map `lam`. -/
theorem distributionNetwork_satisfies_standingAssumptions {Hubs Lines : Type*} [Fintype Hubs]
    [Fintype Lines] {T : ℕ} (params : Hubs → EnergyHub T)
    {Q : (i : Hubs) → Matrix (Fin T × HubVarKind) (Fin T × HubVarKind) ℝ}
    (hQ : ∀ i, (Q i).PosDef)
    (hne : ∀ i, (hubFeasibleSet (params i)).Nonempty)
    (q : (i : Hubs) → (Fin T × HubVarKind) → ℝ)
    (lam : (i : Hubs) → EuclideanSpace ℝ (Hubs × Fin T) → EuclideanSpace ℝ (Fin T × HubVarKind))
    {δMin δMax : Hubs → ℝ} (hδ : ∀ i, δMin i ≤ δMax i)
    {Gamma : ℝ → ℝ} (hGamma_conv : ConvexOn ℝ Set.univ Gamma) (hGamma_mono : Monotone Gamma)
    {αLine αSub : ℝ} (hαL : 0 ≤ αLine) (hαS : 0 ≤ αSub)
    (fBg : Lines → Fin T → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (sBg : Fin T → ℝ) (sBarPlus sBarMinus : ℝ)
    {jOp : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind) → ℝ}
    (hjOp : ConvexOn ℝ Set.univ jOp) {βLevel βFair : ℝ} (hβL : 0 ≤ βLevel) (hβF : 0 ≤ βFair) :
    StandingAssumptions Q q (fun i ↦ hubFeasibleSet (params i)) lam
      (priceBoxSet (Time := Fin T) δMin δMax)
      (leaderAppObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus jOp βLevel βFair) := by
  have hne_poly : ∀ i, (VariationalAnalysis.qpAffineFeasibleSet (hubIneqMatrix T)
      (hubIneqRhs (params i)) (hubEqMatrix (params i)) (hubEqRhs (params i))).Nonempty :=
    fun i ↦ by rw [← hubFeasibleSet_eq_qpAffineFeasibleSet]; exact hne i
  have h1 : IsConvexPriceResponse Q (fun i ↦ hubFeasibleSet (params i)) := fun i ↦
    ⟨hne i, isClosed_hubFeasibleSet (params i), convex_hubFeasibleSet (params i), (hQ i).posSemidef⟩
  have h2_poly := wellPosedFollower_of_posDef hQ q (fun _ ↦ hubIneqMatrix T)
    (fun i ↦ hubIneqRhs (params i)) (fun i ↦ hubEqMatrix (params i))
    (fun i ↦ hubEqRhs (params i)) hne_poly lam (priceBoxSet (Time := Fin T) δMin δMax)
  have h2 : IsWellPosedFollower Q q (fun i ↦ hubFeasibleSet (params i)) lam
      (priceBoxSet (Time := Fin T) δMin δMax) := by
    simpa only [hubFeasibleSet_eq_qpAffineFeasibleSet] using h2_poly
  have h3 : IsLeaderConvex (priceBoxSet (Time := Fin T) δMin δMax)
      (leaderAppObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus jOp βLevel βFair) :=
    ⟨nonempty_priceBoxSet_of_le hδ, isClosed_priceBoxSet δMin δMax, convex_priceBoxSet δMin δMax,
      convexOn_leaderAppObj hGamma_conv hGamma_mono hαL hαS fBg H fBar sBg sBarPlus sBarMinus
        hjOp hβL hβF⟩
  have h4 := isConjugateRegular_of_wellPosed h1 h2
  exact ⟨h1, h2, h3, h4⟩

/-- **$\Gamma_0$ regularity of the application-level SCA subproblem (`eq:application_sca`)**:
both `leaderAppObj` and affine price maps (such as `lambdaEnergyAffineMap` composed with
`hubPriceProj`) yield an extended-real `InGamma0` SCA subproblem objective. -/
theorem inGamma0_applicationSCA {Hubs Lines : Type*} [Fintype Hubs] [Fintype Lines] {T : ℕ}
    (params : Hubs → EnergyHub T)
    {Q : (i : Hubs) → Matrix (Fin T × HubVarKind) (Fin T × HubVarKind) ℝ}
    (hQ : ∀ i, (Q i).PosDef) (hne : ∀ i, (hubFeasibleSet (params i)).Nonempty)
    (q : (i : Hubs) → (Fin T × HubVarKind) → ℝ)
    (lam : (i : Hubs) → EuclideanSpace ℝ (Hubs × Fin T) →ᴬ[ℝ] EuclideanSpace ℝ (Fin T × HubVarKind))
    {δMin δMax : Hubs → ℝ} (hδ : ∀ i, δMin i ≤ δMax i)
    {Gamma : ℝ → ℝ} (hGamma_conv : ConvexOn ℝ Set.univ Gamma) (hGamma_mono : Monotone Gamma)
    {αLine αSub : ℝ} (hαL : 0 ≤ αLine) (hαS : 0 ≤ αSub)
    (fBg : Lines → Fin T → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (sBg : Fin T → ℝ) (sBarPlus sBarMinus : ℝ)
    {jOp : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind) → ℝ}
    (hjOp : ConvexOn ℝ Set.univ jOp) {βLevel βFair : ℝ} (hβL : 0 ≤ βLevel) (hβF : 0 ≤ βFair)
    {ρ : ℝ} (hρ : 0 < ρ)
    (x_k : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind))
    (δ_k : EuclideanSpace ℝ (Hubs × Fin T)) :
    InGamma0 (scaSubproblemObj Q q (fun i ↦ hubFeasibleSet (params i)) (fun i δ ↦ lam i δ)
        (priceBoxSet (Time := Fin T) δMin δMax)
        (leaderAppObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus jOp βLevel βFair)
        ρ x_k δ_k) :=
  inGamma0_scaSubproblemObj_of_standing lam
    (distributionNetwork_satisfies_standingAssumptions params hQ hne q (fun i δ ↦ lam i δ) hδ
      hGamma_conv hGamma_mono hαL hαS fBg H fBar sBg sBarPlus sBarMinus hjOp hβL hβF)
    hρ x_k δ_k

/-- **Convexity of the application-level SCA subproblem (`eq:application_sca`)**: the
real-valued domain restriction of the application SCA subproblem objective is convex for all
`0 ≤ ρ`. -/
theorem convexOn_applicationSCA {Hubs Lines : Type*} [Fintype Hubs] [Fintype Lines] {T : ℕ}
    (params : Hubs → EnergyHub T)
    {Q : (i : Hubs) → Matrix (Fin T × HubVarKind) (Fin T × HubVarKind) ℝ}
    (hQ : ∀ i, (Q i).PosSemidef) (hne : ∀ i, (hubFeasibleSet (params i)).Nonempty)
    (q : (i : Hubs) → (Fin T × HubVarKind) → ℝ)
    (lam : (i : Hubs) → EuclideanSpace ℝ (Hubs × Fin T) →ᴬ[ℝ] EuclideanSpace ℝ (Fin T × HubVarKind))
    (δMin δMax : Hubs → ℝ)
    {Gamma : ℝ → ℝ} (hGamma_conv : ConvexOn ℝ Set.univ Gamma) (hGamma_mono : Monotone Gamma)
    {αLine αSub : ℝ} (hαL : 0 ≤ αLine) (hαS : 0 ≤ αSub)
    (fBg : Lines → Fin T → ℝ) (H : Matrix Lines Hubs ℝ) (fBar : Lines → ℝ)
    (sBg : Fin T → ℝ) (sBarPlus sBarMinus : ℝ)
    {jOp : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind) → ℝ}
    (hjOp : ConvexOn ℝ Set.univ jOp) {βLevel βFair : ℝ} (hβL : 0 ≤ βLevel) (hβF : 0 ≤ βFair)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x_k : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind))
    (δ_k : EuclideanSpace ℝ (Hubs × Fin T)) :
    let S : Set (SCAVarSpace Hubs (fun _ ↦ Fin T × HubVarKind) (EuclideanSpace ℝ (Hubs × Fin T))) :=
      {z | z.snd ∈ priceBoxSet (Time := Fin T) δMin δMax ∧
        ∀ i, z.fst i ∈ hubFeasibleSet (params i) ∧
          TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin T × HubVarKind)))
            (phiExtended (Q i) (q i) (hubFeasibleSet (params i))) (-lam i z.snd) ≠ ⊤}
    ConvexOn ℝ S (fun z ↦
      (scaSubproblemObj Q q (fun i ↦ hubFeasibleSet (params i)) (fun i δ ↦ lam i δ)
        (priceBoxSet (Time := Fin T) δMin δMax)
        (leaderAppObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus jOp βLevel βFair)
        ρ x_k δ_k z).toReal) :=
  convexOn_toReal_scaSubproblemObj
    (fun i ↦ ⟨hne i, isClosed_hubFeasibleSet (params i), convex_hubFeasibleSet (params i), hQ i⟩)
    lam (convex_priceBoxSet δMin δMax)
    (convexOn_leaderAppObj hGamma_conv hGamma_mono hαL hαS fBg H fBar sBg sBarPlus sBarMinus
      hjOp hβL hβF)
    hρ x_k δ_k

end ApplicationSCA

/-! ### 3. Flexibility Metrics and Centralized Lower Bound (`eq:flex_metrics`, `L1605`) -/

section MetricsAndLowerBound

/-- Total flexible-load shifting metric $E^{\mathrm{flex,shift}} = \sum_{i, t} |u_{it} -
u_{it}^0| \Delta t$ (`eq:flex_metrics`). -/
def flexShiftMetric {Hubs Time : Type*} [Fintype Hubs] [Fintype Time] (dt : ℝ)
    (u0 : Hubs → Time → ℝ) (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) : ℝ :=
  ∑ i : Hubs, ∑ t : Time, |(x i) (t, .u) - u0 i t| * dt

/-- Total battery energy throughput metric $E^{\mathrm{bat,thr}} = \sum_{i, t}
(p_{it}^{\mathrm{ch}} + p_{it}^{\mathrm{dis}}) \Delta t$ (`eq:flex_metrics`). -/
def batteryThroughputMetric {Hubs Time : Type*} [Fintype Hubs] [Fintype Time] (dt : ℝ)
    (x : HubResponseSpace Hubs (fun _ ↦ Time × HubVarKind)) : ℝ :=
  ∑ i : Hubs, ∑ t : Time, ((x i) (t, .pCh) + (x i) (t, .pDis)) * dt

/-- Epigraph bound: for feasible hub schedules with `0 ≤ dt`, the epigraph sum $\sum_{i, t} a_{it}
\Delta t$ upper bounds `flexShiftMetric`. -/
theorem flexShiftMetric_le_deviation_epigraph {Hubs : Type*} [Fintype Hubs] {T : ℕ}
    (params : Hubs → EnergyHub T) {dt : ℝ} (hdt : 0 ≤ dt)
    {x : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind)}
    (hx : ∀ i, x i ∈ hubFeasibleSet (params i)) :
    flexShiftMetric dt (fun i t ↦ (params i).u0 t) x ≤
      ∑ i : Hubs, ∑ t : Fin T, (x i) (t, .a) * dt := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_right ?_ hdt
  have habs := (hx i).2.2.2.1 t
  exact abs_le.2 ⟨by linarith, habs.1⟩

/-- **Centralized physical lower bound (`L1605`)**: every bilevel-feasible point `(xStar, δStar)`
satisfies `∀ i, xStar i ∈ hubFeasibleSet (params i)`. Therefore, any centralized minimizer `xCent`
of the physical objective $J^{\mathrm{cong}}(x) + J^{\mathrm{op}}(x)$ over the joint operational
polyhedron $\prod_i \mathcal{X}_i$ achieves cost no greater than any bilevel solution. -/
theorem centralized_lower_bound_le_bilevel {Hubs Delta Lines : Type*} [Fintype Hubs]
    [Fintype Lines] {T : ℕ} (params : Hubs → EnergyHub T)
    (Q : (i : Hubs) → Matrix (Fin T × HubVarKind) (Fin T × HubVarKind) ℝ)
    (q : (i : Hubs) → (Fin T × HubVarKind) → ℝ)
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Fin T × HubVarKind)) (D : Set Delta)
    (Gamma : ℝ → ℝ) (αLine αSub : ℝ) (fBg : Lines → Fin T → ℝ) (H : Matrix Lines Hubs ℝ)
    (fBar : Lines → ℝ) (sBg : Fin T → ℝ) (sBarPlus sBarMinus : ℝ)
    (jOp : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind) → ℝ)
    {xCent : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind)}
    (hcent : IsMinOn (fun x ↦ congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus x +
        jOp x) {x | ∀ i, x i ∈ hubFeasibleSet (params i)} xCent)
    {xStar : HubResponseSpace Hubs (fun _ ↦ Fin T × HubVarKind)} {δStar : Delta}
    (hbilevel : IsBilevelFeasible Q q (fun i ↦ hubFeasibleSet (params i)) lam D xStar δStar) :
    congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus xCent + jOp xCent ≤
      congestionObj Gamma αLine αSub fBg H fBar sBg sBarPlus sBarMinus xStar + jOp xStar :=
  hcent fun i ↦ (hbilevel.2 i).1

end MetricsAndLowerBound

/-! ### 4. Concrete Multi-Hub Multi-Period Radial-Feeder QP Witness -/

section ConcreteFeederWitness

private noncomputable def witnessEnergyHub : EnergyHub 2 where
  dt := 1
  dFix := ![0, 0]
  pvAvail := ![0, 0]
  u0 := ![2, 2]
  alphaDown := 1 / 2
  alphaUp := 1 / 2
  etaCh := 1
  etaDis := 1
  eInit := 0
  eMin := 0
  eMax := 2
  pChMax := 1
  pDisMax := 1
  pBatMax := ![1, 1]
  mInMax := ![10, 10]
  mOutMax := ![10, 10]
  cPvMax := ![0, 0]
  gMax := ![0, 0]

private noncomputable def witnessHubVec (u₀ u₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2 × HubVarKind) :=
  WithLp.toLp 2 fun (t, k) ↦
    match k with
    | .mIn => if t = 0 then u₀ else u₁
    | .u => if t = 0 then u₀ else u₁
    | .a => if t = 0 then |u₀ - 2| else |u₁ - 2|
    | _ => 0

private lemma witnessHubVec_mem (u₀ u₁ : ℝ) (hu0_lo : 1 ≤ u₀) (hu0_hi : u₀ ≤ 3)
    (hu1_lo : 1 ≤ u₁) (hu1_hi : u₁ ≤ 3) (hsum : u₀ + u₁ = 4) :
    witnessHubVec u₀ u₁ ∈ hubFeasibleSet witnessEnergyHub := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub] <;> constructor <;> linarith
  · simp [Fin.sum_univ_two, witnessHubVec, witnessEnergyHub]; linarith
  · fin_cases t
    · suffices u₀ - 2 ≤ |u₀ - 2| ∧ 2 - u₀ ≤ |u₀ - 2| by
        simpa [witnessHubVec, witnessEnergyHub]
      exact ⟨le_abs_self _, by linarith [neg_le_abs (u₀ - 2)]⟩
    · suffices u₁ - 2 ≤ |u₁ - 2| ∧ 2 - u₁ ≤ |u₁ - 2| by
        simpa [witnessHubVec, witnessEnergyHub]
      exact ⟨le_abs_self _, by linarith [neg_le_abs (u₁ - 2)]⟩
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub] <;> constructor <;> linarith
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]
  · fin_cases t <;> simp [witnessHubVec, witnessEnergyHub]

private lemma witness_follower_opt_base (q : (Fin 2 × HubVarKind) → ℝ)
    (hq : q = fun (t, k) ↦ if k = .u ∧ t = 1 then 6 else 0)
    (lamBuy lamSell : Fin 2 → ℝ) (hBuy : lamBuy = ![10, 10]) (hSell : lamSell = ![10, 10]) :
    let xB := witnessHubVec 3 1
    let lamB := lambdaEnergyAffineMap 1 lamBuy lamSell 0 1 0
    IsMinOn (fun z : EuclideanSpace ℝ (Fin 2 × HubVarKind) ↦
        followerQPObj (1 : Matrix (Fin 2 × HubVarKind) (Fin 2 × HubVarKind) ℝ)
          q lamB.ofLp z.ofLp)
      (hubFeasibleSet witnessEnergyHub) xB := by
  intro xB lamB z hz
  simp only [Set.mem_ofPred_eq, followerQPObj_eq_qpObj_add_inner, Optimization.qpObj_def,
    Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hbill : ∀ v : EuclideanSpace ℝ (Fin 2 × HubVarKind), ⟪v, lamB⟫_ℝ =
      10 * ((v.ofLp (0, .mIn) - v.ofLp (0, .mOut)) +
        (v.ofLp (1, .mIn) - v.ofLp (1, .mOut))) := fun v ↦ by
    rw [show lamB = lambdaEnergyAffineMap 1 lamBuy lamSell 0 1 0 from rfl,
      inner_lambdaEnergyAffineMap_eq_billing]
    simp only [Fin.sum_univ_two, Fin.isValue, effectiveBuyPrice, effectiveSellPrice,
      hBuy, hSell, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero,
      Pi.zero_apply, add_zero, mul_zero, one_mul]
    rw [show ∀ p, v p = v.ofLp p from fun _ ↦ rfl]
    ring
  have hz_pb0 := hz.1 0
  have hz_pb1 := hz.1 1
  have hz_fe := hz.2.2.1
  have hz_abs0 := hz.2.2.2.1 0
  have hz_abs1 := hz.2.2.2.1 1
  have hz_sd0 := hz.2.2.2.2.1 0
  have hz_sd1 := hz.2.2.2.2.1 1
  have hz_e0 := (hz.2.2.2.2.2.1 0).1
  have hz_e1 := (hz.2.2.2.2.2.1 1).1
  have hz_mOut0 := (hz.2.2.2.2.2.2.2.2.2.2.1 0).1
  have hz_mOut1 := (hz.2.2.2.2.2.2.2.2.2.2.1 1).1
  have hz_c0 := hz.2.2.2.2.2.2.2.2.2.2.2.1 0
  have hz_c1 := hz.2.2.2.2.2.2.2.2.2.2.2.1 1
  have hz_g0 := hz.2.2.2.2.2.2.2.2.2.2.2.2 0
  have hz_g1 := hz.2.2.2.2.2.2.2.2.2.2.2.2 1
  simp only [witnessEnergyHub, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_self, prevSoc_zero_neZero, prevSoc_one_fin, inv_one,
    mul_one] at hz_pb0 hz_pb1 hz_fe hz_abs0 hz_abs1 hz_sd0 hz_sd1 hz_e0 hz_e1
  simp only [witnessEnergyHub, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hz_mOut0 hz_mOut1 hz_c0 hz_c1 hz_g0 hz_g1
  have hc0 : z.ofLp (0, .cPv) = 0 := le_antisymm hz_c0.2 hz_c0.1
  have hc1 : z.ofLp (1, .cPv) = 0 := le_antisymm hz_c1.2 hz_c1.1
  have hg0 : z.ofLp (0, .g) = 0 := le_antisymm hz_g0.2 hz_g0.1
  have hg1 : z.ofLp (1, .g) = 0 := le_antisymm hz_g1.2 hz_g1.1
  have heq_sum : ∀ v : EuclideanSpace ℝ (Fin 2 × HubVarKind),
      v.ofLp ⬝ᵥ v.ofLp = ∑ t : Fin 2, (v.ofLp (t, .mIn) ^ 2 + v.ofLp (t, .mOut) ^ 2 +
        v.ofLp (t, .u) ^ 2 + v.ofLp (t, .pCh) ^ 2 + v.ofLp (t, .pDis) ^ 2 +
        v.ofLp (t, .e) ^ 2 + v.ofLp (t, .a) ^ 2 + v.ofLp (t, .cPv) ^ 2 +
        v.ofLp (t, .g) ^ 2) := fun v ↦ by
    simp only [dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sum_hubVarKind]
    ring
  have hqdot : ∀ v : EuclideanSpace ℝ (Fin 2 × HubVarKind), q ⬝ᵥ v.ofLp = 6 * v.ofLp (1, .u) :=
    fun v ↦ by
      simp only [dotProduct, hq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
      rw [sum_hubVarKind, sum_hubVarKind]
      simp [Fin.isValue]
  rw [heq_sum xB, heq_sum z, hqdot xB, hqdot z, hbill xB, hbill z]
  simp only [Fin.sum_univ_two, Fin.isValue, xB, witnessHubVec, WithLp.ofLp_toLp,
    ↓reduceIte, one_ne_zero]
  set d := z.ofLp (0, .u) - 3
  have ha0_sq : (1 + d) ^ 2 ≤ z.ofLp (0, .a) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have ha1_sq : (1 + d) ^ 2 ≤ z.ofLp (1, .a) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hm0 : z.ofLp (0, .mIn) = 3 + d + z.ofLp (0, .mOut) + z.ofLp (0, .e) := by linarith
  have hm1 : z.ofLp (1, .mIn) = 1 - d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e)) :=
    by linarith
  have hu0 : z.ofLp (0, .u) = 3 + d := by linarith
  have hu1 : z.ofLp (1, .u) = 1 - d := by linarith
  have hid :
      6 * (1 - d) +
          1 / 2 *
            ((3 + d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) ^ 2 + z.ofLp (0, .mOut) ^ 2 +
              (3 + d) ^ 2 + z.ofLp (0, .pCh) ^ 2 + z.ofLp (0, .pDis) ^ 2 + z.ofLp (0, .e) ^ 2 +
              (1 + d) ^ 2 + 0 ^ 2 + 0 ^ 2 +
              ((1 - d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) ^ 2 +
                z.ofLp (1, .mOut) ^ 2 + (1 - d) ^ 2 + z.ofLp (1, .pCh) ^ 2 +
                z.ofLp (1, .pDis) ^ 2 + z.ofLp (1, .e) ^ 2 + (1 + d) ^ 2 + 0 ^ 2 + 0 ^ 2)) +
          10 * (((3 + d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) - z.ofLp (0, .mOut)) +
            ((1 - d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) -
              z.ofLp (1, .mOut))) =
        57 +
          1 / 2 *
            ((d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) ^ 2 +
              (-d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) ^ 2 +
              z.ofLp (0, .mOut) ^ 2 + z.ofLp (1, .mOut) ^ 2 + 4 * d ^ 2 +
              z.ofLp (0, .pCh) ^ 2 + z.ofLp (1, .pCh) ^ 2 + z.ofLp (0, .pDis) ^ 2 +
              z.ofLp (1, .pDis) ^ 2 + z.ofLp (0, .e) ^ 2 + z.ofLp (1, .e) ^ 2) +
          3 * z.ofLp (0, .mOut) + z.ofLp (1, .mOut) + 2 * z.ofLp (0, .e) +
          11 * z.ofLp (1, .e) := by
    ring
  have hnn : 0 ≤
      1 / 2 *
          ((d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) ^ 2 +
            (-d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) ^ 2 +
            z.ofLp (0, .mOut) ^ 2 + z.ofLp (1, .mOut) ^ 2 + 4 * d ^ 2 +
            z.ofLp (0, .pCh) ^ 2 + z.ofLp (1, .pCh) ^ 2 + z.ofLp (0, .pDis) ^ 2 +
            z.ofLp (1, .pDis) ^ 2 + z.ofLp (0, .e) ^ 2 + z.ofLp (1, .e) ^ 2) +
        3 * z.ofLp (0, .mOut) + z.ofLp (1, .mOut) + 2 * z.ofLp (0, .e) + 11 * z.ofLp (1, .e) := by
    positivity
  have hxB_val : (6 : ℝ) * 1 +
      1 / 2 * (3 ^ 2 + 0 ^ 2 + 3 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + |3 - 2| ^ 2 + 0 ^ 2 + 0 ^ 2 +
        (1 ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + |1 - 2| ^ 2 + 0 ^ 2 + 0 ^ 2)) +
      10 * ((3 - 0) + (1 - 0)) = 57 := by norm_num
  rw [hxB_val, hm0, hm1, hu0, hu1, hc0, hc1, hg0, hg1]
  linarith [ha0_sq, ha1_sq, hid, hnn]

private lemma witness_follower_opt_priced (q : (Fin 2 × HubVarKind) → ℝ)
    (hq : q = fun (t, k) ↦ if k = .u ∧ t = 1 then 6 else 0)
    (lamBuy lamSell : Fin 2 → ℝ) (hBuy : lamBuy = ![10, 10]) (hSell : lamSell = ![10, 10]) :
    let xP := witnessHubVec 2 2
    let δP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
    let lamP := lambdaEnergyAffineMap 1 lamBuy lamSell 0 1 δP
    IsMinOn (fun z : EuclideanSpace ℝ (Fin 2 × HubVarKind) ↦
        followerQPObj (1 : Matrix (Fin 2 × HubVarKind) (Fin 2 × HubVarKind) ℝ)
          q lamP.ofLp z.ofLp)
      (hubFeasibleSet witnessEnergyHub) xP := by
  intro xP δP lamP z hz
  simp only [Set.mem_ofPred_eq, followerQPObj_eq_qpObj_add_inner, Optimization.qpObj_def,
    Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hbill : ∀ v : EuclideanSpace ℝ (Fin 2 × HubVarKind), ⟪v, lamP⟫_ℝ =
      16 * (v.ofLp (0, .mIn) - v.ofLp (0, .mOut)) +
        10 * (v.ofLp (1, .mIn) - v.ofLp (1, .mOut)) := fun v ↦ by
    rw [show lamP = lambdaEnergyAffineMap 1 lamBuy lamSell 0 1 δP from rfl,
      inner_lambdaEnergyAffineMap_eq_billing]
    simp only [Fin.sum_univ_two, Fin.isValue, effectiveBuyPrice, effectiveSellPrice,
      hBuy, hSell, δP, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, one_mul]
    rw [show ∀ p, v p = v.ofLp p from fun _ ↦ rfl]
    ring
  have hz_pb0 := hz.1 0
  have hz_pb1 := hz.1 1
  have hz_fe := hz.2.2.1
  have hz_sd0 := hz.2.2.2.2.1 0
  have hz_sd1 := hz.2.2.2.2.1 1
  have hz_e0 := (hz.2.2.2.2.2.1 0).1
  have hz_e1 := (hz.2.2.2.2.2.1 1).1
  have hz_mOut0 := (hz.2.2.2.2.2.2.2.2.2.2.1 0).1
  have hz_mOut1 := (hz.2.2.2.2.2.2.2.2.2.2.1 1).1
  have hz_c0 := hz.2.2.2.2.2.2.2.2.2.2.2.1 0
  have hz_c1 := hz.2.2.2.2.2.2.2.2.2.2.2.1 1
  have hz_g0 := hz.2.2.2.2.2.2.2.2.2.2.2.2 0
  have hz_g1 := hz.2.2.2.2.2.2.2.2.2.2.2.2 1
  simp only [witnessEnergyHub, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_self, prevSoc_zero_neZero, prevSoc_one_fin, inv_one,
    mul_one] at hz_pb0 hz_pb1 hz_fe hz_sd0 hz_sd1 hz_e0 hz_e1
  simp only [witnessEnergyHub, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hz_mOut0 hz_mOut1 hz_c0 hz_c1 hz_g0 hz_g1
  have hc0 : z.ofLp (0, .cPv) = 0 := le_antisymm hz_c0.2 hz_c0.1
  have hc1 : z.ofLp (1, .cPv) = 0 := le_antisymm hz_c1.2 hz_c1.1
  have hg0 : z.ofLp (0, .g) = 0 := le_antisymm hz_g0.2 hz_g0.1
  have hg1 : z.ofLp (1, .g) = 0 := le_antisymm hz_g1.2 hz_g1.1
  have heq_sum : ∀ v : EuclideanSpace ℝ (Fin 2 × HubVarKind),
      v.ofLp ⬝ᵥ v.ofLp = ∑ t : Fin 2, (v.ofLp (t, .mIn) ^ 2 + v.ofLp (t, .mOut) ^ 2 +
        v.ofLp (t, .u) ^ 2 + v.ofLp (t, .pCh) ^ 2 + v.ofLp (t, .pDis) ^ 2 +
        v.ofLp (t, .e) ^ 2 + v.ofLp (t, .a) ^ 2 + v.ofLp (t, .cPv) ^ 2 +
        v.ofLp (t, .g) ^ 2) := fun v ↦ by
    simp only [dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sum_hubVarKind]
    ring
  have hqdot : ∀ v : EuclideanSpace ℝ (Fin 2 × HubVarKind), q ⬝ᵥ v.ofLp = 6 * v.ofLp (1, .u) :=
    fun v ↦ by
      simp only [dotProduct, hq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
      rw [sum_hubVarKind, sum_hubVarKind]
      simp [Fin.isValue]
  rw [heq_sum xP, heq_sum z, hqdot xP, hqdot z, hbill xP, hbill z]
  simp only [Fin.sum_univ_two, Fin.isValue, xP, witnessHubVec, WithLp.ofLp_toLp,
    ↓reduceIte, one_ne_zero]
  set d := z.ofLp (0, .u) - 2
  have hm0 : z.ofLp (0, .mIn) = 2 + d + z.ofLp (0, .mOut) + z.ofLp (0, .e) := by linarith
  have hm1 : z.ofLp (1, .mIn) = 2 - d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e)) :=
    by linarith
  have hu0 : z.ofLp (0, .u) = 2 + d := by linarith
  have hu1 : z.ofLp (1, .u) = 2 - d := by linarith
  have hid :
      6 * (2 - d) +
          1 / 2 *
            ((2 + d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) ^ 2 + z.ofLp (0, .mOut) ^ 2 +
              (2 + d) ^ 2 + z.ofLp (0, .pCh) ^ 2 + z.ofLp (0, .pDis) ^ 2 + z.ofLp (0, .e) ^ 2 +
              z.ofLp (0, .a) ^ 2 + 0 ^ 2 + 0 ^ 2 +
              ((2 - d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) ^ 2 +
                z.ofLp (1, .mOut) ^ 2 + (2 - d) ^ 2 + z.ofLp (1, .pCh) ^ 2 +
                z.ofLp (1, .pDis) ^ 2 + z.ofLp (1, .e) ^ 2 + z.ofLp (1, .a) ^ 2 + 0 ^ 2 + 0 ^ 2)) +
          (16 * ((2 + d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) - z.ofLp (0, .mOut)) +
            10 * ((2 - d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) -
              z.ofLp (1, .mOut))) =
        72 +
          1 / 2 *
            ((d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) ^ 2 +
              (-d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) ^ 2 +
              z.ofLp (0, .mOut) ^ 2 + z.ofLp (1, .mOut) ^ 2 + 2 * d ^ 2 +
              z.ofLp (0, .pCh) ^ 2 + z.ofLp (1, .pCh) ^ 2 + z.ofLp (0, .pDis) ^ 2 +
              z.ofLp (1, .pDis) ^ 2 + z.ofLp (0, .e) ^ 2 + z.ofLp (1, .e) ^ 2 +
              z.ofLp (0, .a) ^ 2 + z.ofLp (1, .a) ^ 2) +
          2 * z.ofLp (0, .mOut) + 2 * z.ofLp (1, .mOut) + 6 * z.ofLp (0, .e) +
          12 * z.ofLp (1, .e) := by
    ring
  have hnn : 0 ≤
      1 / 2 *
          ((d + z.ofLp (0, .mOut) + z.ofLp (0, .e)) ^ 2 +
            (-d + z.ofLp (1, .mOut) + (z.ofLp (1, .e) - z.ofLp (0, .e))) ^ 2 +
            z.ofLp (0, .mOut) ^ 2 + z.ofLp (1, .mOut) ^ 2 + 2 * d ^ 2 +
            z.ofLp (0, .pCh) ^ 2 + z.ofLp (1, .pCh) ^ 2 + z.ofLp (0, .pDis) ^ 2 +
            z.ofLp (1, .pDis) ^ 2 + z.ofLp (0, .e) ^ 2 + z.ofLp (1, .e) ^ 2 +
            z.ofLp (0, .a) ^ 2 + z.ofLp (1, .a) ^ 2) +
        2 * z.ofLp (0, .mOut) + 2 * z.ofLp (1, .mOut) + 6 * z.ofLp (0, .e) +
        12 * z.ofLp (1, .e) := by
    positivity
  have hxP_val : (6 : ℝ) * 2 +
      1 / 2 * (2 ^ 2 + 0 ^ 2 + 2 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + |2 - 2| ^ 2 + 0 ^ 2 + 0 ^ 2 +
        (2 ^ 2 + 0 ^ 2 + 2 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + |2 - 2| ^ 2 + 0 ^ 2 + 0 ^ 2)) +
      (16 * (2 - 0) + 10 * (2 - 0)) = 72 := by norm_num
  rw [hxP_val, hm0, hm1, hu0, hu1, hc0, hc1, hg0, hg1]
  linarith [hid, hnn]

/-- **Concrete multi-hub multi-period radial-feeder QP witness** (`subsec:price_design`,
`subsec:benchmark_protocol`): on a concrete 3-bus, 2-line radial feeder (`0 → 1 → 2`, slack bus
`0`, unit susceptances, hubs at buses `1` and `2`, 2 settlement periods), with positive-definite
Hessians $Q_i = I$, non-empty 9-component polyhedra `hubFeasibleSet hub`, and affine broadcast
billing maps:
1. All four `StandingAssumptions` hold;
2. Without congestion pricing (`δ = 0`), the optimal hub responses produce nonzero line overload
   (`reportedLineCongestion = 3 > 0`);
3. With nonzero broadcast congestion price `δP = ![6, 0]` in `priceBoxSet (-40) 80`, the optimal
   hub responses satisfy exact zero Fenchel--Young optimality residuals and eliminate all line
   congestion (`0 < 3`). -/
theorem exists_radial_feeder_congestion_pricing_witness :
    ∃ (hub : EnergyHub 2) (fBg : Fin 2 → Fin 2 → ℝ) (fBar : Fin 2 → ℝ)
      (Q : Fin 2 → Matrix (Fin 2 × HubVarKind) (Fin 2 × HubVarKind) ℝ)
      (q : Fin 2 → (Fin 2 × HubVarKind) → ℝ)
      (lam : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) →ᴬ[ℝ]
        EuclideanSpace ℝ (Fin 2 × HubVarKind))
      (D : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)))
      (F : HubResponseSpace (Fin 2) (fun _ ↦ Fin 2 × HubVarKind) →
        EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ)
      (xBase xPriced : HubResponseSpace (Fin 2) (fun _ ↦ Fin 2 × HubVarKind))
      (δBase δPriced : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      let H := susceptancePTDF_induced_matrix ![0, 1] ![1, 2] ![1, 1] (0 : Fin 3) ![1, 2]
      (∀ i, (Q i).PosDef) ∧
      StandingAssumptions Q q (fun _ ↦ hubFeasibleSet hub)
        (fun i δ ↦ lam i δ) D F ∧
      IsBilevelFeasible Q q (fun _ ↦ hubFeasibleSet hub)
        (fun i δ ↦ lam i δ) D xBase δBase ∧
      IsSingleLevelFYFeasible Q q (fun _ ↦ hubFeasibleSet hub)
        (fun i δ ↦ lam i δ) D xPriced δPriced ∧
      0 < reportedLineCongestion fBg H fBar xBase ∧
      reportedLineCongestion fBg H fBar xPriced = 0 ∧
      reportedLineCongestion fBg H fBar xPriced <
        reportedLineCongestion fBg H fBar xBase := by
  let fromNode : Fin 2 → Fin 3 := ![0, 1]
  let toNode : Fin 2 → Fin 3 := ![1, 2]
  let b : Fin 2 → ℝ := ![1, 1]
  let slack : Fin 3 := 0
  let loc : Fin 2 → Fin 3 := ![1, 2]
  let H := susceptancePTDF_induced_matrix fromNode toNode b slack loc
  let fBg : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let fBar : Fin 2 → ℝ := ![4, 2]
  let Q : Fin 2 → Matrix (Fin 2 × HubVarKind) (Fin 2 × HubVarKind) ℝ := fun _ ↦ 1
  let q : Fin 2 → (Fin 2 × HubVarKind) → ℝ := fun _ (t, k) ↦ if k = .u ∧ t = 1 then 6 else 0
  let lamBuy : Fin 2 → ℝ := ![10, 10]
  let lamSell : Fin 2 → ℝ := ![10, 10]
  let lam_i : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2 × HubVarKind) :=
    lambdaEnergyAffineMap 1 lamBuy lamSell 0 1
  let lam : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2) →ᴬ[ℝ]
      EuclideanSpace ℝ (Fin 2 × HubVarKind) :=
    fun i ↦ lam_i.comp (hubPriceProj i).toContinuousAffineMap
  let δMin : Fin 2 → ℝ := fun _ ↦ -40
  let δMax : Fin 2 → ℝ := fun _ ↦ 80
  let D : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)) := priceBoxSet (Time := Fin 2) δMin δMax
  let F := leaderAppObj (Hubs := Fin 2) (Time := Fin 2) (Lines := Fin 2) id 1 0 fBg H fBar
    0 100 100 (fun _ ↦ 0) (1 / 100) 0
  let xBase : HubResponseSpace (Fin 2) (fun _ ↦ Fin 2 × HubVarKind) :=
    WithLp.toLp 2 fun _ ↦ witnessHubVec 3 1
  let xPriced : HubResponseSpace (Fin 2) (fun _ ↦ Fin 2 × HubVarKind) :=
    WithLp.toLp 2 fun _ ↦ witnessHubVec 2 2
  let δBase : EuclideanSpace ℝ (Fin 2 × Fin 2) := 0
  let δPriced : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    broadcastPrice (Fin 2) (Fin 2) (WithLp.toLp 2 ![6, 0])
  have hQ : ∀ i, (Q i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hne : ∀ _ : Fin 2, (hubFeasibleSet witnessEnergyHub).Nonempty :=
    fun _ ↦ ⟨witnessHubVec 2 2, witnessHubVec_mem 2 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hSA : StandingAssumptions Q q (fun _ ↦ hubFeasibleSet witnessEnergyHub)
      (fun i δ ↦ lam i δ) D F :=
    distributionNetwork_satisfies_standingAssumptions (fun _ : Fin 2 ↦ witnessEnergyHub)
      hQ hne q (fun i δ ↦ lam i δ) (fun _ ↦ by norm_num : ∀ i, δMin i ≤ δMax i)
      (convexOn_id convex_univ) monotone_id (αLine := 1) (αSub := 0) (by norm_num) (by norm_num)
      fBg H fBar 0 100 100 (convexOn_const 0 convex_univ) (βLevel := 1 / 100) (βFair := 0)
      (by norm_num) (by norm_num)
  have hxB_mem : witnessHubVec 3 1 ∈ hubFeasibleSet witnessEnergyHub :=
    witnessHubVec_mem 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxP_mem : witnessHubVec 2 2 ∈ hubFeasibleSet witnessEnergyHub :=
    witnessHubVec_mem 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hδB_mem : δBase ∈ D := fun _ _ ↦ by simp [δBase, δMin, δMax]
  have hδP_mem : δPriced ∈ D := fun _ t ↦ by
    (fin_cases t <;> simp [δPriced, δMin, δMax]); norm_num
  have hBase_feas : IsBilevelFeasible Q q (fun _ ↦ hubFeasibleSet witnessEnergyHub)
      (fun i δ ↦ lam i δ) D xBase δBase := by
    refine ⟨hδB_mem, fun i ↦ ⟨hxB_mem, ?_⟩⟩
    have hmin := witness_follower_opt_base (q i) rfl lamBuy lamSell rfl rfl
    have hlam0 : lam i δBase = lambdaEnergyAffineMap 1 lamBuy lamSell 0 1 0 := by
      change lam_i (hubPriceProj i δBase) = _
      rw [show δBase = 0 from rfl, map_zero]
    simpa [xBase, hlam0] using hmin
  have hPriced_feas : IsSingleLevelFYFeasible Q q (fun _ ↦ hubFeasibleSet witnessEnergyHub)
      (fun i δ ↦ lam i δ) D xPriced δPriced := by
    rw [← isBilevelFeasible_iff_isSingleLevelFYFeasible hSA.1]
    refine ⟨hδP_mem, fun i ↦ ⟨hxP_mem, ?_⟩⟩
    have hmin := witness_follower_opt_priced (q i) rfl lamBuy lamSell rfl rfl
    have hlamP : lam i δPriced =
        lambdaEnergyAffineMap 1 lamBuy lamSell 0 1 (WithLp.toLp 2 ![6, 0]) := by
      change lam_i (hubPriceProj i δPriced) = _
      rfl
    simpa [xPriced, hlamP] using hmin
  let B := ElectricalNetwork.busSusceptanceMatrix fromNode toNode b
  let R := ElectricalNetwork.slackReducedMatrix B slack
  have hBval : ∀ u v : Fin 3, B u v =
      if u = 0 then (if v = 0 then 1 else if v = 1 then -1 else 0)
      else if u = 1 then (if v = 0 then -1 else if v = 1 then 2 else -1)
      else (if v = 1 then -1 else if v = 2 then 1 else 0) := fun u v ↦ by
    rw [show B = ElectricalNetwork.busSusceptanceMatrix fromNode toNode b from rfl,
      ElectricalNetwork.busSusceptanceMatrix_def, Matrix.mul_apply]
    (fin_cases u <;> fin_cases v <;>
      simp [fromNode, toNode, b, Fin.sum_univ_two, Fin.isValue]); norm_num
  have huniv_ne : (Finset.univ : Finset {v : Fin 3 // v ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨v, hv⟩; fin_cases v <;> first | exact absurd rfl hv | simp
  let M_inv : Matrix {v : Fin 3 // v ≠ 0} {v : Fin 3 // v ≠ 0} ℝ :=
    Matrix.of fun i j ↦ if i.1 = 1 then 1 else if j.1 = 1 then 1 else 2
  have hRM : R * M_inv = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply, huniv_ne, Finset.sum_pair (by decide)]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj |
      (simp only [R, M_inv, ElectricalNetwork.slackReducedMatrix_apply, hBval, of_apply]; norm_num)
  have hdet : IsUnit R.det :=
    isUnit_iff_exists_inv.mpr ⟨M_inv.det, by rw [← Matrix.det_mul, hRM, Matrix.det_one]⟩
  have hptdf_val : ∀ l : Fin 2, ∀ k : Fin 2,
      H l k = if l = 0 then -1 else if k = 1 then -1 else 0 := by
    let θ₁ : Fin 3 → ℝ := ![0, 1, 1]
    let θ₂ : Fin 3 → ℝ := ![0, 1, 2]
    have hBθ₁ : B *ᵥ θ₁ = ![-1, 1, 0] := by
      ext i; simp only [mulVec, dotProduct, Fin.sum_univ_three, hBval]
      (fin_cases i <;> simp [θ₁]); norm_num
    have hBθ₂ : B *ᵥ θ₂ = ![-1, 0, 1] := by
      ext i; simp only [mulVec, dotProduct, Fin.sum_univ_three, hBval]
      (fin_cases i <;> simp [θ₂]); norm_num
    have hrec₁ := ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix hdet θ₁
    have hrec₂ := ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix hdet θ₂
    change ElectricalNetwork.slackReducedPTDF fromNode toNode b slack *ᵥ (B *ᵥ θ₁) =
        ElectricalNetwork.lineSusceptanceMatrix fromNode toNode b *ᵥ θ₁ at hrec₁
    change ElectricalNetwork.slackReducedPTDF fromNode toNode b slack *ᵥ (B *ᵥ θ₂) =
        ElectricalNetwork.lineSusceptanceMatrix fromNode toNode b *ᵥ θ₂ at hrec₂
    rw [hBθ₁] at hrec₁
    rw [hBθ₂] at hrec₂
    have hcol0 : ∀ r : Fin 2,
        ElectricalNetwork.slackReducedPTDF fromNode toNode b slack r 0 = 0 :=
      fun r ↦ ElectricalNetwork.slackReducedPTDF_col_slack fromNode toNode b slack r
    have hk0 : ∀ r : Fin 2,
        ElectricalNetwork.slackReducedPTDF fromNode toNode b slack r 1 =
          if r = 0 then -1 else 0 := fun r ↦ by
      have hl := congrFun hrec₁ r
      rw [mulVec, dotProduct, Fin.sum_univ_three] at hl
      simp [hcol0 r, ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply,
        fromNode, toNode, b, θ₁] at hl
      fin_cases r
      · simpa [fromNode, toNode, b] using hl
      · simpa [fromNode, toNode, b] using hl
    have hk1 : ∀ r : Fin 2,
        ElectricalNetwork.slackReducedPTDF fromNode toNode b slack r 2 = -1 := fun r ↦ by
      have hl := congrFun hrec₂ r
      rw [mulVec, dotProduct, Fin.sum_univ_three] at hl
      simp [hcol0 r, ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply,
        fromNode, toNode, b, θ₂] at hl
      have h12 : (1 : ℝ) - 2 = -1 := by norm_num
      fin_cases r
      · simpa [fromNode, toNode, b] using hl
      · simpa [fromNode, toNode, b, h12] using hl
    intro l k
    rw [show H l k = susceptancePTDF_induced_matrix fromNode toNode b slack loc l k from rfl,
      susceptancePTDF_induced_matrix_apply]
    fin_cases k
    · fin_cases l <;> simp [loc, hk0]
    · fin_cases l <;> simp [loc, hk1]
  have hflow_B : ∀ l t : Fin 2, ptdfLineFlow fBg H xBase l t =
      if l = 0 then (if t = 0 then 6 else 2) else (if t = 0 then 3 else 1) := fun l t ↦ by
    simp only [ptdfLineFlow_def, fBg, zero_sub, Fin.sum_univ_two, hptdf_val, netWithdrawal_def,
      xBase, witnessHubVec]
    fin_cases l <;> fin_cases t <;> norm_num
  have hflow_P : ∀ l t : Fin 2, ptdfLineFlow fBg H xPriced l t =
      if l = 0 then 4 else 2 := fun l t ↦ by
    simp only [ptdfLineFlow_def, fBg, zero_sub, Fin.sum_univ_two, hptdf_val, netWithdrawal_def,
      xPriced, witnessHubVec]
    fin_cases l <;> fin_cases t <;> norm_num
  have hcong_B : reportedLineCongestion fBg H fBar xBase = 3 := by
    rw [reportedLineCongestion_def]
    simp only [Fin.sum_univ_two, lineOverloadResidual_def, hflow_B, fBar,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcong_P : reportedLineCongestion fBg H fBar xPriced = 0 := by
    rw [reportedLineCongestion_def]
    simp only [Fin.sum_univ_two, lineOverloadResidual_def, hflow_P, fBar,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨witnessEnergyHub, fBg, fBar, Q, q, lam, D, F, xBase, xPriced, δBase, δPriced, hQ, hSA,
    hBase_feas, hPriced_feas, by linarith, hcong_P, by linarith⟩

end ConcreteFeederWitness

end Papers.arxiv_2607_03359
