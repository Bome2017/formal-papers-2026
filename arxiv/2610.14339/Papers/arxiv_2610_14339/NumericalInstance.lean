module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Novel
Kumar Dey, Afrooz Jalilzadeh, Erfan Yazdandoost Hamedani, Saif R. Kazi, and Anatoly Zlotnik, "A
Bilevel Market Equilibrium Model for Natural Gas Pipeline Network Operations: Convex Relaxations
and Single-level Reformulations", arXiv:2610.14339 (2026-10-09),
https://arxiv.org/abs/2610.14339. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, network formulations, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Papers.arxiv_2610_14339.GasNetwork

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Six-Node Experiment Parameters, Solver Formulations, and Stationarity Residuals

Formalizes the exact mathematical components of Section `\ref{sec:numer}` of
Dey–Jalilzadeh–Yazdandoost Hamedani–Kazi–Zlotnik (*A Bilevel Market Equilibrium Model for Natural
Gas Pipeline Network Operations: Convex Relaxations and Single-level Reformulations*,
`arXiv:2610.14339`):

1. **Table 1 consumer data and pressure normalization**: `sixNodeConsNode`, `sixNodeDemandCap`,
   `sixNodeBidPrice`, `sixNodeConsumerValue`, `sum_sixNodeDemandCap_eq` (`130` kg/s), and squared
   normalized pressures `normalizedSqPress` (`3 → 1`, `4 → 16/9`, `6 → 4`).
2. **Exact Gurobi signed-Weymouth reformulation**: equivalence between
   `∃ r ≥ 0, r^2 = f^2 ∧ Δ = ω f r` and `Δ = ω * IsothermalFlow.signedSq f`.
3. **Scholtes complementarity relaxation**: `IsScholtesFeasible t u Gval` with monotonicity in `t`
   and exact equivalence at `t = 0` to MPCC complementarity.
4. **Operating region & projected stationarity residual**: closedness and convexity of
   `operatingRegion` and `bidirOperatingRegion`, Euclidean projection `euclideanProj`,
   `projStationarityResidual` (`R_S = ‖y - Π_{Y_{op}}(y - s_y)‖_2`), and the variational
   characterization `projStationarityResidual_eq_zero_iff`.
5. **Relative difference and residual-excess metrics**: `relDiffPercent`, `relShortfallPercent`,
   and `residualExcess`.

Note: Empirical Python/Ipopt/Gurobi solver timings and output tables (Tables 2–3) and the external
figure parameters omitted from `root.tex` are outside the formal scope.

## Main declarations

- `GasMarket.sixNodeConsNode`, `GasMarket.sixNodeDemandCap`, `GasMarket.sixNodeBidPrice`,
  `GasMarket.sixNodeConsumerValue`, `GasMarket.sum_sixNodeDemandCap_eq`,
  `GasMarket.normalizedSqPress`, `GasMarket.normalizedSqPress_three`,
  `GasMarket.normalizedSqPress_four`, `GasMarket.normalizedSqPress_six`.
- `GasMarket.exists_nonneg_sq_eq_mul_iff_signedSq`.
- `GasMarket.IsScholtesFeasible`, `GasMarket.isScholtesFeasible_zero_iff`.
- `GasMarket.GasMarketNetwork.operatingRegion`,
  `GasMarket.GasMarketNetwork.bidirOperatingRegion`,
  `GasMarket.GasMarketNetwork.isClosed_operatingRegion`,
  `GasMarket.GasMarketNetwork.convex_operatingRegion`,
  `GasMarket.euclideanProj`, `GasMarket.projStationarityResidual`,
  `GasMarket.projStationarityResidual_eq_zero_iff`.
- `GasMarket.relDiffPercent`, `GasMarket.relDiffPercent_eq_zero_iff`,
  `GasMarket.relShortfallPercent`, `GasMarket.relShortfallPercent_eq_zero_iff`,
  `GasMarket.residualExcess`.

## Source correspondence (`root.tex`)

- Section 5, Table `\ref{tab:demand}`, and normalization (lines 482–505):
  `sixNodeConsNode` through `normalizedSqPress_six`.
- Section 5.1 (line 518): `exists_nonneg_sq_eq_mul_iff_signedSq`, `IsScholtesFeasible`,
  `isScholtesFeasible_zero_iff`.
- Section 5.2 (lines 522–531): `operatingRegion`, `bidirOperatingRegion`,
  `projStationarityResidual`, `projStationarityResidual_eq_zero_iff`, `relDiffPercent`,
  `relShortfallPercent`, `residualExcess`.

## Formalization Notes

None in this section.
-/

@[expose] public section

open Set PaperLib
open scoped BigOperators InnerProductSpace

namespace GasMarket

/-! ### 1. Table 1 Consumer Data and Pressure Normalization -/

section SixNodeParameters

/-- Zero-indexed node assignment `{2, 3, 4, 3, 4}` for the five consumers on the six-node
benchmark network. -/
def sixNodeConsNode : Fin 5 → Fin 6 := ![1, 2, 3, 2, 3]

/-- Consumer demand upper limits `\overline{d}_i` (kg/s) on the six-node benchmark network. -/
def sixNodeDemandCap : Fin 5 → ℝ := ![30, 40, 20, 30, 10]

/-- Consumer bid prices `b_i` on the six-node benchmark network. -/
def sixNodeBidPrice : Fin 5 → ℝ := ![3.0, 4.0, 5.0, 2.5, 3.0]

/-- Linear consumer demand utility `V_i(d_i) = b_i d_i` on the six-node benchmark network. -/
def sixNodeConsumerValue (i : Fin 5) (d : ℝ) : ℝ := sixNodeBidPrice i * d

theorem sixNodeConsumerValue_def (i : Fin 5) (d : ℝ) :
    sixNodeConsumerValue i d = sixNodeBidPrice i * d := rfl

/-- Total requested consumer demand across the five six-node benchmark consumers equals
`130` kg/s. -/
theorem sum_sixNodeDemandCap_eq : (∑ i : Fin 5, sixNodeDemandCap i) = 130 := by
  simp [sixNodeDemandCap, Fin.sum_univ_five]
  norm_num

/-- Squared-pressure normalization `Π = (p / 3)^2` relative to the `3` MPa base pressure. -/
noncomputable def normalizedSqPress (pMPa : ℝ) : ℝ := (pMPa / 3) ^ 2

theorem normalizedSqPress_def (pMPa : ℝ) : normalizedSqPress pMPa = (pMPa / 3) ^ 2 := rfl

/-- Lower pressure limit `3` MPa normalizes to `Π = 1`. -/
theorem normalizedSqPress_three : normalizedSqPress 3 = 1 := by
  norm_num [normalizedSqPress]

/-- Prescribed slack pressure `p_1 = 4` MPa normalizes to `Π_1 = 16 / 9`. -/
theorem normalizedSqPress_four : normalizedSqPress 4 = 16 / 9 := by
  norm_num [normalizedSqPress]

/-- Upper pressure limit `6` MPa normalizes to `Π = 4`. -/
theorem normalizedSqPress_six : normalizedSqPress 6 = 4 := by
  norm_num [normalizedSqPress]

/-- Six-node benchmark tariff parameter `θ = 0.05`. -/
def sixNodeTariffParam : ℝ := 0.05

/-- Six-node benchmark per-unit pipe flow tariff `c_T = 1`. -/
def sixNodeTariffRate : ℝ := 1

/-- Six-node benchmark surrogate compressor scaling `β_c = 1`. -/
def sixNodeSurrScale : ℝ := 1

/-- Six-node benchmark production upper bound `1000` kg/s. -/
def sixNodeProdCap : ℝ := 1000

end SixNodeParameters

/-! ### 2. Exact Signed-Weymouth MIP/SOC Reformulation and Scholtes Relaxation -/

section SolverFormulations

/-- Exact signed-Weymouth auxiliary reformulation: introducing `r ≥ 0` with `r^2 = f^2` and
`Δ = ω f r` is equivalent to the signed Weymouth relation `Δ = ω * (f * |f|)`. -/
theorem exists_nonneg_sq_eq_mul_iff_signedSq (ω f Δ : ℝ) :
    (∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = f ^ 2 ∧ Δ = ω * f * r) ↔
      Δ = ω * IsothermalFlow.signedSq f := by
  constructor
  · rintro ⟨r, hr0, hrsq, rfl⟩
    have hr_abs : r = |f| := by
      have hsq : r ^ 2 = |f| ^ 2 := by rw [hrsq, sq_abs]
      exact (sq_eq_sq₀ hr0 (abs_nonneg f)).1 hsq
    rw [hr_abs, IsothermalFlow.signedSq_def, mul_assoc]
  · intro h
    refine ⟨|f|, abs_nonneg f, sq_abs f, ?_⟩
    rw [h, IsothermalFlow.signedSq_def, mul_assoc]

/-- Scholtes complementarity relaxation `0 ≤ u_ℓ (-G_ℓ(y)) ≤ t` retaining primal (`G_ℓ(y) ≤ 0`)
and dual (`u_ℓ ≥ 0`) feasibility. -/
def IsScholtesFeasible {ι : Type*} (t : ℝ) (u Gval : ι → ℝ) : Prop :=
  ∀ ℓ : ι, Gval ℓ ≤ 0 ∧ 0 ≤ u ℓ ∧ 0 ≤ u ℓ * (-Gval ℓ) ∧ u ℓ * (-Gval ℓ) ≤ t

theorem isScholtesFeasible_def {ι : Type*} (t : ℝ) (u Gval : ι → ℝ) :
    IsScholtesFeasible t u Gval =
      (∀ ℓ : ι, Gval ℓ ≤ 0 ∧ 0 ≤ u ℓ ∧ 0 ≤ u ℓ * (-Gval ℓ) ∧ u ℓ * (-Gval ℓ) ≤ t) := rfl

@[simp, grind =] theorem isScholtesFeasible_iff {ι : Type*} (t : ℝ) (u Gval : ι → ℝ) :
    IsScholtesFeasible t u Gval ↔
      ∀ ℓ : ι, Gval ℓ ≤ 0 ∧ 0 ≤ u ℓ ∧ 0 ≤ u ℓ * (-Gval ℓ) ∧ u ℓ * (-Gval ℓ) ≤ t := Iff.rfl

/-- Monotonicity of Scholtes feasibility in the relaxation parameter `t`. -/
theorem IsScholtesFeasible.mono {ι : Type*} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {u Gval : ι → ℝ}
    (h : IsScholtesFeasible t₁ u Gval) : IsScholtesFeasible t₂ u Gval := fun ℓ ↦
  ⟨(h ℓ).1, (h ℓ).2.1, (h ℓ).2.2.1, (h ℓ).2.2.2.trans hle⟩

/-- At `t = 0`, Scholtes complementarity reduces identically to exact MPCC complementarity
`u_ℓ G_ℓ(y) = 0`. -/
theorem isScholtesFeasible_zero_iff {ι : Type*} (u Gval : ι → ℝ) :
    IsScholtesFeasible 0 u Gval ↔ ∀ ℓ : ι, Gval ℓ ≤ 0 ∧ 0 ≤ u ℓ ∧ u ℓ * Gval ℓ = 0 := by
  refine ⟨fun h ↦ fun ℓ ↦ ?_, fun h ↦ fun ℓ ↦ ?_⟩
  · rcases h ℓ with ⟨hG, hu, h0, hle⟩
    exact ⟨hG, hu, by linarith [show u ℓ * (-Gval ℓ) = -(u ℓ * Gval ℓ) by ring]⟩
  · rcases h ℓ with ⟨hG, hu, heq⟩
    have hneg : u ℓ * (-Gval ℓ) = 0 := by rw [mul_neg, heq, neg_zero]
    exact ⟨hG, hu, hneg.ge, hneg.le⟩

end SolverFormulations

/-! ### 3. Operating Region and Projected Stationarity Residual -/

section OperatingRegionAndProjection

variable {N G D P C : Type*}

/-- Fixed-direction convex operating region `𝕐_{op}`, imposing pipe and compressor flow bounds,
pressure bounds, affine compressor limits, and slack pressure. -/
def GasMarketNetwork.operatingRegion (net : GasMarketNetwork N G D P C) :
    Set (NetworkState P C N) :=
  {y | (∀ p : P, 0 ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
       (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
       (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n) ∧
       (∀ c : C, y.snd (net.compSrc c) ≤ y.snd (net.compDst c) ∧
         y.snd (net.compDst c) ≤ net.compRatioMax * y.snd (net.compSrc c)) ∧
       y.snd net.slackNode = net.slackSqPressure}

/-- Bidirectional operating region `𝕐_{op}^{ex}` for the exact network model
(`-f̄_p ≤ f_p ≤ f̄_p`). -/
def GasMarketNetwork.bidirOperatingRegion (net : GasMarketNetwork N G D P C) :
    Set (NetworkState P C N) :=
  {y | (∀ p : P, -(net.pipeCap p) ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p) ∧
       (∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c) ∧
       (∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n) ∧
       (∀ c : C, y.snd (net.compSrc c) ≤ y.snd (net.compDst c) ∧
         y.snd (net.compDst c) ≤ net.compRatioMax * y.snd (net.compSrc c)) ∧
       y.snd net.slackNode = net.slackSqPressure}

private lemma continuous_flow_coord (e : P ⊕ C) :
    Continuous (fun y : NetworkState P C N ↦ y.fst e) :=
  (PiLp.continuous_apply 2 _ e).comp (WithLp.continuous_fst 2 _ _)

private lemma continuous_press_coord (n : N) :
    Continuous (fun y : NetworkState P C N ↦ y.snd n) :=
  (PiLp.continuous_apply 2 _ n).comp (WithLp.continuous_snd 2 _ _)

private lemma isClosed_flow_box (a b : ℝ) (e : P ⊕ C) :
    IsClosed {y : NetworkState P C N | a ≤ y.fst e ∧ y.fst e ≤ b} :=
  (isClosed_le continuous_const (continuous_flow_coord e)).inter
    (isClosed_le (continuous_flow_coord e) continuous_const)

private lemma isClosed_press_box (a b : ℝ) (n : N) :
    IsClosed {y : NetworkState P C N | a ≤ y.snd n ∧ y.snd n ≤ b} :=
  (isClosed_le continuous_const (continuous_press_coord n)).inter
    (isClosed_le (continuous_press_coord n) continuous_const)

private lemma isClosed_comp_press_rel (net : GasMarketNetwork N G D P C) :
    IsClosed {y : NetworkState P C N |
      ∀ c : C, y.snd (net.compSrc c) ≤ y.snd (net.compDst c) ∧
        y.snd (net.compDst c) ≤ net.compRatioMax * y.snd (net.compSrc c)} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun c ↦
    (isClosed_le (continuous_press_coord (net.compSrc c))
      (continuous_press_coord (net.compDst c))).inter
      (isClosed_le (continuous_press_coord (net.compDst c)) ?_)
  exact continuous_const.mul (continuous_press_coord (net.compSrc c))

private lemma convex_interval {L U x₁ x₂ a b : ℝ} (h₁ : L ≤ x₁ ∧ x₁ ≤ U)
    (h₂ : L ≤ x₂ ∧ x₂ ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    L ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ U := by
  have hL : a * L + b * L = L := by linear_combination L * hab
  have hU : a * U + b * U = U := by linear_combination U * hab
  exact ⟨by nlinarith [h₁.1, h₂.1], by nlinarith [h₁.2, h₂.2]⟩

/-- `GasMarketNetwork.operatingRegion` is closed in `NetworkState P C N`. -/
theorem GasMarketNetwork.isClosed_operatingRegion (net : GasMarketNetwork N G D P C) :
    IsClosed net.operatingRegion := by
  have h1 : IsClosed {y : NetworkState P C N |
      ∀ p : P, 0 ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun p ↦ isClosed_flow_box 0 (net.pipeCap p) (Sum.inl p)
  have h2 : IsClosed {y : NetworkState P C N |
      ∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun c ↦ isClosed_flow_box 0 (net.compCap c) (Sum.inr c)
  have h3 : IsClosed {y : NetworkState P C N |
      ∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_press_box (net.sqPressMin n) (net.sqPressMax n) n
  have h4 := isClosed_comp_press_rel net
  have h5 : IsClosed {y : NetworkState P C N | y.snd net.slackNode = net.slackSqPressure} :=
    isClosed_eq (continuous_press_coord net.slackNode) continuous_const
  simpa [GasMarketNetwork.operatingRegion, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `GasMarketNetwork.operatingRegion` is convex in `NetworkState P C N`. -/
theorem GasMarketNetwork.convex_operatingRegion (net : GasMarketNetwork N G D P C) :
    Convex ℝ net.operatingRegion := by
  rintro y₁ ⟨hp₁, hc₁, hn₁, hcomp₁, hs₁⟩ y₂ ⟨hp₂, hc₂, hn₂, hcomp₂, hs₂⟩ a b ha hb hab
  have hf (e : P ⊕ C) : (a • y₁ + b • y₂).fst e = a * y₁.fst e + b * y₂.fst e := rfl
  have hp (n : N) : (a • y₁ + b • y₂).snd n = a * y₁.snd n + b * y₂.snd n := rfl
  refine ⟨fun p ↦ ?_, fun c ↦ ?_, fun n ↦ ?_, fun c ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hf]; exact convex_interval (hp₁ p) (hp₂ p) ha hb hab
  · rw [hf]; exact convex_interval (hc₁ c) (hc₂ c) ha hb hab
  · rw [hp]; exact convex_interval (hn₁ n) (hn₂ n) ha hb hab
  · rw [hp, hp]; nlinarith [(hcomp₁ c).1, (hcomp₂ c).1]
  · rw [hp, hp]; nlinarith [(hcomp₁ c).2, (hcomp₂ c).2]
  · rw [hp, hs₁, hs₂]; linear_combination net.slackSqPressure * hab

/-- `GasMarketNetwork.bidirOperatingRegion` is closed in `NetworkState P C N`. -/
theorem GasMarketNetwork.isClosed_bidirOperatingRegion (net : GasMarketNetwork N G D P C) :
    IsClosed net.bidirOperatingRegion := by
  have h1 : IsClosed {y : NetworkState P C N |
      ∀ p : P, -(net.pipeCap p) ≤ y.fst (Sum.inl p) ∧ y.fst (Sum.inl p) ≤ net.pipeCap p} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun p ↦ isClosed_flow_box (-(net.pipeCap p)) (net.pipeCap p) (Sum.inl p)
  have h2 : IsClosed {y : NetworkState P C N |
      ∀ c : C, 0 ≤ y.fst (Sum.inr c) ∧ y.fst (Sum.inr c) ≤ net.compCap c} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun c ↦ isClosed_flow_box 0 (net.compCap c) (Sum.inr c)
  have h3 : IsClosed {y : NetworkState P C N |
      ∀ n : N, net.sqPressMin n ≤ y.snd n ∧ y.snd n ≤ net.sqPressMax n} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_press_box (net.sqPressMin n) (net.sqPressMax n) n
  have h4 := isClosed_comp_press_rel net
  have h5 : IsClosed {y : NetworkState P C N | y.snd net.slackNode = net.slackSqPressure} :=
    isClosed_eq (continuous_press_coord net.slackNode) continuous_const
  simpa [GasMarketNetwork.bidirOperatingRegion, Set.ofPred_and] using
    h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `GasMarketNetwork.bidirOperatingRegion` is convex in `NetworkState P C N`. -/
theorem GasMarketNetwork.convex_bidirOperatingRegion (net : GasMarketNetwork N G D P C) :
    Convex ℝ net.bidirOperatingRegion := by
  rintro y₁ ⟨hp₁, hc₁, hn₁, hcomp₁, hs₁⟩ y₂ ⟨hp₂, hc₂, hn₂, hcomp₂, hs₂⟩ a b ha hb hab
  have hf (e : P ⊕ C) : (a • y₁ + b • y₂).fst e = a * y₁.fst e + b * y₂.fst e := rfl
  have hp (n : N) : (a • y₁ + b • y₂).snd n = a * y₁.snd n + b * y₂.snd n := rfl
  refine ⟨fun p ↦ ?_, fun c ↦ ?_, fun n ↦ ?_, fun c ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hf]; exact convex_interval (hp₁ p) (hp₂ p) ha hb hab
  · rw [hf]; exact convex_interval (hc₁ c) (hc₂ c) ha hb hab
  · rw [hp]; exact convex_interval (hn₁ n) (hn₂ n) ha hb hab
  · rw [hp, hp]; nlinarith [(hcomp₁ c).1, (hcomp₂ c).1]
  · rw [hp, hp]; nlinarith [(hcomp₁ c).2, (hcomp₂ c).2]
  · rw [hp, hs₁, hs₂]; linear_combination net.slackSqPressure * hab

section MetricProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean metric projection `Π_S(u)` onto a nonempty closed convex set `S` in a Hilbert
space `E`. -/
noncomputable def euclideanProj (S : Set E) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (u : E) : E :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv u)

/-- Membership of `euclideanProj S ... u` in `S`. -/
theorem euclideanProj_mem {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (u : E) : euclideanProj S hne hclosed hconv u ∈ S :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv u)).1

/-- Distance minimality of `euclideanProj S ... u`. -/
theorem norm_sub_euclideanProj_eq {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (u : E) :
    ‖u - euclideanProj S hne hclosed hconv u‖ = ⨅ w : S, ‖u - w‖ :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv u)).2

/-- Projected stationarity residual `R_S = ‖y - Π_S(y - s_y)‖_2` onto a nonempty closed convex
set `S`. -/
noncomputable def projStationarityResidual (S : Set E) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (y s_y : E) : ℝ :=
  ‖y - euclideanProj S hne hclosed hconv (y - s_y)‖

theorem projStationarityResidual_def (S : Set E) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (y s_y : E) :
    projStationarityResidual S hne hclosed hconv y s_y =
      ‖y - euclideanProj S hne hclosed hconv (y - s_y)‖ := rfl

/-- Nonnegativity of `projStationarityResidual`. -/
theorem projStationarityResidual_nonneg (S : Set E) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (y s_y : E) :
    0 ≤ projStationarityResidual S hne hclosed hconv y s_y := norm_nonneg _

/-- Exact variational characterization: the projected stationarity residual `R_S` vanishes if and
only if `y ∈ S` and `⟪s_y, w - y⟫ ≥ 0` for all `w ∈ S`. -/
theorem projStationarityResidual_eq_zero_iff (S : Set E) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (y s_y : E) :
    projStationarityResidual S hne hclosed hconv y s_y = 0 ↔
      y ∈ S ∧ ∀ w ∈ S, 0 ≤ ⟪s_y, w - y⟫_ℝ := by
  set p := euclideanProj S hne hclosed hconv (y - s_y)
  have hp_mem : p ∈ S := euclideanProj_mem hne hclosed hconv (y - s_y)
  have hp_min : ‖(y - s_y) - p‖ = ⨅ w : S, ‖(y - s_y) - w‖ :=
    norm_sub_euclideanProj_eq hne hclosed hconv (y - s_y)
  have hp_inner : ∀ w ∈ S, ⟪(y - s_y) - p, w - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hp_mem).1 hp_min
  constructor
  · intro hzero
    rw [projStationarityResidual_def, norm_eq_zero, sub_eq_zero] at hzero
    change y = p at hzero
    refine ⟨hzero ▸ hp_mem, fun w hw ↦ ?_⟩
    have h1 := hp_inner w hw
    rw [← hzero] at h1
    have hrew : (y - s_y) - y = -s_y := by abel
    rw [hrew, inner_neg_left] at h1
    linarith
  · rintro ⟨hy, hvi⟩
    have h1 : ⟪(y - s_y) - p, y - p⟫_ℝ ≤ 0 := hp_inner y hy
    have h2 : ⟪(y - s_y) - y, p - y⟫_ℝ ≤ 0 := by
      have hrew : (y - s_y) - y = -s_y := by abel
      rw [hrew, inner_neg_left]; linarith [hvi p hp_mem]
    have h2' : 0 ≤ ⟪(y - s_y) - y, y - p⟫_ℝ := by
      have hneg : p - y = -(y - p) := by abel
      rw [hneg, inner_neg_right] at h2; linarith
    have hid : ((y - s_y) - p) - ((y - s_y) - y) = y - p := by abel
    have hinner : ⟪y - p, y - p⟫_ℝ ≤ 0 := by
      have hsub : ⟪((y - s_y) - p) - ((y - s_y) - y), y - p⟫_ℝ ≤ 0 := by
        rw [inner_sub_left]; linarith
      rwa [hid] at hsub
    have hsq : ‖y - p‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hinner
    have h0 : ‖y - p‖ = 0 := by nlinarith [norm_nonneg (y - p)]
    exact h0

end MetricProjection

end OperatingRegionAndProjection

/-! ### 4. Relative Differences and Residual-Excess Metrics -/

section Metrics

/-- Percentage objective difference `100 (val - ref) / |ref|` relative to a reference value `ref`.
-/
noncomputable def relDiffPercent (val ref : ℝ) : ℝ := 100 * (val - ref) / |ref|

/-- Percentage demand shortfall `100 (ref - val) / ref` relative to a reference value `ref`. -/
noncomputable def relShortfallPercent (val ref : ℝ) : ℝ := 100 * (ref - val) / ref

/-- Residual excess `ΔR = max 0 (res - tol)` above tolerance `tol`. -/
def residualExcess (res tol : ℝ) : ℝ := max 0 (res - tol)

theorem relDiffPercent_def (val ref : ℝ) : relDiffPercent val ref = 100 * (val - ref) / |ref| := rfl

theorem relShortfallPercent_def (val ref : ℝ) :
    relShortfallPercent val ref = 100 * (ref - val) / ref := rfl

theorem residualExcess_def (res tol : ℝ) : residualExcess res tol = max 0 (res - tol) := rfl

/-- Percentage objective difference vanishes if and only if `val = ref` when `ref ≠ 0`. -/
theorem relDiffPercent_eq_zero_iff {val ref : ℝ} (href : ref ≠ 0) :
    relDiffPercent val ref = 0 ↔ val = ref := by
  have habs : |ref| ≠ 0 := abs_ne_zero.2 href
  rw [relDiffPercent_def, div_eq_zero_iff, or_iff_left habs, mul_eq_zero,
    or_iff_right (by norm_num : (100 : ℝ) ≠ 0), sub_eq_zero]

/-- Zero percentage objective difference when `val = ref` for any nonzero reference `ref ≠ 0`. -/
theorem relDiffPercent_self {ref : ℝ} (href : ref ≠ 0) : relDiffPercent ref ref = 0 :=
  (relDiffPercent_eq_zero_iff href).2 rfl

/-- Percentage shortfall vanishes if and only if `val = ref` when `ref ≠ 0`. -/
theorem relShortfallPercent_eq_zero_iff {val ref : ℝ} (href : ref ≠ 0) :
    relShortfallPercent val ref = 0 ↔ val = ref := by
  rw [relShortfallPercent_def, div_eq_zero_iff, or_iff_left href, mul_eq_zero,
    or_iff_right (by norm_num : (100 : ℝ) ≠ 0), sub_eq_zero, eq_comm]

/-- Zero percentage shortfall when `val = ref` for any nonzero reference `ref ≠ 0`. -/
theorem relShortfallPercent_self {ref : ℝ} (href : ref ≠ 0) :
    relShortfallPercent ref ref = 0 :=
  (relShortfallPercent_eq_zero_iff href).2 rfl

theorem residualExcess_nonneg (res tol : ℝ) : 0 ≤ residualExcess res tol := le_max_left _ _

@[simp, grind =] theorem residualExcess_eq_zero_iff (res tol : ℝ) :
    residualExcess res tol = 0 ↔ res ≤ tol := by
  rw [residualExcess_def, max_eq_left_iff, sub_nonpos]

end Metrics

end GasMarket
