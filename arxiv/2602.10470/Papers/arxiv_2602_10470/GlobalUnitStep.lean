module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, Stephen J. Wright,
   "Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions",
   arXiv:2602.10470, https://arxiv.org/abs/2602.10470v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10470.GlobalConvergence
public import Papers.arxiv_2602_10470.LocalConvergence

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Eventual Unit Step Size Acceptance for Algorithms 1 and 2

Global-to-local unit step size (`α_t = 1`) and superlinear convergence for Algorithm 1 (`alg:gdnm`,
`L972–1012`) and Algorithm 2 (`alg:newton2`, `L1318–1535`), with repaired `(F(x_t) - F^*)^{1+s}`.

## Main declarations
`IsAlg1Trace`, `isAlg1Trace_def`, `alg1_psi_ne_top`, `compositeObj_xtilde_le_of_subprobCandidate`,
`alg1_local_unit_step`, `alg1_eventually_unit_step_of_tendsto`,
`alg1_local_unit_step_of_ineqmono2`, `alg1_eventually_unit_step_of_tendsto_of_ineqmono2`,
`lemma_unit2`, `lemma_unit2_of_eq_delta`, `cor_unit3`.

## Source correspondence & formalization notes
`degeneratePN_new.tex` (`arXiv:2602.10470v1`, `CC BY 4.0`, Sec. 3):
`alg:gdnm` (`L972–1012`), `lemma:unit2`/`eq:super2` (`L1342–1505`), `cor:unit3` (`L1510–1535`).
Note: `eq:super2` (`L1353–1354`) prints `F(x_{t+1}) - F^*` on the RHS where `F(x_t) - F^*` is
derived in the proof (`L1468–1470`); `lemma_unit2` formalizes the repaired RHS.
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Asymptotics

section SharedHelpers

private lemma toNNReal_inv_pos {L : ℝ} (hL : 0 < L) : (0 : ℝ≥0) < Real.toNNReal L⁻¹ := by
  change (0 : ℝ) < _; simpa [Real.coe_toNNReal _ (inv_pos.mpr hL).le] using inv_pos.mpr hL
private lemma isBigO_of_eventually_le {u v : ℕ → ℝ} (C : ℝ) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
    (hle : ∀ᶠ t in atTop, u t ≤ C * v t) : u =O[atTop] v := Asymptotics.isBigO_iff.mpr
  ⟨C, hle.mono fun t ht ↦ by rwa [Real.norm_of_nonneg (hu t), Real.norm_of_nonneg (hv t)]⟩
private lemma isLittleO_of_nonneg {u v : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t)
    (h : ∀ c > 0, ∀ᶠ t in atTop, u t ≤ c * v t) : u =o[atTop] v :=
  Asymptotics.isLittleO_iff.mpr fun c hc ↦ (h c hc).mono fun t ht ↦ by
    rwa [Real.norm_of_nonneg (hu t), Real.norm_of_nonneg (hv t)]
private lemma eventually_le_of_isLittleO {u v : ℕ → ℝ} (hv : ∀ t, 0 ≤ v t)
    (ho : u =o[atTop] v) {c : ℝ} (hc : 0 < c) : ∀ᶠ t in atTop, u t ≤ c * v t :=
  (ho.bound hc).mono fun t ht ↦ (le_abs_self _).trans
    (by simpa [Real.norm_of_nonneg (hv t)] using ht)
private lemma rate_pair_of_eventually_zero {u : ℕ → ℝ} {s : ℝ} (hu : ∀ t, 0 ≤ u t) {t₀ : ℕ}
    (hz : ∀ t ≥ t₀, u (t + 1) = 0) : ((fun t ↦ u (t + 1)) =O[atTop] (fun t ↦ u t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo u 0 :=
  ⟨isBigO_of_eventually_le 0 (fun t ↦ hu (t + 1)) (fun t ↦ Real.rpow_nonneg (hu t) _)
    (eventually_atTop.mpr ⟨t₀, fun t ht ↦ by rw [hz t ht, zero_mul]⟩), fun _ _ ↦
    eventually_atTop.mpr ⟨t₀, fun t ht ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu (t + 1)), hz t ht]; positivity [hu t]⟩⟩
private lemma tendsto_mul_rpow_zero {u : ℕ → ℝ} (hu_nn : ∀ t, 0 ≤ u t) {C α : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hα : 0 < α) : Tendsto (fun t ↦ C * u t ^ α) atTop (𝓝 0) := by
  simpa using ((Metric.tendsto_atTop.mpr fun ε hε ↦ (Metric.tendsto_atTop.mp hu (ε ^ (1 / α))
    (by positivity)).imp fun N hN t ht ↦ by
    have hlt := hN t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn t)] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hu_nn t) α)]
    exact (Real.rpow_lt_rpow (hu_nn t) hlt hα).trans_eq
      (by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hα.ne', Real.rpow_one])) :
    Tendsto (fun t ↦ u t ^ α) atTop (𝓝 0)).const_mul C
private lemma eventually_le_mul_rpow_of_rpow {u v : ℕ → ℝ} {C e₁ e₂ c₀ : ℝ}
    (hv_nn : ∀ t, 0 ≤ v t) (hv_lim : Tendsto v atTop (𝓝 0)) (he : e₂ < e₁) (he2 : 0 < e₂)
    (hc₀ : 0 < c₀) (hle : ∀ᶠ t in atTop, u t ≤ C * v t ^ e₁) :
    ∀ᶠ t in atTop, u t ≤ c₀ * v t ^ e₂ := by
  filter_upwards [hle, (tendsto_mul_rpow_zero hv_nn (C := C) hv_lim (sub_pos.mpr he)).eventually
    (Iic_mem_nhds hc₀)] with t ht hct
  refine (ht.trans_eq ?_).trans (mul_le_mul_of_nonneg_right hct (Real.rpow_nonneg (hv_nn t) e₂))
  rw [mul_assoc, ← Real.rpow_add' (hv_nn t) (by linarith : e₁ - e₂ + e₂ ≠ 0), sub_add_cancel]
private lemma rate_pair_of_rpow {u : ℕ → ℝ} {C s : ℝ} (hu : ∀ t, 0 ≤ u t)
    (hlim : Tendsto u atTop (𝓝 0)) (hs : 0 < s)
    (hstep : ∀ᶠ t in atTop, u (t + 1) ≤ C * u t ^ (1 + s)) :
    ((fun t ↦ u (t + 1)) =O[atTop] (fun t ↦ u t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo u 0 :=
  ⟨isBigO_of_eventually_le C (fun t ↦ hu (t + 1)) (fun t ↦ Real.rpow_nonneg (hu t) _) hstep,
   Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul (ε := fun t ↦ C * u t ^ s)
     (tendsto_mul_rpow_zero hu hlim hs) (hstep.mono fun t ht ↦ by
       simpa [Real.dist_eq, abs_of_nonneg (hu _)] using ht.trans_eq
         (by rw [Real.rpow_add' (hu t) (by linarith : (1 : ℝ) + s ≠ 0), Real.rpow_one]; ring))⟩
private lemma convergesQSuperlinearlyTo_of_shift {u : ℕ → ℝ} {t₀ : ℕ}
    (hu : Optimization.ConvergesQSuperlinearlyTo (fun k ↦ u (t₀ + k)) 0) :
    Optimization.ConvergesQSuperlinearlyTo u 0 := fun r hr ↦ by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hu r hr)
  exact eventually_atTop.mpr ⟨t₀ + K, fun t ht ↦ by
    simpa [show t₀ + (t - t₀) = t by omega, show t₀ + (t - t₀ + 1) = t + 1 by omega]
      using hK (t - t₀) (by omega)⟩
private lemma isBigO_of_shift {u v : ℕ → ℝ} {t₀ : ℕ}
    (h : (fun k ↦ u (t₀ + k)) =O[atTop] (fun k ↦ v (t₀ + k))) : u =O[atTop] v :=
  let ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h; let ⟨K, hK⟩ := eventually_atTop.mp hC
  Asymptotics.isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨t₀ + K, fun t ht ↦ by
    simpa [show t₀ + (t - t₀) = t by omega] using hK (t - t₀) (by omega)⟩⟩
private lemma exists_pos_le_mul_rpow_lt {B C α ε : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hα : 0 < α)
    (hε : 0 < ε) : ∃ δ ∈ Set.Ioc 0 ε, ∀ r : ℝ, 0 ≤ r → r ≤ δ → C * r ^ α < B := by
  let δ₀ : ℝ := (B / (2 * (C + 1))) ^ (1 / α)
  refine ⟨min ε δ₀, ⟨lt_min hε (by positivity), min_le_left _ _⟩, fun r hr0 hrδ ↦ ?_⟩
  have h0 : δ₀ ^ α = B / (2 * (C + 1)) := by
    rw [← Real.rpow_mul (div_pos hB (by linarith)).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have h1 := mul_le_mul (by linarith : C ≤ C + 1) ((Real.rpow_le_rpow hr0
    (hrδ.trans (min_le_right _ _)) hα.le).trans_eq h0) (Real.rpow_nonneg hr0 _) (by linarith)
  have h2 : (C + 1) * (B / (2 * (C + 1))) = B / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  linarith [half_lt_self hB]
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma tendsto_infDist_zero_of_fbResNorm {g : H → H} {B : H → Set H} {κ ε q : ℝ}
    {x : ℕ → H} (heb : HasHolderErrorBound g B κ ε q)
    (hr : Tendsto (fun t ↦ fbResNorm g B (x t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ Metric.infDist (x t) (solSet g B)) atTop (𝓝 0) :=
  let ⟨_, hε, hq, heb_bd⟩ := (hasHolderErrorBound_iff).mp heb
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_mul_rpow_zero
    (fun _ ↦ fbResNorm_nonneg _ _ _) (C := κ) hr hq) (Eventually.of_forall fun _ ↦
    Metric.infDist_nonneg) ((hr.eventually (Iic_mem_nhds hε)).mono fun t ht ↦ heb_bd (x t) ht)
private lemma alg2BacktrackExp_eq_zero {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L β γ δ : ℝ}
    {xt xtilde : H} (hm0 : TauCeti.compositeObj f ψ (TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹)
      xtilde) ≤ TauCeti.compositeObj f ψ xt - γ * ‖xtilde - xt‖ ^ (2 + δ)) :
    alg2BacktrackExp f g ψ L β γ δ xt (xtilde - xt) = 0 := by
  have hm : ∃ m : ℕ, TauCeti.compositeObj f ψ (TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹)
    (xt + β ^ m • (xtilde - xt))) ≤ TauCeti.compositeObj f ψ xt - γ * (β ^ m) ^ 2 *
    ‖xtilde - xt‖ ^ (2 + δ) := ⟨0, by simpa using hm0⟩
  rw [alg2BacktrackExp_def, dite_eq_left hm, (Nat.find_eq_zero hm).mpr (by simpa using hm0)]
section
variable [CompleteSpace H] {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
  (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous ψ)
include hψ hconv hlsc
private lemma fbResNorm_proxGradStep_le (hf_lip : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (y : H) : let B := TauCeti.subdifferential (innerₗ H) ψ
    fbResNorm g B (TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y) ≤
      (1 + (2 + L) * max 1 L / L) * fbResNorm g B y := by
  intro B; set xbar := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y
  let R := MonotoneOperator.resolvent B 1
  have hB := MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
  have h1 : ‖R (xbar - g xbar) - R (y - g y)‖ ≤ ‖(xbar - y) - (g xbar - g y)‖ := by
    simpa [dist_eq_norm, show xbar - g xbar - (y - g y) = (xbar - y) - (g xbar - g y) by abel]
      using (lipschitzWith_one_resolvent hB).dist_le_mul (xbar - g xbar) (y - g y)
  have hd : ‖fbStep g B xbar - fbStep g B y‖ ≤ (2 + L) * ‖xbar - y‖ := by
    rw [fbStep_def, fbStep_def, show xbar - R (xbar - g xbar) - (y - R (y - g y)) =
      (xbar - y) - (R (xbar - g xbar) - R (y - g y)) by abel]
    linarith [norm_sub_le (xbar - y) (g xbar - g y), hf_lip.lipschitz xbar y,
      norm_sub_le (xbar - y) (R (xbar - g xbar) - R (y - g y))]
  have hns := norm_sub_norm_le (fbStep g B xbar) (fbStep g B y)
  rw [← fbResNorm_def, ← fbResNorm_def] at hns
  have hxy : ‖xbar - y‖ ≤ (max 1 L / L) * fbResNorm g B y := by
    rw [TauCeti.norm_proxGradStep_sub_eq g ψ (toNNReal_inv_pos hL) y, Real.coe_toNNReal _
      (inv_pos.mpr hL).le, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_gradMapping_le_max_mul_fbResNorm hψ hconv hlsc g hL y)
      (inv_pos.mpr hL).le
  linarith [mul_le_mul_of_nonneg_left hxy (by linarith [hf_lip.nonneg] : 0 ≤ 2 + L), show (1 +
    (2 + L) * max 1 L / L) * fbResNorm g B y = fbResNorm g B y + (2 + L) * (max 1 L / L *
    fbResNorm g B y) by ring]
section
variable (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
include hf_conv hf_lip
private lemma compositeObj_proxGradStep_sub_le_max_mul (hL : 0 < L) {xBar : H}
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ)) (y : H) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    TauCeti.compositeObj f ψ (TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y) -
      TauCeti.compositeObj f ψ xBar ≤
      max 1 L * fbResNorm g B y * Metric.infDist y (solSet g B) := by
  intro B; linarith [compositeObj_proxGradStep_sub_le_norm_gradMapping_mul_infDist hψ hconv hlsc
    hf_conv hf_lip hL hxBar y, mul_le_mul_of_nonneg_right (norm_gradMapping_le_max_mul_fbResNorm
      hψ hconv hlsc g hL y) (Metric.infDist_nonneg (x := y) (s := solSet g B)),
    (by positivity : 0 ≤ 1 / (2 * L) * ‖TauCeti.gradMapping g ψ (Real.toNNReal L⁻¹) y‖ ^ 2)]
private lemma compositeObj_bddBelow_of_mem_solSet {xBar : H}
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ)) :
    ∃ Fbar : ℝ, ∀ z : H, ψ z ≠ ⊤ → Fbar ≤ TauCeti.compositeObj f ψ z :=
  ⟨TauCeti.compositeObj f ψ xBar, fun _ hz ↦ sub_nonneg.mp
    (compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxBar hz)⟩
end
end
end

end SharedHelpers

section Algorithm1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Full iterate sequence specification of Algorithm 1 (`alg:gdnm`, `L972–1005`), using `θ = 1`
in `eq:B`, the stopping rule `eq:stop`, and the nonmonotone unit-step acceptance test in Line 5. -/
def IsAlg1Trace (f : H → ℝ) (g : H → H) (H2 : H → H →L[ℝ] H) (ψ : H → EReal)
    (β γ σ ν ρ c C_J Cbar : ℝ) (x xtilde : ℕ → H) (J : ℕ → H →L[ℝ] H) (α η : ℕ → ℝ) : Prop :=
  let B := TauCeti.subdifferential (innerₗ H) ψ
  β ∈ Ioo 0 1 ∧ γ ∈ Ioo 0 1 ∧ σ ∈ Ioo 0 1 ∧ ν ∈ Ico 0 1 ∧ 0 < ρ ∧ 0 < c ∧ 0 ≤ C_J ∧
  TauCeti.compositeObj f ψ (x 0) < Cbar ∧ ψ (x 0) ≠ ⊤ ∧ η 0 = fbResNorm g B (x 0) ∧
  ∀ t : ℕ, let ptilde := xtilde t - x t; let μt := c * fbResNorm g B (x t) ^ ρ
    IsSubprobCandidate g ψ H2 c ρ 1 C_J ν (x t) (xtilde t) (J t) ∧
    (0 < t ∧ fbResNorm g B (xtilde t) ≤ σ * η t ∧ TauCeti.compositeObj f ψ (xtilde t) ≤ Cbar →
      α t = 1 ∧ η (t + 1) = fbResNorm g B (xtilde t) ∧ x (t + 1) = xtilde t) ∧
    (¬ (0 < t ∧ fbResNorm g B (xtilde t) ≤ σ * η t ∧ TauCeti.compositeObj f ψ (xtilde t) ≤ Cbar) →
      α t = β ^ alg1BacktrackExp f ψ β γ μt (x t) ptilde ∧ η (t + 1) = η t ∧
        x (t + 1) = x t + α t • ptilde)

/-- Definitional unfolding of `IsAlg1Trace`. -/
theorem isAlg1Trace_def (f : H → ℝ) (g : H → H) (H2 : H → H →L[ℝ] H) (ψ : H → EReal)
    (β γ σ ν ρ c C_J Cbar : ℝ) (x xtilde : ℕ → H) (J : ℕ → H →L[ℝ] H) (α η : ℕ → ℝ) :
    IsAlg1Trace f g H2 ψ β γ σ ν ρ c C_J Cbar x xtilde J α η =
      (let B := TauCeti.subdifferential (innerₗ H) ψ
      β ∈ Ioo 0 1 ∧ γ ∈ Ioo 0 1 ∧ σ ∈ Ioo 0 1 ∧ ν ∈ Ico 0 1 ∧ 0 < ρ ∧ 0 < c ∧ 0 ≤ C_J ∧
      TauCeti.compositeObj f ψ (x 0) < Cbar ∧ ψ (x 0) ≠ ⊤ ∧ η 0 = fbResNorm g B (x 0) ∧
      ∀ t : ℕ, let ptilde := xtilde t - x t; let μt := c * fbResNorm g B (x t) ^ ρ
        IsSubprobCandidate g ψ H2 c ρ 1 C_J ν (x t) (xtilde t) (J t) ∧
        (0 < t ∧ fbResNorm g B (xtilde t) ≤ σ * η t ∧
            TauCeti.compositeObj f ψ (xtilde t) ≤ Cbar →
          α t = 1 ∧ η (t + 1) = fbResNorm g B (xtilde t) ∧ x (t + 1) = xtilde t) ∧
        (¬ (0 < t ∧ fbResNorm g B (xtilde t) ≤ σ * η t ∧
            TauCeti.compositeObj f ψ (xtilde t) ≤ Cbar) →
          α t = β ^ alg1BacktrackExp f ψ β γ μt (x t) ptilde ∧ η (t + 1) = η t ∧
            x (t + 1) = x t + α t • ptilde)) := by rfl

/-- Every iterate `x t` of Algorithm 1 remains in the effective domain `dom ψ`. -/
theorem alg1_psi_ne_top {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {β γ σ ν ρ c C_J Cbar : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α η : ℕ → ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (htrace : IsAlg1Trace f g H2 ψ β γ σ ν ρ c C_J Cbar x xtilde J α η) :
    ∀ t : ℕ, ψ (x t) ≠ ⊤ := by
  rw [isAlg1Trace_def] at htrace; rcases htrace with ⟨hβ, _, _, _, _, _, _, _, hx0, _, hstep⟩
  refine Nat.rec hx0 fun t ih ↦ ?_
  have hxt := psi_xtilde_ne_top_of_subprobCandidate hψ ih (hstep t).1
  by_cases h5 : 0 < t ∧ fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (xtilde t) ≤ σ * η t ∧
      TauCeti.compositeObj f ψ (xtilde t) ≤ Cbar
  · exact ((hstep t).2.1 h5).2.2 ▸ hxt
  · obtain ⟨hα, _, hx⟩ := (hstep t).2.2 h5
    rw [hx, show x t + α t • (xtilde t - x t) = (1 - α t) • x t + α t • xtilde t by module]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (TauCeti.le_coe_of_convex_epigraph hconv ih hxt
      (sub_nonneg.mpr (hα ▸ pow_le_one₀ hβ.1.le hβ.2.le)) (hα ▸ pow_nonneg hβ.1.le _)
      (sub_add_cancel 1 (α t)))

/-- Single-step candidate objective bound under `eq:stop`: `F(xtilde) ≤ F(xt) + (L/2) ‖p̃‖^2`. -/
theorem compositeObj_xtilde_le_of_subprobCandidate {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {ψ : H → EReal} {L c ρ θ C_J ν : ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hc : 0 ≤ c) {xt xtilde : H} {Jt : H →L[ℝ] H}
    (hxt : ψ xt ≠ ⊤) (hcand : IsSubprobCandidate g ψ H2 c ρ θ C_J ν xt xtilde Jt) :
    TauCeti.compositeObj f ψ xtilde ≤
      TauCeti.compositeObj f ψ xt + (L / 2) * ‖xtilde - xt‖ ^ 2 := by
  rw [isSubprobCandidate_def] at hcand; let B := TauCeti.subdifferential (innerₗ H) ψ
  let Ht : H →L[ℝ] H := (c * fbResNorm g B xt ^ ρ) • ContinuousLinearMap.id ℝ H + Jt
  have hsub := (inner_add_psi_sub_le_of_subprobQuad (hψ.ne_bot xtilde) (hψ.ne_bot xt) hxt
    hcand.2.2.2.1).2
  have hHt_nn : 0 ≤ ⟪Ht (xtilde - xt), xtilde - xt⟫_ℝ := by
    simp only [Ht, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact add_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (fbResNorm_nonneg g B xt) ρ))
      (sq_nonneg _)) (by simpa [real_inner_comm] using hcand.2.1 (xtilde - xt))
  have := hf_lip.apply_le_add_inner_add_div_norm_sq xt xtilde
  simp only [TauCeti.compositeObj_def]; linarith

section Complete

variable [CompleteSpace H]

/-- Local unit step size acceptance and `thm:supermono` Q-superlinear convergence for Algorithm 1
(`alg:gdnm`, `L1007`). -/
theorem alg1_local_unit_step {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ σ ν ρ c C_J Cbar κ ε q p ζ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H}
    {α η : ℕ → ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hS : (solSet g (TauCeti.subdifferential (innerₗ H) ψ)).Nonempty)
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q)
    (hDA : HasHolderDerivOn p ζ g H2 {z | fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) z ≤ ε})
    (htrace : IsAlg1Trace f g H2 ψ β γ σ ν ρ c C_J Cbar x xtilde J α η) (hρ1 : ρ ≤ 1)
    (hstop : ∀ t, fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t) = 0 → xtilde t = x t)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1)
    {gap : ℝ} (hgap : 0 < gap) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    let r := fun z ↦ fbResNorm g B z; let d := fun z ↦ Metric.infDist z (solSet g B)
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∀ {t₀ : ℕ}, 0 < t₀ → r (x t₀) ≤ min ε₁ (η t₀) →
      TauCeti.compositeObj f ψ (x t₀) ≤ Cbar - gap →
      (∀ t ≥ t₀, α t = 1 ∧ η (t + 1) = r (x (t + 1)) ∧ x (t + 1) = xtilde t ∧
        r (x (t + 1)) ≤ σ * r (x t)) ∧
      Tendsto (fun t ↦ r (x t)) atTop (𝓝 0) ∧ Tendsto (fun t ↦ d (x t)) atTop (𝓝 0) ∧
      ((fun t ↦ r (x (t + 1))) =O[atTop] (fun t ↦ r (x t) ^ (1 + s))) ∧
      ((fun t ↦ d (x (t + 1))) =O[atTop] (fun t ↦ d (x t) ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ r (x t)) 0 ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ d (x t)) 0 ∧
      ∃ xStar ∈ solSet g B, Tendsto x atTop (𝓝 xStar) := by
  intro B r d s; have htr := htrace; rw [isAlg1Trace_def] at htr
  rcases htr with ⟨_, _, hσ, hν, hρ, hc, hCJ, _, _, _, hstep⟩
  have hB := MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
  have hlip : ∀ z₁ ∈ {z : H | r z ≤ ε}, ∀ z₂ ∈ {z : H | r z ≤ ε},
      ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖ := fun z₁ _ z₂ _ ↦ hf_lip.lipschitz z₁ z₂
  obtain ⟨hs_pos, ε_one, hε_one, _, _, C_r, hC_r, _, _, hone⟩ := oneStep_superlinear_holder
    hf_lip.continuous_grad hB hS heb hf_lip.nonneg hlip hDA hc hρ.le hρ1 hCJ hν.1 hIneq
  obtain ⟨_, ε_sup, hε_sup, _, _, _, _, hsup⟩ := thm_supermono hf_lip.continuous_grad hB hS heb
    hf_lip.nonneg hlip hDA hc hρ.le hρ1 hCJ hν.1 hIneq
  obtain ⟨ε_iter, hε_iter, hiter⟩ := thm_iterate hf_lip.continuous_grad hB hS heb hf_lip.nonneg
    hlip hDA hc hρ.le hρ1 hCJ hν.1 (Or.inl hIneq)
  obtain ⟨hτ_pos, ε_trap, hε_trap, C_step, hC_step, htrap⟩ := ball_trap_holder_pos
    hf_lip.continuous_grad hB hS heb hf_lip.nonneg hlip hDA hc hρ.le hρ1 hCJ hν.1 hIneq.2.2
  set τ : ℝ := min q (min ((1 + p) * q - ρ) (min 1 (1 + ρ)))
  obtain ⟨ε_σ, hε_σ, hσ_lt⟩ := exists_pos_le_mul_rpow_lt hσ.1 hC_r hs_pos
    (lt_min hε_trap.1 (lt_min hε_one.1 (lt_min hε_sup.1 hε_iter.1)))
  let u : ℝ := σ ^ (2 * τ); have hu_pos : 0 < u := Real.rpow_pos_of_pos hσ.1 _
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (Real.rpow_lt_one hσ.1.le hσ.2 (mul_pos two_pos hτ_pos))
  obtain ⟨ε₁, hε₁, hε₁_lt⟩ := exists_pos_le_mul_rpow_lt hgap
    (by positivity [hf_lip.nonneg] : 0 ≤ (L / 2) * C_step ^ 2 / (1 - u))
    (mul_pos two_pos hτ_pos) hε_σ.1
  have hε₁_m := hε₁.2.trans hε_σ.2; simp only [le_min_iff] at hε₁_m
  rcases hε₁_m with ⟨hε₁_trap, hε₁_one, hε₁_sup, hε₁_iter⟩
  refine ⟨hs_pos, ε₁, ⟨hε₁.1, hε₁_trap.trans hε_trap.2⟩, fun {t₀} ht₀ hrt₀ hFt₀ ↦ ?_⟩
  let inv : ℕ → Prop := fun k ↦ r (x (t₀ + k)) ≤ σ ^ k * r (x t₀) ∧ r (x (t₀ + k)) ≤ η (t₀ + k) ∧
    TauCeti.compositeObj f ψ (x (t₀ + k)) ≤
      Cbar - gap + (L / 2) * C_step ^ 2 * ε₁ ^ (2 * τ) * ∑ j ∈ Finset.range k, u ^ j
  have hstep_inv : ∀ k : ℕ, inv k → α (t₀ + k) = 1 ∧ η (t₀ + k + 1) = r (x (t₀ + k + 1)) ∧
      x (t₀ + k + 1) = xtilde (t₀ + k) ∧ r (x (t₀ + k + 1)) ≤ σ * r (x (t₀ + k)) ∧ inv (k + 1) := by
    rintro k ⟨hr_k, hr_η, _⟩
    have hrk_eps1 : r (x (t₀ + k)) ≤ ε₁ := hr_k.trans ((mul_le_of_le_one_left
      (fbResNorm_nonneg _ _ _) (pow_le_one₀ hσ.1.le hσ.2.le)).trans (hrt₀.trans (min_le_left _ _)))
    have hcand := (hstep (t₀ + k)).1; rw [isSubprobCandidate_def] at hcand
    have hstop_in := hcand.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1)
    have hr_xt := (hone (hstop (t₀ + k)) (hrk_eps1.trans hε₁_one) hcand.2.1 hcand.2.2.1
      hstop_in).2.2.1
    rw [add_comm 1 s, Real.rpow_add' (fbResNorm_nonneg _ _ _) (by linarith), Real.rpow_one,
      ← mul_assoc] at hr_xt
    have hr_contr : r (xtilde (t₀ + k)) ≤ σ * r (x (t₀ + k)) := hr_xt.trans
      (mul_le_mul_of_nonneg_right (hσ_lt _ (fbResNorm_nonneg _ _ _) (hrk_eps1.trans hε₁.2)).le
        (fbResNorm_nonneg _ _ _))
    have hstep_norm : ‖xtilde (t₀ + k) - x (t₀ + k)‖ ≤ C_step * r (x (t₀ + k)) ^ τ := by
      rcases eq_or_lt_of_le (fbResNorm_nonneg g B (x (t₀ + k))) with h0 | hpos
      · rw [hstop (t₀ + k) h0.symm, sub_self, norm_zero]; positivity [hC_step]
      · obtain ⟨_, _, _, _, _, _, hsn⟩ :=
          htrap hpos (hrk_eps1.trans hε₁_trap) hcand.2.1 hcand.2.2.1 hstop_in; exact hsn
    have hstep_sq : ‖xtilde (t₀ + k) - x (t₀ + k)‖ ^ 2 ≤ C_step ^ 2 * ε₁ ^ (2 * τ) * u ^ k := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hstep_norm.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (fbResNorm_nonneg _ _ _) (hr_k.trans (mul_le_mul_of_nonneg_left
          (hrt₀.trans (min_le_left _ _)) (pow_nonneg hσ.1.le k))) hτ_pos.le) hC_step)) 2).trans_eq
        ?_
      rw [mul_pow, Real.mul_rpow (pow_nonneg hσ.1.le k) hε₁.1.le, mul_pow, show ((σ ^ k) ^ τ) ^ 2 =
        u ^ k by simp only [u, ← Real.rpow_natCast, ← Real.rpow_mul hσ.1.le]; congr 1; ring,
        show (ε₁ ^ τ) ^ 2 = ε₁ ^ (2 * τ) by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε₁.1.le, mul_comm, Nat.cast_ofNat]]; ring
    have hF_xt : TauCeti.compositeObj f ψ (xtilde (t₀ + k)) ≤ Cbar - gap +
        (L / 2) * C_step ^ 2 * ε₁ ^ (2 * τ) * ∑ j ∈ Finset.range (k + 1), u ^ j := by
      rw [Finset.sum_range_succ]; linarith [compositeObj_xtilde_le_of_subprobCandidate hψ hf_lip
        hc.le (alg1_psi_ne_top hψ hconv htrace (t₀ + k)) (hstep (t₀ + k)).1,
        mul_le_mul_of_nonneg_left hstep_sq (div_nonneg hf_lip.nonneg two_pos.le)]
    have hF_bar : TauCeti.compositeObj f ψ (xtilde (t₀ + k)) ≤ Cbar := by
      have hgeom : ∑ j ∈ Finset.range (k + 1), u ^ j ≤ (1 - u)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1u_pos]; linarith [geom_sum_mul u (k + 1),
          pow_nonneg hu_pos.le (k + 1)]
      linarith [hε₁_lt ε₁ hε₁.1.le le_rfl, mul_le_mul_of_nonneg_left hgeom (mul_nonneg
        (mul_nonneg (div_nonneg hf_lip.nonneg two_pos.le) (sq_nonneg C_step))
        (Real.rpow_nonneg hε₁.1.le (2 * τ))), show (L / 2) * C_step ^ 2 * ε₁ ^ (2 * τ) *
        (1 - u)⁻¹ = ((L / 2) * C_step ^ 2 / (1 - u)) * ε₁ ^ (2 * τ) by ring]
    obtain ⟨hα, hη, hx⟩ := (hstep (t₀ + k)).2.1
      ⟨by omega, hr_contr.trans (mul_le_mul_of_nonneg_left hr_η hσ.1.le), hF_bar⟩
    refine ⟨hα, by rw [hη, hx], hx, by rw [hx]; exact hr_contr, ?_,
      by rw [← Nat.add_assoc, hη, hx], by rw [← Nat.add_assoc, hx]; exact hF_xt⟩
    rw [← Nat.add_assoc, hx]; exact (hr_contr.trans
      (mul_le_mul_of_nonneg_left hr_k hσ.1.le)).trans_eq (by rw [pow_succ', mul_assoc])
  have hall : ∀ k : ℕ, inv k := Nat.rec ⟨by simp, hrt₀.trans (min_le_right _ _),
    by simpa using hFt₀⟩ fun k hk ↦ (hstep_inv k hk).2.2.2.2
  have hunit : ∀ t ≥ t₀, α t = 1 ∧ η (t + 1) = r (x (t + 1)) ∧ x (t + 1) = xtilde t ∧
      r (x (t + 1)) ≤ σ * r (x t) := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨h1, h2, h3, h4, _⟩ := hstep_inv k (hall k); exact ⟨h1, h2, h3, h4⟩
  have hseq_y : IsInexactFBSeq g H2 B c ρ 1 C_J ν (fun k ↦ x (t₀ + k)) (fun k ↦ J (t₀ + k)) := by
    rw [isInexactFBSeq_def]; refine ⟨hc, hρ.le, hρ1, hCJ, hν.1, fun k ↦ ?_⟩
    have hk := (hstep (t₀ + k)).1; rw [isSubprobCandidate_def] at hk
    rw [← Nat.add_assoc, (hunit (t₀ + k) (by omega)).2.2.1]
    exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1)⟩
  have hstop_y : ∀ k, fbResNorm g B (x (t₀ + k)) = 0 → x (t₀ + (k + 1)) = x (t₀ + k) :=
    fun k hk ↦ by rw [← Nat.add_assoc, (hunit (t₀ + k) (by omega)).2.2.1, hstop (t₀ + k) hk]
  obtain ⟨_, _, hr_lim_y, hd_lim_y, _, _, hr_O_y, hd_O_y, hr_q_y, hd_q_y⟩ := hsup hseq_y hstop_y
    (by simpa using (hrt₀.trans (min_le_left _ _)).trans hε₁_sup)
  obtain ⟨xStar, hxStar, hlim_y⟩ := hiter hseq_y hstop_y
    (by simpa using (hrt₀.trans (min_le_left _ _)).trans hε₁_iter)
  have h1s : min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) = 1 + s :=
    (by dsimp [s]; ring)
  refine ⟨hunit, (tendsto_add_atTop_iff_nat t₀).mp (by simpa [Nat.add_comm] using hr_lim_y),
    (tendsto_add_atTop_iff_nat t₀).mp (by simpa [Nat.add_comm] using hd_lim_y),
    isBigO_of_shift (t₀ := t₀) (by simpa [Nat.add_assoc, h1s] using hr_O_y),
    isBigO_of_shift (t₀ := t₀) (by simpa [Nat.add_assoc, h1s] using hd_O_y),
    convergesQSuperlinearlyTo_of_shift hr_q_y, convergesQSuperlinearlyTo_of_shift hd_q_y,
    xStar, hxStar, (tendsto_add_atTop_iff_nat t₀).mp (by simpa [Nat.add_comm] using hlim_y)⟩

/-- Global-limit eventual unit-step acceptance and `thm:supermono` Q-superlinear convergence for
Algorithm 1 (`alg:gdnm`, `L1007`). -/
theorem alg1_eventually_unit_step_of_tendsto {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {ψ : H → EReal} {L β γ σ ν ρ c C_J Cbar κ ε q p ζ : ℝ} {x xtilde : ℕ → H}
    {J : ℕ → H →L[ℝ] H} {α η : ℕ → ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hS : (solSet g (TauCeti.subdifferential (innerₗ H) ψ)).Nonempty)
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q)
    (hDA : HasHolderDerivOn p ζ g H2 {z | fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) z ≤ ε})
    (htrace : IsAlg1Trace f g H2 ψ β γ σ ν ρ c C_J Cbar x xtilde J α η) (hρ1 : ρ ≤ 1)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1)
    (hr_pos : ∀ t, 0 < fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t))
    (hr_lim : Tendsto (fun t ↦ fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t))
      atTop (𝓝 0))
    (hF_lim : ∃ C₀ < Cbar, ∀ᶠ t in atTop, TauCeti.compositeObj f ψ (x t) ≤ C₀) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    let r := fun z ↦ fbResNorm g B z; let d := fun z ↦ Metric.infDist z (solSet g B)
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1 ∧ η (t + 1) = r (x (t + 1)) ∧ x (t + 1) = xtilde t ∧
        r (x (t + 1)) ≤ σ * r (x t)) ∧ Tendsto (fun t ↦ d (x t)) atTop (𝓝 0) ∧
      ((fun t ↦ r (x (t + 1))) =O[atTop] (fun t ↦ r (x t) ^ (1 + s))) ∧
      ((fun t ↦ d (x (t + 1))) =O[atTop] (fun t ↦ d (x t) ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ r (x t)) 0 ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ d (x t)) 0 ∧
      ∃ xStar ∈ solSet g B, Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C₀, hC0_lt, hC0_ev⟩ := hF_lim
  obtain ⟨hs_pos, ε₁, hε₁, hloc⟩ := alg1_local_unit_step hψ hconv hlsc hf_lip hS heb hDA htrace
    hρ1 (fun t h ↦ absurd h (hr_pos t).ne') hIneq (sub_pos.mpr hC0_lt)
  let B := TauCeti.subdifferential (innerₗ H) ψ
  obtain ⟨t₀, ht₀_pos, hrt₀, hCt₀⟩ : ∃ t₀ : ℕ, 0 < t₀ ∧
      fbResNorm g B (x t₀) ≤ min ε₁ (η t₀) ∧ TauCeti.compositeObj f ψ (x t₀) ≤ C₀ := by
    have htr := htrace; rw [isAlg1Trace_def] at htr
    rcases htr with ⟨_, _, _, _, _, _, _, _, _, hη0, hstep⟩
    have hη_pos : ∀ t : ℕ, 0 < η t := Nat.rec (hη0 ▸ hr_pos 0) fun t ih ↦ by
      by_cases h5 : 0 < t ∧ fbResNorm g B (xtilde t) ≤ σ * η t ∧
          TauCeti.compositeObj f ψ (xtilde t) ≤ Cbar
      · obtain ⟨_, hη, hx⟩ := (hstep t).2.1 h5; rw [hη, ← hx]; exact hr_pos (t + 1)
      · rw [((hstep t).2.2 h5).2.1]; exact ih
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hr_lim.eventually (Iic_mem_nhds hε₁.1)).and hC0_ev)
    let T : ℕ := max T₁ 1
    by_cases hacc : ∃ t₁ ≥ T, 0 < t₁ ∧ fbResNorm g B (xtilde t₁) ≤ σ * η t₁ ∧
        TauCeti.compositeObj f ψ (xtilde t₁) ≤ Cbar
    · obtain ⟨t₁, _, h5⟩ := hacc; obtain ⟨_, hη, hx⟩ := (hstep t₁).2.1 h5
      exact ⟨t₁ + 1, by omega, le_min (hT₁ _ (by omega)).1 (by rw [hη, hx]), (hT₁ _ (by omega)).2⟩
    · have hηc : ∀ k, η (T + k) = η T := Nat.rec rfl fun k ih ↦ by
        rw [Nat.add_succ, ((hstep (T + k)).2.2 fun h ↦ hacc ⟨T + k, by omega, h⟩).2.1, ih]
      obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hr_lim.eventually (Iic_mem_nhds (hη_pos T)))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left T T₃)
      exact ⟨max T T₃, by omega, le_min (hT₁ _ (by omega)).1
        ((hT₃ _ (le_max_right T T₃)).trans_eq (by rw [← hηc k, ← hk])), (hT₁ _ (by omega)).2⟩
  have h := hloc ht₀_pos hrt₀ (by linarith); exact ⟨hs_pos, ⟨t₀, h.1⟩, h.2.2⟩

private lemma convergesRSuperlinearlyTo_of_shift {u : ℕ → ℝ} {t₀ : ℕ}
    (hu : Optimization.ConvergesRSuperlinearlyTo (fun k ↦ u (t₀ + k)) 0) :
    Optimization.ConvergesRSuperlinearlyTo u 0 := by
  rw [Optimization.convergesRSuperlinearlyTo_iff_exists_nonneg_qSuperlinear_majorant] at hu ⊢
  obtain ⟨v, hv_nn, hv_q, hv_maj⟩ := hu
  let w : ℕ → ℝ := fun t ↦ if t < t₀ then |u t| else v (t - t₀)
  refine ⟨w, fun t ↦ by dsimp [w]; split_ifs <;> positivity [hv_nn (t - t₀)],
    convergesQSuperlinearlyTo_of_shift (t₀ := t₀) (by
      have hcongr : (fun k ↦ w (t₀ + k)) = v := funext fun k ↦ by
        dsimp [w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.add_sub_cancel_left]
      rwa [hcongr]),
    fun t ↦ ?_⟩
  dsimp [w]; rw [Real.dist_eq, sub_zero]; split_ifs with ht
  · exact le_rfl
  · have hsub : t₀ + (t - t₀) = t := by omega
    simpa [Real.dist_eq, hsub] using hv_maj (t - t₀)

/-- Local unit step size acceptance and `thm:supermono2` Q-superlinear / R-superlinear convergence
for Algorithm 1 (`alg:gdnm`, `L1007`). -/
theorem alg1_local_unit_step_of_ineqmono2 {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {ψ : H → EReal} {L β γ σ ν ρ c C_J Cbar κ ε q p ζ : ℝ} {x xtilde : ℕ → H}
    {J : ℕ → H →L[ℝ] H} {α η : ℕ → ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hS : (solSet g (TauCeti.subdifferential (innerₗ H) ψ)).Nonempty)
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q)
    (hDA : HasHolderDerivOn p ζ g H2 {z | fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) z ≤ ε})
    (htrace : IsAlg1Trace f g H2 ψ β γ σ ν ρ c C_J Cbar x xtilde J α η) (hρ1 : ρ ≤ 1)
    (hstop : ∀ t, fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t) = 0 → xtilde t = x t)
    (hIneq2 : (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1 ∧ ρ + q > 1 ∧ ρ > 0)
    {gap : ℝ} (hgap : 0 < gap) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    let r := fun z ↦ fbResNorm g B z; let d := fun z ↦ Metric.infDist z (solSet g B)
    let sBar : ℝ :=
      min ((1 + p) * q) (min ((q + p * q - ρ) * (1 + p)) (min (ρ + q) (1 + ρ))) - 1
    0 < sBar ∧ ∃ ε₁ ∈ Set.Ioc 0 ε, ∀ {t₀ : ℕ}, 0 < t₀ → r (x t₀) ≤ min ε₁ (η t₀) →
      TauCeti.compositeObj f ψ (x t₀) ≤ Cbar - gap →
      (∀ t ≥ t₀, α t = 1 ∧ η (t + 1) = r (x (t + 1)) ∧ x (t + 1) = xtilde t ∧
        r (x (t + 1)) ≤ σ * r (x t)) ∧
      Tendsto (fun t ↦ r (x t)) atTop (𝓝 0) ∧ Tendsto (fun t ↦ d (x t)) atTop (𝓝 0) ∧
      ((fun t ↦ r (x (t + 1))) =O[atTop] (fun t ↦ r (x t) ^ (1 + sBar))) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ r (x t)) 0 ∧
      Optimization.ConvergesRSuperlinearlyTo (fun t ↦ d (x t)) 0 ∧
      ∃ xStar ∈ solSet g B, Tendsto x atTop (𝓝 xStar) := by
  intro B r d sBar; have htr := htrace; rw [isAlg1Trace_def] at htr
  rcases htr with ⟨_, _, hσ, hν, hρ, hc, hCJ, _, _, _, hstep⟩
  have hB := MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
  have hlip : ∀ z₁ ∈ {z : H | r z ≤ ε}, ∀ z₂ ∈ {z : H | r z ≤ ε},
      ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖ := fun z₁ _ z₂ _ ↦ hf_lip.lipschitz z₁ z₂
  obtain ⟨hsBar_pos, ε_one, hε_one, C_r, hC_r, hone⟩ := oneStep_superlinear_holder2
    hf_lip.continuous_grad hB hS heb hf_lip.nonneg hlip hDA hc hρ.le hρ1 hCJ hν.1 hIneq2
  obtain ⟨_, ε_sup, hε_sup, _, _, hsup⟩ := thm_supermono2 hf_lip.continuous_grad hB hS heb
    hf_lip.nonneg hlip hDA hc hρ.le hρ1 hCJ hν.1 hIneq2
  obtain ⟨ε_iter, hε_iter, hiter⟩ := thm_iterate hf_lip.continuous_grad hB hS heb hf_lip.nonneg
    hlip hDA hc hρ.le hρ1 hCJ hν.1 (Or.inr hIneq2)
  obtain ⟨hτ_pos, ε_trap, hε_trap, C_step, hC_step, htrap⟩ := ball_trap_holder_pos
    hf_lip.continuous_grad hB hS heb hf_lip.nonneg hlip hDA hc hρ.le hρ1 hCJ hν.1 hIneq2.2.1
  set τ : ℝ := min q (min ((1 + p) * q - ρ) (min 1 (1 + ρ)))
  obtain ⟨ε_σ, hε_σ, hσ_lt⟩ := exists_pos_le_mul_rpow_lt hσ.1 hC_r hsBar_pos
    (lt_min hε_trap.1 (lt_min hε_one.1 (lt_min hε_sup.1 hε_iter.1)))
  let u : ℝ := σ ^ (2 * τ); have hu_pos : 0 < u := Real.rpow_pos_of_pos hσ.1 _
  have h1u_pos : 0 < 1 - u := sub_pos.mpr (Real.rpow_lt_one hσ.1.le hσ.2 (mul_pos two_pos hτ_pos))
  obtain ⟨ε₁, hε₁, hε₁_lt⟩ := exists_pos_le_mul_rpow_lt hgap
    (by positivity [hf_lip.nonneg] : 0 ≤ (L / 2) * C_step ^ 2 / (1 - u))
    (mul_pos two_pos hτ_pos) hε_σ.1
  have hε₁_m := hε₁.2.trans hε_σ.2; simp only [le_min_iff] at hε₁_m
  rcases hε₁_m with ⟨hε₁_trap, hε₁_one, hε₁_sup, hε₁_iter⟩
  refine ⟨hsBar_pos, ε₁, ⟨hε₁.1, hε₁_trap.trans hε_trap.2⟩, fun {t₀} ht₀ hrt₀ hFt₀ ↦ ?_⟩
  let inv : ℕ → Prop := fun k ↦ r (x (t₀ + k)) ≤ σ ^ k * r (x t₀) ∧ r (x (t₀ + k)) ≤ η (t₀ + k) ∧
    TauCeti.compositeObj f ψ (x (t₀ + k)) ≤
      Cbar - gap + (L / 2) * C_step ^ 2 * ε₁ ^ (2 * τ) * ∑ j ∈ Finset.range k, u ^ j
  have hstep_inv : ∀ k : ℕ, inv k → α (t₀ + k) = 1 ∧ η (t₀ + k + 1) = r (x (t₀ + k + 1)) ∧
      x (t₀ + k + 1) = xtilde (t₀ + k) ∧ r (x (t₀ + k + 1)) ≤ σ * r (x (t₀ + k)) ∧ inv (k + 1) := by
    rintro k ⟨hr_k, hr_η, _⟩
    have hrk_eps1 : r (x (t₀ + k)) ≤ ε₁ := hr_k.trans ((mul_le_of_le_one_left
      (fbResNorm_nonneg _ _ _) (pow_le_one₀ hσ.1.le hσ.2.le)).trans (hrt₀.trans (min_le_left _ _)))
    have hcand := (hstep (t₀ + k)).1; rw [isSubprobCandidate_def] at hcand
    have hstop_in := hcand.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1)
    have hr_xt := (hone (hstop (t₀ + k)) (hrk_eps1.trans hε₁_one) hcand.2.1 hcand.2.2.1
      hstop_in).2
    rw [add_comm 1 sBar, Real.rpow_add' (fbResNorm_nonneg _ _ _) (by linarith), Real.rpow_one,
      ← mul_assoc] at hr_xt
    have hr_contr : r (xtilde (t₀ + k)) ≤ σ * r (x (t₀ + k)) := hr_xt.trans
      (mul_le_mul_of_nonneg_right (hσ_lt _ (fbResNorm_nonneg _ _ _) (hrk_eps1.trans hε₁.2)).le
        (fbResNorm_nonneg _ _ _))
    have hstep_norm : ‖xtilde (t₀ + k) - x (t₀ + k)‖ ≤ C_step * r (x (t₀ + k)) ^ τ := by
      rcases eq_or_lt_of_le (fbResNorm_nonneg g B (x (t₀ + k))) with h0 | hpos
      · rw [hstop (t₀ + k) h0.symm, sub_self, norm_zero]; positivity [hC_step]
      · obtain ⟨_, _, _, _, _, _, hsn⟩ :=
          htrap hpos (hrk_eps1.trans hε₁_trap) hcand.2.1 hcand.2.2.1 hstop_in; exact hsn
    have hstep_sq : ‖xtilde (t₀ + k) - x (t₀ + k)‖ ^ 2 ≤ C_step ^ 2 * ε₁ ^ (2 * τ) * u ^ k := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (hstep_norm.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (fbResNorm_nonneg _ _ _) (hr_k.trans (mul_le_mul_of_nonneg_left
          (hrt₀.trans (min_le_left _ _)) (pow_nonneg hσ.1.le k))) hτ_pos.le) hC_step)) 2).trans_eq
        ?_
      rw [mul_pow, Real.mul_rpow (pow_nonneg hσ.1.le k) hε₁.1.le, mul_pow, show ((σ ^ k) ^ τ) ^ 2 =
        u ^ k by simp only [u, ← Real.rpow_natCast, ← Real.rpow_mul hσ.1.le]; congr 1; ring,
        show (ε₁ ^ τ) ^ 2 = ε₁ ^ (2 * τ) by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε₁.1.le, mul_comm, Nat.cast_ofNat]]; ring
    have hF_xt : TauCeti.compositeObj f ψ (xtilde (t₀ + k)) ≤ Cbar - gap +
        (L / 2) * C_step ^ 2 * ε₁ ^ (2 * τ) * ∑ j ∈ Finset.range (k + 1), u ^ j := by
      rw [Finset.sum_range_succ]; linarith [compositeObj_xtilde_le_of_subprobCandidate hψ hf_lip
        hc.le (alg1_psi_ne_top hψ hconv htrace (t₀ + k)) (hstep (t₀ + k)).1,
        mul_le_mul_of_nonneg_left hstep_sq (div_nonneg hf_lip.nonneg two_pos.le)]
    have hF_bar : TauCeti.compositeObj f ψ (xtilde (t₀ + k)) ≤ Cbar := by
      have hgeom : ∑ j ∈ Finset.range (k + 1), u ^ j ≤ (1 - u)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1u_pos]; linarith [geom_sum_mul u (k + 1),
          pow_nonneg hu_pos.le (k + 1)]
      linarith [hε₁_lt ε₁ hε₁.1.le le_rfl, mul_le_mul_of_nonneg_left hgeom (mul_nonneg
        (mul_nonneg (div_nonneg hf_lip.nonneg two_pos.le) (sq_nonneg C_step))
        (Real.rpow_nonneg hε₁.1.le (2 * τ))), show (L / 2) * C_step ^ 2 * ε₁ ^ (2 * τ) *
        (1 - u)⁻¹ = ((L / 2) * C_step ^ 2 / (1 - u)) * ε₁ ^ (2 * τ) by ring]
    obtain ⟨hα, hη, hx⟩ := (hstep (t₀ + k)).2.1
      ⟨by omega, hr_contr.trans (mul_le_mul_of_nonneg_left hr_η hσ.1.le), hF_bar⟩
    refine ⟨hα, by rw [hη, hx], hx, by rw [hx]; exact hr_contr, ?_,
      by rw [← Nat.add_assoc, hη, hx], by rw [← Nat.add_assoc, hx]; exact hF_xt⟩
    rw [← Nat.add_assoc, hx]; exact (hr_contr.trans
      (mul_le_mul_of_nonneg_left hr_k hσ.1.le)).trans_eq (by rw [pow_succ', mul_assoc])
  have hall : ∀ k : ℕ, inv k := Nat.rec ⟨by simp, hrt₀.trans (min_le_right _ _),
    by simpa using hFt₀⟩ fun k hk ↦ (hstep_inv k hk).2.2.2.2
  have hunit : ∀ t ≥ t₀, α t = 1 ∧ η (t + 1) = r (x (t + 1)) ∧ x (t + 1) = xtilde t ∧
      r (x (t + 1)) ≤ σ * r (x t) := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨h1, h2, h3, h4, _⟩ := hstep_inv k (hall k); exact ⟨h1, h2, h3, h4⟩
  have hseq_y : IsInexactFBSeq g H2 B c ρ 1 C_J ν (fun k ↦ x (t₀ + k)) (fun k ↦ J (t₀ + k)) := by
    rw [isInexactFBSeq_def]; refine ⟨hc, hρ.le, hρ1, hCJ, hν.1, fun k ↦ ?_⟩
    have hk := (hstep (t₀ + k)).1; rw [isSubprobCandidate_def] at hk
    rw [← Nat.add_assoc, (hunit (t₀ + k) (by omega)).2.2.1]
    exact ⟨hk.2.1, hk.2.2.1, hk.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1)⟩
  have hstop_y : ∀ k, fbResNorm g B (x (t₀ + k)) = 0 → x (t₀ + (k + 1)) = x (t₀ + k) :=
    fun k hk ↦ by rw [← Nat.add_assoc, (hunit (t₀ + k) (by omega)).2.2.1, hstop (t₀ + k) hk]
  obtain ⟨_, _, hr_lim_y, hd_lim_y, _, hr_O_y, hr_q_y, hd_rq_y⟩ := hsup hseq_y hstop_y
    (by simpa using (hrt₀.trans (min_le_left _ _)).trans hε₁_sup)
  obtain ⟨xStar, hxStar, hlim_y⟩ := hiter hseq_y hstop_y
    (by simpa using (hrt₀.trans (min_le_left _ _)).trans hε₁_iter)
  have h1s :
      min ((1 + p) * q) (min ((q + p * q - ρ) * (1 + p)) (min (ρ + q) (1 + ρ))) = 1 + sBar :=
    (by dsimp [sBar]; ring)
  refine ⟨hunit, (tendsto_add_atTop_iff_nat t₀).mp (by simpa [Nat.add_comm] using hr_lim_y),
    (tendsto_add_atTop_iff_nat t₀).mp (by simpa [Nat.add_comm] using hd_lim_y),
    isBigO_of_shift (t₀ := t₀) (by simpa [Nat.add_assoc, h1s] using hr_O_y),
    convergesQSuperlinearlyTo_of_shift hr_q_y, convergesRSuperlinearlyTo_of_shift hd_rq_y,
    xStar, hxStar, (tendsto_add_atTop_iff_nat t₀).mp (by simpa [Nat.add_comm] using hlim_y)⟩

/-- Global-limit eventual unit-step acceptance and `thm:supermono2` Q-superlinear / R-superlinear
convergence for Algorithm 1 (`alg:gdnm`, `L1007`). -/
theorem alg1_eventually_unit_step_of_tendsto_of_ineqmono2 {f : H → ℝ} {g : H → H}
    {H2 : H → H →L[ℝ] H} {ψ : H → EReal} {L β γ σ ν ρ c C_J Cbar κ ε q p ζ : ℝ}
    {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α η : ℕ → ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hS : (solSet g (TauCeti.subdifferential (innerₗ H) ψ)).Nonempty)
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q)
    (hDA : HasHolderDerivOn p ζ g H2 {z | fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) z ≤ ε})
    (htrace : IsAlg1Trace f g H2 ψ β γ σ ν ρ c C_J Cbar x xtilde J α η) (hρ1 : ρ ≤ 1)
    (hIneq2 : (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1 ∧ ρ + q > 1 ∧ ρ > 0)
    (hr_pos : ∀ t, 0 < fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t))
    (hr_lim : Tendsto (fun t ↦ fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t))
      atTop (𝓝 0))
    (hF_lim : ∃ C₀ < Cbar, ∀ᶠ t in atTop, TauCeti.compositeObj f ψ (x t) ≤ C₀) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    let r := fun z ↦ fbResNorm g B z; let d := fun z ↦ Metric.infDist z (solSet g B)
    let sBar : ℝ :=
      min ((1 + p) * q) (min ((q + p * q - ρ) * (1 + p)) (min (ρ + q) (1 + ρ))) - 1
    0 < sBar ∧ (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1 ∧ η (t + 1) = r (x (t + 1)) ∧ x (t + 1) = xtilde t ∧
        r (x (t + 1)) ≤ σ * r (x t)) ∧ Tendsto (fun t ↦ d (x t)) atTop (𝓝 0) ∧
      ((fun t ↦ r (x (t + 1))) =O[atTop] (fun t ↦ r (x t) ^ (1 + sBar))) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ r (x t)) 0 ∧
      Optimization.ConvergesRSuperlinearlyTo (fun t ↦ d (x t)) 0 ∧
      ∃ xStar ∈ solSet g B, Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C₀, hC0_lt, hC0_ev⟩ := hF_lim
  obtain ⟨hsBar_pos, ε₁, hε₁, hloc⟩ := alg1_local_unit_step_of_ineqmono2 hψ hconv hlsc hf_lip hS heb
    hDA htrace hρ1 (fun t h ↦ absurd h (hr_pos t).ne') hIneq2 (sub_pos.mpr hC0_lt)
  let B := TauCeti.subdifferential (innerₗ H) ψ
  obtain ⟨t₀, ht₀_pos, hrt₀, hCt₀⟩ : ∃ t₀ : ℕ, 0 < t₀ ∧
      fbResNorm g B (x t₀) ≤ min ε₁ (η t₀) ∧ TauCeti.compositeObj f ψ (x t₀) ≤ C₀ := by
    have htr := htrace; rw [isAlg1Trace_def] at htr
    rcases htr with ⟨_, _, _, _, _, _, _, _, _, hη0, hstep⟩
    have hη_pos : ∀ t : ℕ, 0 < η t := Nat.rec (hη0 ▸ hr_pos 0) fun t ih ↦ by
      by_cases h5 : 0 < t ∧ fbResNorm g B (xtilde t) ≤ σ * η t ∧
          TauCeti.compositeObj f ψ (xtilde t) ≤ Cbar
      · obtain ⟨_, hη, hx⟩ := (hstep t).2.1 h5; rw [hη, ← hx]; exact hr_pos (t + 1)
      · rw [((hstep t).2.2 h5).2.1]; exact ih
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hr_lim.eventually (Iic_mem_nhds hε₁.1)).and hC0_ev)
    let T : ℕ := max T₁ 1
    by_cases hacc : ∃ t₁ ≥ T, 0 < t₁ ∧ fbResNorm g B (xtilde t₁) ≤ σ * η t₁ ∧
        TauCeti.compositeObj f ψ (xtilde t₁) ≤ Cbar
    · obtain ⟨t₁, _, h5⟩ := hacc; obtain ⟨_, hη, hx⟩ := (hstep t₁).2.1 h5
      exact ⟨t₁ + 1, by omega, le_min (hT₁ _ (by omega)).1 (by rw [hη, hx]), (hT₁ _ (by omega)).2⟩
    · have hηc : ∀ k, η (T + k) = η T := Nat.rec rfl fun k ih ↦ by
        rw [Nat.add_succ, ((hstep (T + k)).2.2 fun h ↦ hacc ⟨T + k, by omega, h⟩).2.1, ih]
      obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hr_lim.eventually (Iic_mem_nhds (hη_pos T)))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left T T₃)
      exact ⟨max T T₃, by omega, le_min (hT₁ _ (by omega)).1
        ((hT₃ _ (le_max_right T T₃)).trans_eq (by rw [← hηc k, ← hk])), (hT₁ _ (by omega)).2⟩
  have h := hloc ht₀_pos hrt₀ (by linarith); exact ⟨hsBar_pos, ⟨t₀, h.1⟩, h.2.2⟩

end Complete

end Algorithm1

section Algorithm2UnitStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma lemma_unit2_aux {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ κ ε q p ζ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    {xBar : H} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hDA : HasHolderDerivOn p ζ g H2 {z | fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) z ≤ ε})
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α)
    (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1)
    (hbranch : (∃ t₀ : ℕ, fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t₀) = 0 ∧
        ∀ t ≥ t₀, x t = x t₀) ∨ ((∀ t, 0 < fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ)
        (x t)) ∧ Tendsto (fun t ↦ fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t)) atTop
        (𝓝 0) ∧ (fun t ↦ ‖xtilde t - x t‖ ^ (2 + δ)) =o[atTop] (fun t ↦ Metric.infDist (x t)
        (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) ^ ((q + 1) / q)))) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    let dSeq := fun t ↦ Metric.infDist (x t) (solSet g B); let rSeq := fun t ↦ fbResNorm g B (x t)
    let fSeq := fun t ↦ TauCeti.compositeObj f ψ (x t) - TauCeti.compositeObj f ψ xBar
    0 < s ∧ (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1) ∧
      ((fun t ↦ dSeq (t + 1)) =O[atTop] (fun t ↦ dSeq t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo dSeq 0 ∧
      ((fun t ↦ rSeq (t + 1)) =O[atTop] (fun t ↦ rSeq t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo rSeq 0 ∧
      ((fun t ↦ fSeq (t + 1)) =O[atTop] (fun t ↦ fSeq t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo fSeq 0 := by
  intro B s dSeq rSeq fSeq; let r := rSeq; let d := dSeq
  let Fstar := TauCeti.compositeObj f ψ xBar; have htr := htrace; rw [isAlg2Trace_def] at htr
  rcases htr with ⟨hL, _, hγ, hν, hρ, hρθ, hc, hCJ, _, _, hstep⟩
  have hψ_top := alg2_psi_ne_top hψ hconv hlsc htrace
  have hF_nn : ∀ t, 0 ≤ TauCeti.compositeObj f ψ (x t) - Fstar := fun t ↦
    compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxBar (hψ_top t)
  rcases hbranch with ⟨t₀, ht₀_r, ht₀_eq⟩ | ⟨hr_pos, hr_lim, hp_o⟩
  · have ht₀_sol : x t₀ ∈ solSet g B := mem_solSet_iff.mpr (fbResNorm_eq_zero_iff.mp ht₀_r)
    have hFt₀ := compositeObj_eq_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt
      ht₀_sol hxBar
    have hd := rate_pair_of_eventually_zero (u := d) (t₀ := t₀) (s := s)
      (fun _ ↦ Metric.infDist_nonneg) fun t ht ↦ by
        dsimp [d, dSeq]; rw [ht₀_eq (t + 1) (by omega)]; exact Metric.infDist_zero_of_mem ht₀_sol
    have hr := rate_pair_of_eventually_zero (u := r) (t₀ := t₀) (s := s)
      (fun _ ↦ fbResNorm_nonneg _ _ _) fun t ht ↦ by
        dsimp [r, rSeq]; rw [ht₀_eq (t + 1) (by omega), ht₀_r]
    have hF := rate_pair_of_eventually_zero (t₀ := t₀) (s := s) hF_nn fun t ht ↦ by
      rw [ht₀_eq (t + 1) (by omega), hFt₀, sub_self]
    exact ⟨by dsimp [s]; linarith [lt_min hIneq.1 (lt_min hIneq.2.1 hIneq.2.2)],
      ⟨t₀, fun t ht ↦ ((hstep t).2.1 (Or.inr (by rw [ht₀_eq t ht]; exact ht₀_r))).1⟩,
      hd.1, hd.2, hr.1, hr.2, hF.1, hF.2⟩
  · have hB := MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
    obtain ⟨hs_pos, ε₁, hε₁, C_d, _, C_r, _, C_final, hC_final, h1step⟩ :=
      oneStep_superlinear_holder_pos hf_lip.continuous_grad hB ⟨xBar, hxBar⟩ heb hL.le
        (fun z₁ _ z₂ _ ↦ hf_lip.lipschitz z₁ z₂) hDA hc hρ.1.le hρθ hCJ hν.1 hIneq
    obtain ⟨hκ_pos, hε, hq, heb_bd⟩ := (hasHolderErrorBound_iff).mp heb
    have hd_lim : Tendsto d atTop (𝓝 0) := tendsto_infDist_zero_of_fbResNorm heb hr_lim
    obtain ⟨hδ_gr, hκ₂, hgrowth⟩ :=
      compositeObj_growth_of_holderErrorBound hψ hconv hlsc hf_conv hf_lip hxBar heb
    let δ₁ : ℝ := (2 / 3 : ℝ) * (ε / (L + 2)); let κ₂ : ℝ := (1 / 2 : ℝ) * (1 / (2 * κ)) ^ (1 / q)
    change 0 < δ₁ at hδ_gr; change 0 < κ₂ at hκ₂
    let xbar : ℕ → H := fun t ↦ TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) (xtilde t)
    let C_F : ℝ := max 1 L * κ * C_final ^ (1 + q)
    have hstep_ev : ∀ᶠ t in atTop, fbResNorm g B (xtilde t) ≤ (99 / 100 : ℝ) * r t ∧
        fbResNorm g B (xtilde t) ≤ C_final * d t ^ ((1 + s) / q) ∧
        fbResNorm g B (xtilde t) ≤ C_r * r t ^ (1 + s) ∧
        Metric.infDist (xtilde t) (solSet g B) ≤ C_d * d t ^ (1 + s) :=
      (hr_lim.eventually (Iic_mem_nhds hε₁.1)).mono fun t ht ↦ by
        have hc := (hstep t).1; rw [isSubprobCandidate_def] at hc
        exact h1step (hr_pos t) ht hc.2.1 hc.2.2.1
          (hc.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1))
    have hF_xbar : ∀ᶠ t in atTop,
        TauCeti.compositeObj f ψ (xbar t) - Fstar ≤ C_F * d t ^ (((1 + s) * (1 + q)) / q) := by
      filter_upwards [hstep_ev, hr_lim.eventually (Iic_mem_nhds hε₁.1)] with t hst hrt
      refine (((compositeObj_proxGradStep_sub_le_max_mul hψ hconv hlsc hf_conv hf_lip hL hxBar
        (xtilde t)).trans (mul_le_mul_of_nonneg_left (heb_bd _ (hst.1.trans ((mul_le_of_le_one_left
          (fbResNorm_nonneg _ _ _) (by norm_num)).trans (hrt.trans hε₁.2)))) (mul_nonneg
          (by positivity : 0 ≤ max 1 L) (fbResNorm_nonneg _ _ _)))).trans_eq (by
        rw [Real.rpow_add' (fbResNorm_nonneg _ _ _) (by linarith : (1 : ℝ) + q ≠ 0),
          Real.rpow_one]; ring)).trans ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
        (fbResNorm_nonneg _ _ _) hst.2.1 (by linarith)).trans_eq (by
        rw [Real.mul_rpow hC_final (Real.rpow_nonneg Metric.infDist_nonneg _),
          ← Real.rpow_mul Metric.infDist_nonneg,
          show (1 + s) / q * (1 + q) = (1 + s) * (1 + q) / q by ring]))
        (mul_nonneg (by positivity : 0 ≤ max 1 L) hκ_pos.le)).trans_eq (by dsimp [C_F]; ring))
    have hF_x_lb : ∀ᶠ t in atTop,
        κ₂ * d t ^ ((1 + q) / q) ≤ TauCeti.compositeObj f ψ (x t) - Fstar :=
      (hd_lim.eventually (Iic_mem_nhds hδ_gr)).mono fun t ht ↦ hgrowth (x t) (hψ_top t) ht
    have hF_small : ∀ᶠ t in atTop,
        TauCeti.compositeObj f ψ (xbar t) - Fstar ≤ (κ₂ / 4) * d t ^ ((1 + q) / q) :=
      eventually_le_mul_rpow_of_rpow (fun _ ↦ Metric.infDist_nonneg) hd_lim (by
        rw [mul_div_assoc]; exact lt_mul_of_one_lt_left (div_pos (by linarith) hq)
          (by linarith [hs_pos])) (div_pos (by linarith) hq) (by linarith [hκ₂]) hF_xbar
    have hp_bound : ∀ᶠ t in atTop,
        γ * ‖xtilde t - x t‖ ^ (2 + δ) ≤ (κ₂ / 4) * d t ^ ((1 + q) / q) := by
      refine (eventually_le_of_isLittleO (fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _) hp_o
        (div_pos (by linarith [hκ₂] : 0 < κ₂ / 4) hγ.1)).mono fun t ht ↦ ?_
      rw [add_comm q 1] at ht; have h2 := mul_le_mul_of_nonneg_left ht hγ.1.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hγ.1.ne'] at h2
    have hunit_ev : ∀ᶠ t in atTop, α t = 1 ∧ x (t + 1) = xbar t := by
      filter_upwards [hF_small, hF_x_lb, hp_bound] with t hbar hlb hp
      obtain ⟨hα_eq, hx_eq⟩ := (hstep t).2.2 fun h ↦ h.elim (fun hp0 ↦
        (hr_pos t).ne' (fbResNorm_eq_zero_of_xtilde_eq hν.2 (hstep t).1 hp0)) (hr_pos t).ne'
      have hpos_d : 0 ≤ (κ₂ / 2) * d t ^ ((1 + q) / q) :=
        mul_nonneg (half_pos hκ₂).le (Real.rpow_nonneg Metric.infDist_nonneg _)
      have hα1 : α t = 1 := by
        rw [hα_eq, alg2BacktrackExp_eq_zero (by dsimp [xbar] at hbar; linarith), pow_zero]
      exact ⟨hα1, by rw [hx_eq, hα1, one_smul, add_sub_cancel]⟩
    have hd_step : ∀ᶠ t in atTop, d (t + 1) ≤ C_d * d t ^ (1 + s) := by
      filter_upwards [hunit_ev, hstep_ev] with t hu hs
      dsimp [d, dSeq, B]; rw [hu.2]
      exact (infDist_proxGradStep_le hψ hconv hlsc hf_conv hf_lip hL _).trans hs.2.2.2
    let C_R : ℝ := 1 + (2 + L) * max 1 L / L
    have hr_step : ∀ᶠ t in atTop, r (t + 1) ≤ (C_R * C_r) * r t ^ (1 + s) := by
      filter_upwards [hunit_ev, hstep_ev] with t hu hs
      dsimp [r, rSeq, C_R, B]; rw [hu.2]
      exact ((fbResNorm_proxGradStep_le hψ hconv hlsc hf_lip hL _).trans
        (mul_le_mul_of_nonneg_left hs.2.2.1 (by positivity))).trans_eq (by ring)
    have hF_step : ∀ᶠ t in atTop, TauCeti.compositeObj f ψ (x (t + 1)) - Fstar ≤
        (C_F * (κ₂⁻¹) ^ (1 + s)) * (TauCeti.compositeObj f ψ (x t) - Fstar) ^ (1 + s) := by
      filter_upwards [hunit_ev, hF_xbar, hF_x_lb] with t hu hxb hlb
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg Metric.infDist_nonneg _)
        (show d t ^ ((1 + q) / q) ≤ κ₂⁻¹ * (TauCeti.compositeObj f ψ (x t) - Fstar) by
          rw [inv_mul_eq_div, le_div_iff₀ hκ₂, mul_comm]; exact hlb) (by linarith : 0 ≤ 1 + s)
      rw [← Real.rpow_mul Metric.infDist_nonneg, show ((1 + q) / q) * (1 + s) =
          ((1 + s) * (1 + q)) / q by ring, Real.mul_rpow (inv_pos.mpr hκ₂).le (hF_nn t)] at hpow
      rw [hu.2]; exact hxb.trans ((mul_le_mul_of_nonneg_left hpow (mul_nonneg
        (mul_nonneg (by positivity) hκ_pos.le) (Real.rpow_nonneg hC_final _))).trans_eq (by ring))
    have hF_lim : Tendsto (fun t ↦ TauCeti.compositeObj f ψ (x t) - Fstar) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (tendsto_mul_rpow_zero (fun _ ↦ Metric.infDist_nonneg) (C := C_F)
          (α := ((1 + s) * (1 + q)) / q) hd_lim (div_pos (mul_pos (by linarith) (by linarith)) hq))
        (Eventually.of_forall fun t ↦ hF_nn (t + 1))
        ((hunit_ev.and hF_xbar).mono fun t ht ↦ by simpa [ht.1.2] using ht.2))
    obtain ⟨hdO, hdQ⟩ := rate_pair_of_rpow (fun _ ↦ Metric.infDist_nonneg) hd_lim hs_pos hd_step
    obtain ⟨hrO, hrQ⟩ := rate_pair_of_rpow (fun _ ↦ fbResNorm_nonneg _ _ _) hr_lim hs_pos hr_step
    obtain ⟨hFO, hFQ⟩ := rate_pair_of_rpow hF_nn hF_lim hs_pos hF_step
    exact ⟨hs_pos, eventually_atTop.mp (hunit_ev.mono fun _ h ↦ h.1), hdO, hdQ, hrO, hrQ, hFO, hFQ⟩

/-- Eventual unit step size acceptance and superlinear `1 + s` convergence of `d_t`, `r_t`, and
`F(x_t) - F^*` for Algorithm 2 (`lemma:unit2`, `eq:super2`, `L1342–1505`).

Formalizes the repaired objective-rate RHS `(F(x_t) - F^*)^{1+s}` derived in `L1468–1470`
(correcting the literal typo `F(x_{t+1}) - F^*` in `eq:super2`, `L1353–1354`). -/
theorem lemma_unit2 {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ κ ε q p ζ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    {xBar : H} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hg_deriv : ∀ z : H, HasFDerivAt g (H2 z) z)
    (hDA : HasHolderDerivOn p ζ g H2 {z | fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) z ≤ ε})
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α)
    (hθ1 : θ ≤ 1) (hδ2 : δ ≤ 2) (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1)
    (hp_o : (fun t ↦ ‖xtilde t - x t‖ ^ (2 + δ)) =o[atTop] (fun t ↦
      Metric.infDist (x t) (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) ^ ((q + 1) / q))) :
    let B := TauCeti.subdifferential (innerₗ H) ψ; let r := fun t ↦ fbResNorm g B (x t)
    let d := fun t ↦ Metric.infDist (x t) (solSet g B); let Fstar := TauCeti.compositeObj f ψ xBar
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1) ∧
      ((fun t ↦ d (t + 1)) =O[atTop] (fun t ↦ d t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo d 0 ∧
      ((fun t ↦ r (t + 1)) =O[atTop] (fun t ↦ r t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo r 0 ∧
      ((fun t ↦ TauCeti.compositeObj f ψ (x (t + 1)) - Fstar) =O[atTop]
        (fun t ↦ (TauCeti.compositeObj f ψ (x t) - Fstar) ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ TauCeti.compositeObj f ψ (x t) - Fstar) 0 :=
  lemma_unit2_aux hψ hconv hlsc hf_conv hf_lip hDA heb htrace hxBar hIneq
    ((lemma_global hψ hconv hlsc hf_lip hg_deriv htrace hθ1 hδ2
      (compositeObj_bddBelow_of_mem_solSet hψ hconv hlsc hf_conv hf_lip hxBar)).imp
      id fun ⟨hp, hl⟩ ↦ ⟨hp, hl, hp_o⟩)

/-- Specialization of `lemma_unit2` discharging `‖p̃_t‖^(2 + δ) = o(d_t^((q + 1)/q))` directly
from `eq:delta` (`δ > q⁻¹ - 1` and `2 + δ ≥ (1 + p)(1 + q)`) via `eq_delta_suffices` and
`oneStep_pbmono` (`L1318–1338`). -/
theorem lemma_unit2_of_eq_delta {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ κ ε q p ζ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    {xBar : H} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hg_deriv : ∀ z : H, HasFDerivAt g (H2 z) z)
    (hDA : HasHolderDerivOn p ζ g H2 {z | fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) z ≤ ε})
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε q)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α)
    (hθ1 : θ ≤ 1) (hδ2 : δ ≤ 2) (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1)
    (hδ1 : δ > q⁻¹ - 1) (hδ2' : 2 + δ ≥ (1 + p) * (1 + q)) :
    let B := TauCeti.subdifferential (innerₗ H) ψ; let r := fun t ↦ fbResNorm g B (x t)
    let d := fun t ↦ Metric.infDist (x t) (solSet g B); let Fstar := TauCeti.compositeObj f ψ xBar
    let s : ℝ := min ((1 + ρ) * q) (min ((1 + p) * q) ((q + p * q - ρ) * (1 + p))) - 1
    0 < s ∧ (∃ t₀ : ℕ, ∀ t ≥ t₀, α t = 1) ∧
      ((fun t ↦ d (t + 1)) =O[atTop] (fun t ↦ d t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo d 0 ∧
      ((fun t ↦ r (t + 1)) =O[atTop] (fun t ↦ r t ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo r 0 ∧
      ((fun t ↦ TauCeti.compositeObj f ψ (x (t + 1)) - Fstar) =O[atTop]
        (fun t ↦ (TauCeti.compositeObj f ψ (x t) - Fstar) ^ (1 + s))) ∧
      Optimization.ConvergesQSuperlinearlyTo (fun t ↦ TauCeti.compositeObj f ψ (x t) - Fstar) 0 :=
  lemma_unit2_aux hψ hconv hlsc hf_conv hf_lip hDA heb htrace hxBar hIneq
    ((lemma_global hψ hconv hlsc hf_lip hg_deriv htrace hθ1 hδ2
      (compositeObj_bddBelow_of_mem_solSet hψ hconv hlsc hf_conv hf_lip hxBar)).imp
      id fun ⟨hr_pos, hr_lim⟩ ↦ ⟨hr_pos, hr_lim, by
    rw [isAlg2Trace_def] at htrace; rcases htrace with ⟨hL, _, _, hν, hρ, hρθ, hc, hCJ, _, _, hstep⟩
    have hDA' := (hasHolderDerivOn_iff).mp hDA; have heb' := (hasHolderErrorBound_iff).mp heb
    obtain ⟨ε_pb, hε_pb, C_p, hC_p, hpb⟩ := oneStep_pbmono hf_lip.continuous_grad
      (MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc) ⟨xBar, hxBar⟩ heb hL.le
      (fun z₁ _ z₂ _ ↦ hf_lip.lipschitz z₁ z₂) hDA hc hρ.1.le hρθ hCJ hν.1 hIneq.2.2
    refine isLittleO_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _) fun c₀ hc₀ ↦
      eventually_le_mul_rpow_of_rpow (C := C_p ^ (2 + δ)) (e₁ := (2 + δ) * min 1 (1 + p - ρ / q))
        (fun _ ↦ Metric.infDist_nonneg) (tendsto_infDist_zero_of_fbResNorm heb hr_lim) (by
          linarith [(eq_delta_suffices hDA'.1 hDA'.2.1 heb'.2.2.1 hIneq).1 hδ1 hδ2',
            show (1 : ℝ) + q⁻¹ = (q + 1) / q by field_simp [heb'.2.2.1.ne']])
        (div_pos (by linarith [heb'.2.2.1]) heb'.2.2.1) hc₀
        ((hr_lim.eventually (Iic_mem_nhds hε_pb.1)).mono fun t ht_r ↦ ?_)
    have hc := (hstep t).1; rw [isSubprobCandidate_def] at hc
    exact (Real.rpow_le_rpow (norm_nonneg _) (hpb (hr_pos t) ht_r hc.2.1 hc.2.2.1
      (hc.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hν.1)))
      (by linarith : 0 ≤ 2 + δ)).trans_eq (by rw [Real.mul_rpow hC_p
        (Real.rpow_nonneg Metric.infDist_nonneg _), ← Real.rpow_mul Metric.infDist_nonneg,
        mul_comm (min 1 (1 + p - ρ / q)) (2 + δ)])⟩)

end Algorithm2UnitStep

section CorollaryUnit3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Eventual unit step size acceptance and Q-superlinear convergence for arbitrary fast update
directions when `q = 1` (`cor:unit3`, `eq:fast_cand`, `L1510–1535`). -/
theorem cor_unit3 {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L β γ κ ε δ : ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous ψ) (hf_conv : ConvexOn ℝ univ f)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (heb : HasHolderErrorBound g (TauCeti.subdifferential (innerₗ H) ψ) κ ε 1)
    {xBar : H} (hxBar : xBar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ))
    (hδ : 0 < δ) {x xtilde : ℕ → H} {α : ℕ → ℝ} (hx0 : ψ (x 0) ≠ ⊤)
    (hstep : ∀ t : ℕ, (xtilde t - x t = 0 → α t = 1 ∧ x (t + 1) = x t) ∧
      (xtilde t - x t ≠ 0 → α t = β ^ alg2BacktrackExp f g ψ L β γ δ (x t) (xtilde t - x t) ∧
        x (t + 1) = TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) (x t + α t • (xtilde t - x t))))
    (hxd_o : (fun t ↦ Metric.infDist (xtilde t)
      (solSet g (TauCeti.subdifferential (innerₗ H) ψ))) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g (TauCeti.subdifferential (innerₗ H) ψ))))
    (hxr_o : (fun t ↦ fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (xtilde t)) =o[atTop]
      (fun t ↦ fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t)))
    (hp_o : (fun t ↦ ‖xtilde t - x t‖ ^ (2 + δ)) =o[atTop]
      (fun t ↦ Metric.infDist (x t) (solSet g (TauCeti.subdifferential (innerₗ H) ψ)) ^ 2)) :
    let B := TauCeti.subdifferential (innerₗ H) ψ; let S := solSet g B
    let r := fun z ↦ fbResNorm g B z; let d := fun z ↦ Metric.infDist z S
    let Fstar := TauCeti.compositeObj f ψ xBar
    (∀ᶠ t in atTop, α t = 1) ∧ ((fun t ↦ d (x (t + 1))) =o[atTop] (fun t ↦ d (x t))) ∧
      ((fun t ↦ r (x (t + 1))) =o[atTop] (fun t ↦ r (x t))) ∧
      ((fun t ↦ TauCeti.compositeObj f ψ (x (t + 1)) - Fstar) =o[atTop]
        (fun t ↦ TauCeti.compositeObj f ψ (x t) - Fstar)) := by
  intro B S r d Fstar; have hB := MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
  have hψ' : TauCeti.IsProper ψ := TauCeti.isProper_iff.mpr ⟨hψ.ne_bot, hψ.exists_ne_top⟩
  have hτ_pos := toNNReal_inv_pos hL
  have hd_lim : Tendsto (fun t ↦ d (x t)) atTop (𝓝 0) :=
    Metric.tendsto_atTop.mpr fun η hη ↦ eventually_atTop.mp <| by
      have hc0 : 0 < (1 / 2 : ℝ) ^ (2 + δ) * (η / 2) ^ δ := by positivity
      filter_upwards [eventually_le_of_isLittleO (fun _ ↦ Metric.infDist_nonneg) hxd_o
          (half_pos one_pos),
        eventually_le_of_isLittleO (fun _ ↦ sq_nonneg _) hp_o hc0] with t hxd hp
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
      have htri : d (x t) ≤ d (xtilde t) + ‖xtilde t - x t‖ := by
        simpa [d, dist_eq_norm, norm_sub_rev] using
          Metric.infDist_le_infDist_add_dist (x := x t) (y := xtilde t) (s := S)
      have hhalf : (1 / 2 : ℝ) * d (x t) ≤ ‖xtilde t - x t‖ := by
        dsimp [d] at hxd htri; linarith only [hxd, htri]
      have hpow : d (x t) ^ (2 + δ) ≤ (η / 2) ^ δ * d (x t) ^ 2 := by
        have h1 := (Real.rpow_le_rpow (mul_nonneg (by norm_num) Metric.infDist_nonneg) hhalf
          (by linarith only [hδ] : 0 ≤ 2 + δ)).trans hp
        rw [Real.mul_rpow (by norm_num) Metric.infDist_nonneg] at h1
        exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) (by positivity)
      rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x t) (s := S)) with hd0 | hdpos
      · exact lt_of_eq_of_lt hd0.symm hη
      · have h_eq : d (x t) ^ (2 + δ) = d (x t) ^ δ * d (x t) ^ 2 := by
          rw [Real.rpow_add hdpos, Real.rpow_two, mul_comm]
        exact lt_of_le_of_lt ((Real.rpow_le_rpow_iff hdpos.le (half_pos hη).le hδ).mp
          (le_of_mul_le_mul_right (h_eq ▸ hpow) (sq_pos_of_pos hdpos))) (half_lt_self hη)
  have hψ_top : ∀ t : ℕ, ψ (x t) ≠ ⊤ := Nat.rec hx0 fun t ih ↦ by
    by_cases hp0 : xtilde t - x t = 0
    · exact ((hstep t).1 hp0).2 ▸ ih
    · rw [((hstep t).2 hp0).2]; exact TauCeti.apply_proxGradStep_ne_top g hψ' hlsc hconv hτ_pos _
  have hr_le_d : ∀ t : ℕ, r (x t) ≤ (L + 2) * d (x t) := fun t ↦
    fbResNorm_le_mul_infDist hB ⟨xBar, hxBar⟩ hL.le fun z _ ↦ hf_lip.lipschitz (x t) z
  have hxr_o_d : (fun t ↦ r (xtilde t)) =o[atTop] (fun t ↦ d (x t)) := hxr_o.trans_isBigO
    (isBigO_of_eventually_le (L + 2) (fun _ ↦ fbResNorm_nonneg _ _ _)
      (fun _ ↦ Metric.infDist_nonneg) (Eventually.of_forall hr_le_d))
  let xbar : ℕ → H := fun t ↦ TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) (xtilde t)
  have hxb_nn : ∀ t, 0 ≤ TauCeti.compositeObj f ψ (xbar t) - Fstar := fun t ↦
    compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxBar
      (TauCeti.apply_proxGradStep_ne_top g hψ' hlsc hconv hτ_pos (xtilde t))
  have hF_xb_o : (fun t ↦ TauCeti.compositeObj f ψ (xbar t) - Fstar) =o[atTop]
      (fun t ↦ d (x t) ^ 2) := isLittleO_of_nonneg hxb_nn (fun _ ↦ sq_nonneg _) fun c₀ hc₀ ↦ by
    filter_upwards [eventually_le_of_isLittleO (fun _ ↦ mul_nonneg Metric.infDist_nonneg
      Metric.infDist_nonneg) (hxr_o_d.mul hxd_o) (div_pos hc₀ (by positivity : 0 < max 1 L))]
      with t ht
    exact ((compositeObj_proxGradStep_sub_le_max_mul hψ hconv hlsc hf_conv hf_lip hL hxBar
      (xtilde t)).trans_eq (mul_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left ht
      (by positivity)).trans_eq (by dsimp [d, S, B]; rw [← mul_assoc,
        mul_div_cancel₀ _ (by positivity), sq]))
  obtain ⟨hδ_gr, hκ₂, hgrowth⟩ :=
    compositeObj_growth_of_holderErrorBound hψ hconv hlsc hf_conv hf_lip hxBar heb
  let δ₁ : ℝ := (2 / 3 : ℝ) * (ε / (L + 2)); let κ₂ : ℝ := (1 / 2 : ℝ) * (1 / (2 * κ)) ^ (1 / 1 : ℝ)
  change 0 < δ₁ at hδ_gr; change 0 < κ₂ at hκ₂
  have hF_lb : ∀ᶠ t in atTop, κ₂ * d (x t) ^ 2 ≤ TauCeti.compositeObj f ψ (x t) - Fstar :=
    (hd_lim.eventually (Iic_mem_nhds hδ_gr)).mono fun t ht ↦ by
      simpa only [Real.rpow_two, show ((1 + (1 : ℝ)) / 1) = 2 by norm_num] using
        hgrowth (x t) (hψ_top t) ht
  have hF_xb_small : ∀ᶠ t in atTop,
      TauCeti.compositeObj f ψ (xbar t) - Fstar ≤ (κ₂ / 4) * d (x t) ^ 2 :=
    eventually_le_of_isLittleO (fun _ ↦ sq_nonneg _) hF_xb_o (by linarith [hκ₂])
  have hp_γ : ∀ᶠ t in atTop, γ * ‖xtilde t - x t‖ ^ (2 + δ) ≤ (κ₂ / 4) * d (x t) ^ 2 := by
    have hden : 0 < |γ| + 1 := (by positivity)
    exact (eventually_le_of_isLittleO (fun _ ↦ sq_nonneg _) hp_o
      (div_pos (by linarith [hκ₂] : 0 < κ₂ / 4) hden)).mono fun t ht ↦ (mul_le_mul_of_nonneg_right
        ((le_abs_self γ).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity)).trans ((mul_le_mul_of_nonneg_left ht hden.le).trans_eq
        (by rw [← mul_assoc, mul_div_cancel₀ _ hden.ne']))
  have hunit_ev : ∀ᶠ t in atTop, α t = 1 ∧
      (xtilde t - x t = 0 → x (t + 1) = x t) ∧ (xtilde t - x t ≠ 0 → x (t + 1) = xbar t) := by
    filter_upwards [hF_xb_small, hF_lb, hp_γ] with t hbar hlb hp
    by_cases hp0 : xtilde t - x t = 0
    · exact ⟨((hstep t).1 hp0).1, fun _ ↦ ((hstep t).1 hp0).2, fun h ↦ absurd hp0 h⟩
    · obtain ⟨hα, hx⟩ := (hstep t).2 hp0
      have hpos_d : 0 ≤ (κ₂ / 2) * d (x t) ^ 2 := mul_nonneg (half_pos hκ₂).le (sq_nonneg _)
      have hα1 : α t = 1 := by
        rw [hα, alg2BacktrackExp_eq_zero (by dsimp [xbar] at hbar; linarith), pow_zero]
      exact ⟨hα1, fun h ↦ absurd h hp0, fun _ ↦ by rw [hx, hα1, one_smul, add_sub_cancel]⟩
  have hbranch_ev : ∀ᶠ t in atTop,
      (d (x t) = 0 → x (t + 1) = x t) ∧ (0 < d (x t) → x (t + 1) = xbar t) := by
    filter_upwards [hunit_ev, eventually_le_of_isLittleO (fun _ ↦ sq_nonneg _) hp_o zero_lt_one,
      eventually_le_of_isLittleO (fun _ ↦ Metric.infDist_nonneg) hxd_o (half_pos one_pos)]
      with t hu hp1 hxd_half
    refine ⟨fun hd0 ↦ hu.2.1 (norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _)
        (by positivity : 2 + δ ≠ 0)).mp (le_antisymm (by dsimp only [d, S, B] at hd0; simpa
          [hd0] using hp1) (by positivity)))),
      fun _ ↦ hu.2.2 fun h0 ↦ by rw [sub_eq_zero.mp h0] at hxd_half; linarith⟩
  have hF_nn : ∀ k, 0 ≤ TauCeti.compositeObj f ψ (x k) - Fstar := fun k ↦
    compositeObj_sub_nonneg_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt hxBar (hψ_top k)
  refine ⟨hunit_ev.mono fun t ht ↦ ht.1, isLittleO_of_nonneg (fun _ ↦ Metric.infDist_nonneg)
      (fun _ ↦ Metric.infDist_nonneg) fun c₀ hc₀ ↦ ?_, isLittleO_of_nonneg
      (fun _ ↦ fbResNorm_nonneg _ _ _) (fun _ ↦ fbResNorm_nonneg _ _ _) fun c₀ hc₀ ↦ ?_,
    isLittleO_of_nonneg (fun t ↦ hF_nn (t + 1)) hF_nn fun c₀ hc₀ ↦ ?_⟩
  · filter_upwards [hbranch_ev, eventually_le_of_isLittleO (fun _ ↦ Metric.infDist_nonneg) hxd_o
      hc₀] with t hb hxd
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x t) (s := S)) with h0 | hdpos
    · dsimp only [d]; rw [hb.1 h0.symm, ← h0, mul_zero]
    · rw [hb.2 hdpos]; exact (infDist_proxGradStep_le hψ hconv hlsc hf_conv hf_lip hL _).trans hxd
  · let C_R : ℝ := 1 + (2 + L) * max 1 L / L; have hCR : 0 < C_R := by positivity
    filter_upwards [hbranch_ev, eventually_le_of_isLittleO (fun _ ↦ fbResNorm_nonneg _ _ _) hxr_o
      (div_pos hc₀ hCR)] with t hb hxr
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x t) (s := S)) with h0 | hdpos
    · rw [hb.1 h0.symm, le_antisymm ((hr_le_d t).trans_eq (by dsimp [d]; rw [← h0, mul_zero]))
        (fbResNorm_nonneg _ _ _), mul_zero]
    · rw [hb.2 hdpos]; exact (fbResNorm_proxGradStep_le hψ hconv hlsc hf_lip hL _).trans
        ((mul_le_mul_of_nonneg_left hxr hCR.le).trans_eq (by rw [← mul_assoc,
          mul_div_cancel₀ _ hCR.ne']))
  · filter_upwards [hbranch_ev, hF_lb, eventually_le_of_isLittleO (fun _ ↦ sq_nonneg _) hF_xb_o
      (mul_pos hc₀ hκ₂)] with t hb hlb hxb
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x t) (s := S)) with h0 | hdpos
    · rw [hb.1 h0.symm, compositeObj_eq_of_mem_solSet hψ hconv hlsc hf_conv hf_lip.hasFDerivAt
        (mem_solSet_of_infDist_eq_zero hf_lip.continuous_grad hB ⟨xBar, hxBar⟩ h0.symm) hxBar,
        sub_self, mul_zero]
    · rw [hb.2 hdpos]; exact (hxb.trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left hlb hc₀.le)

end CorollaryUnit3

end Papers.arxiv_2602_10470
