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

public import Papers.arxiv_2602_10470.Defs
public import Papers.arxiv_2602_10470.VariationalTools

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Global Convergence and Line-Search Theory for Algorithm 2

Global convergence analysis for the monotone backtracking proximal Newton method (`alg:newton2`,
Section 3 of `arXiv:2602.10470`):

- Effective-domain preservation (`alg2_psi_ne_top`) and finite backtracking termination with strict
  objective decrease (`alg2_backtrack_terminates`).
- Uniform Armijo step-size lower bound (`lemma_ls`, `eq:lsbound`).
- Global residual convergence `r(x_t) → 0` or finite termination at a stationary point
  (`lemma_global`, `eq:globalconv`), handling `δ = 0` directly and `0 < δ ≤ 2` via `𝒦₁`,
  `𝒦₂ₐ`, `𝒦₂ᵦ`, together with cluster-point optimality (`alg2_mapClusterPt_mem_solSet`).
- Sufficient conditions on the line-search exponent `δ` (`eq_delta_suffices`, `eq:so1`, `eq:delta`,
  showing `δ = 2` suffices whenever `q ≤ 1`).

## Main declarations

- `psi_xtilde_ne_top_of_subprobCandidate`, `alg2_psi_ne_top`, `alg2_backtrack_terminates`
- `lemma_ls`, `fbResNorm_eq_zero_of_xtilde_eq`, `lemma_global`
- `alg2_tendsto_fbResNorm_zero`, `alg2_mapClusterPt_mem_solSet`, `alg2_clusterPt_mem_solSet`
- `eq_delta_suffices`, `eq_so1_of_delta_two`

## Source correspondence

- `degeneratePN_new.tex` (`arXiv:2602.10470`, `CC BY 4.0`):
  Section 3 (`L1117–1338`, `lemma:ls`, `eq:lsbound`, `lemma:global`, `eq:globalconv`, `eq:so1`,
  `eq:delta`) and Appendix B (`lem:rtbound`).

## Formalization Notes

None in this module (handling `δ = 0` directly avoids the empty-lower-bound step on `𝒦₂ᵦ`).
-/

public section

namespace Papers.arxiv_2602_10470

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

section DomainAndLineSearch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma psi_line_ne_top_and_toReal_le {ψ : H → EReal}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) {xt xtilde : H} (hxt : ψ xt ≠ ⊤)
    (hxtilde : ψ xtilde ≠ ⊤) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ψ (xt + a • (xtilde - xt)) ≠ ⊤ ∧
      (ψ (xt + a • (xtilde - xt))).toReal ≤
        (1 - a) * (ψ xt).toReal + a * (ψ xtilde).toReal := by
  have hcomb : xt + a • (xtilde - xt) = (1 - a) • xt + a • xtilde := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hle := TauCeti.le_coe_of_convex_epigraph hconv hxt hxtilde (sub_nonneg.mpr ha1) ha0
    (sub_add_cancel 1 a)
  rw [← hcomb] at hle
  have hne : ψ (xt + a • (xtilde - xt)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hreal := EReal.toReal_le_toReal hle (hψ.ne_bot _) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hreal
  exact ⟨hne, hreal⟩

private lemma compositeObj_line_le_of_subprobCandidate {f : H → ℝ} {g : H → H}
    {H2 : H → H →L[ℝ] H} {ψ : H → EReal} {L c ρ θ C_J ν : ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hf_lip : TauCeti.HasLipschitzGrad L f g) {xt xtilde : H} {Jt : H →L[ℝ] H}
    (hxt : ψ xt ≠ ⊤) (hcand : IsSubprobCandidate g ψ H2 c ρ θ C_J ν xt xtilde Jt)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    let ptilde := xtilde - xt
    let μt := c * fbResNorm g B xt ^ ρ
    ψ (xt + a • ptilde) ≠ ⊤ ∧
      TauCeti.compositeObj f ψ (xt + a • ptilde) ≤
        TauCeti.compositeObj f ψ xt +
          (‖ptilde‖ ^ 2 / 2) * (a ^ 2 * L - a * μt) := by
  intro B ptilde μt
  rw [isSubprobCandidate_def] at hcand
  let Ht : H →L[ℝ] H := μt • ContinuousLinearMap.id ℝ H + Jt
  have hquad : erealSubprobQuad g ψ Ht xt xtilde ≤ erealSubprobQuad g ψ Ht xt xt :=
    hcand.2.2.2.1
  obtain ⟨hxtilde_top, hsub_quad⟩ :=
    inner_add_psi_sub_le_of_subprobQuad (hψ.ne_bot xtilde) (hψ.ne_bot xt) hxt hquad
  obtain ⟨hy_top, hψ_le⟩ := psi_line_ne_top_and_toReal_le hψ hconv hxt hxtilde_top ha0 ha1
  have hf_quad := hf_lip.apply_le_add_inner_add_div_norm_sq xt (xt + a • ptilde)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ha0, mul_pow] at hf_quad
  have hJ_psd : 0 ≤ ⟪ptilde, Jt ptilde⟫_ℝ := hcand.2.1 ptilde
  have hHt_inner : μt * ‖ptilde‖ ^ 2 ≤ ⟪Ht ptilde, ptilde⟫_ℝ := by
    have heq : ⟪Ht ptilde, ptilde⟫_ℝ = μt * ‖ptilde‖ ^ 2 + ⟪ptilde, Jt ptilde⟫_ℝ := by
      simp only [Ht, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm (Jt ptilde) ptilde]
    linarith
  have hdesc_lin : ⟪g xt, ptilde⟫_ℝ + (ψ xtilde).toReal - (ψ xt).toReal ≤
      -(1 / 2 : ℝ) * (μt * ‖ptilde‖ ^ 2) := by
    have hmul : -(1 / 2 : ℝ) * ⟪Ht ptilde, ptilde⟫_ℝ ≤ -(1 / 2 : ℝ) * (μt * ‖ptilde‖ ^ 2) := by
      linarith
    exact hsub_quad.trans hmul
  have hmul_a : a * (⟪g xt, ptilde⟫_ℝ + (ψ xtilde).toReal - (ψ xt).toReal) ≤
      a * (-(1 / 2 : ℝ) * (μt * ‖ptilde‖ ^ 2)) := mul_le_mul_of_nonneg_left hdesc_lin ha0
  refine ⟨hy_top, ?_⟩
  simp only [TauCeti.compositeObj_def]
  linarith

/-- Any candidate `xtilde` satisfying the quadratic-model decrease condition `eq:stop` at a point
`xt` with `ψ xt ≠ ⊤` also satisfies `ψ xtilde ≠ ⊤`. -/
theorem psi_xtilde_ne_top_of_subprobCandidate {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {c ρ θ C_J ν : ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ) {xt xtilde : H}
    {Jt : H →L[ℝ] H} (hxt : ψ xt ≠ ⊤)
    (hcand : IsSubprobCandidate g ψ H2 c ρ θ C_J ν xt xtilde Jt) :
    ψ xtilde ≠ ⊤ := by
  rw [isSubprobCandidate_def] at hcand
  exact (inner_add_psi_sub_le_of_subprobQuad (hψ.ne_bot xtilde) (hψ.ne_bot xt) hxt
    hcand.2.2.2.1).1

/-- Under the stopping rule `eq:stop` (`ν < 1`), `xtilde - xt = 0` forces `r(xt) = 0`. -/
theorem fbResNorm_eq_zero_of_xtilde_eq {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {c ρ θ C_J ν : ℝ} (hν : ν < 1) {xt xtilde : H} {Jt : H →L[ℝ] H}
    (hcand : IsSubprobCandidate g ψ H2 c ρ θ C_J ν xt xtilde Jt)
    (hp : xtilde - xt = 0) :
    fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) xt = 0 := by
  let B := TauCeti.subdifferential (innerₗ H) ψ
  have hxeq : xtilde = xt := sub_eq_zero.mp hp
  rw [isSubprobCandidate_def] at hcand
  have hle := hcand.2.2.2.2
  rw [hxeq, inexactResNorm_self] at hle
  have hr_nn : 0 ≤ fbResNorm g B xt := fbResNorm_nonneg g B xt
  have hmin_nn : 0 ≤ min (fbResNorm g B xt ^ (1 + ρ)) (fbResNorm g B xt) :=
    le_min (Real.rpow_nonneg hr_nn _) hr_nn
  rcases le_total ν 0 with hν0 | hν0
  · exact le_antisymm (hle.trans (mul_nonpos_of_nonpos_of_nonneg hν0 hmin_nn)) hr_nn
  · have hle' : fbResNorm g B xt ≤ ν * fbResNorm g B xt :=
      hle.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hν0)
    have hmul : (1 - ν) * fbResNorm g B xt ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hν)) hr_nn

section Complete

variable [CompleteSpace H]

private lemma armijo_sufficient_of_le {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {ψ : H → EReal} {L γ c ρ θ C_J ν δ : ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hγ : 0 < γ)
    {xt xtilde : H} {Jt : H →L[ℝ] H} (hxt : ψ xt ≠ ⊤)
    (hcand : IsSubprobCandidate g ψ H2 c ρ θ C_J ν xt xtilde Jt)
    (hp_ne : xtilde - xt ≠ 0) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ha_le :
      let B := TauCeti.subdifferential (innerₗ H) ψ
      let μt := c * fbResNorm g B xt ^ ρ
      a ≤ μt * (L + 2 * γ * ‖xtilde - xt‖ ^ δ)⁻¹) :
    let ptilde := xtilde - xt
    let y := xt + a • ptilde
    let xbar := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y
    TauCeti.compositeObj f ψ xbar ≤
      TauCeti.compositeObj f ψ xt - γ * a ^ 2 * ‖ptilde‖ ^ (2 + δ) := by
  intro ptilde y xbar
  let B := TauCeti.subdifferential (innerₗ H) ψ
  let μt := c * fbResNorm g B xt ^ ρ
  obtain ⟨hy_top, hline⟩ :=
    compositeObj_line_le_of_subprobCandidate hψ hconv hf_lip hxt hcand ha0 ha1
  have hpg : TauCeti.compositeObj f ψ xbar ≤ TauCeti.compositeObj f ψ y :=
    compositeObj_proxGradStep_le_self hψ hconv hlsc hf_lip hL hy_top
  have hp_pos : 0 < ‖ptilde‖ := norm_pos_iff.mpr hp_ne
  have hden_pos : 0 < L + 2 * γ * ‖ptilde‖ ^ δ := by positivity
  have ha_mul : a * (L + 2 * γ * ‖ptilde‖ ^ δ) ≤ μt := (le_mul_inv_iff₀ hden_pos).mp ha_le
  have hquad_le : a ^ 2 * L - a * μt ≤ -2 * γ * a ^ 2 * ‖ptilde‖ ^ δ := by
    have h1 : a * L - μt ≤ -(2 * γ * a * ‖ptilde‖ ^ δ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ha0
    linarith
  have hmul_p : (‖ptilde‖ ^ 2 / 2) * (a ^ 2 * L - a * μt) ≤
      (‖ptilde‖ ^ 2 / 2) * (-2 * γ * a ^ 2 * ‖ptilde‖ ^ δ) :=
    mul_le_mul_of_nonneg_left hquad_le (by positivity)
  have hrpow : ‖ptilde‖ ^ (2 + δ) = ‖ptilde‖ ^ 2 * ‖ptilde‖ ^ δ := by
    rw [Real.rpow_add hp_pos, Real.rpow_two]
  have hrhs_eq : (‖ptilde‖ ^ 2 / 2) * (-2 * γ * a ^ 2 * ‖ptilde‖ ^ δ) =
      -(γ * a ^ 2 * ‖ptilde‖ ^ (2 + δ)) := by
    rw [hrpow]; ring
  linarith

/-- Every iterate `x t` generated by Algorithm 2 remains in the effective domain of `ψ`
(`ψ (x t) ≠ ⊤`). -/
theorem alg2_psi_ne_top {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α) :
    ∀ t : ℕ, ψ (x t) ≠ ⊤ := by
  rw [isAlg2Trace_def] at htrace
  rcases htrace with ⟨hL, _, _, _, _, _, _, _, _, hx0, hstep⟩
  have hψ' : TauCeti.IsProper ψ := TauCeti.isProper_iff.mpr ⟨hψ.ne_bot, hψ.exists_ne_top⟩
  have hτ : (0 : ℝ≥0) < Real.toNNReal L⁻¹ := by
    change (0 : ℝ) < (Real.toNNReal L⁻¹ : ℝ)
    rw [Real.coe_toNNReal L⁻¹ (inv_pos.mpr hL).le]
    exact inv_pos.mpr hL
  intro t
  induction t with
  | zero => exact hx0
  | succ t ih =>
    by_cases hterm : xtilde t - x t = 0 ∨
        fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t) = 0
    · rw [((hstep t).2.1 hterm).2]; exact ih
    · rw [((hstep t).2.2 hterm).2]
      exact TauCeti.apply_proxGradStep_ne_top g hψ' hlsc hconv hτ _

/-- Backtracking termination and sufficient decrease in Algorithm 2 (`eq:newarmijo`): at any
iteration `t` with `p̃_t ≠ 0` and `r(x_t) > 0`, a finite integer `m` satisfies the sufficient
decrease criterion, and hence `F(x_{t+1}) ≤ F(x_t) - γ α_t^2 ‖p̃_t‖^(2 + δ)`. -/
theorem alg2_backtrack_terminates {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α) {t : ℕ}
    (hp_ne : xtilde t - x t ≠ 0)
    (hr_pos : 0 < fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t)) :
    (∃ m : ℕ,
      let a := β ^ m
      let y := x t + a • (xtilde t - x t)
      let xbar := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y
      TauCeti.compositeObj f ψ xbar ≤
        TauCeti.compositeObj f ψ (x t) - γ * a ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)) ∧
    TauCeti.compositeObj f ψ (x (t + 1)) ≤
      TauCeti.compositeObj f ψ (x t) - γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) := by
  have hxt_top : ψ (x t) ≠ ⊤ := alg2_psi_ne_top hψ hconv hlsc htrace t
  rw [isAlg2Trace_def] at htrace
  rcases htrace with ⟨hL, hβ, hγ, _, hρ, _, hc, _, hδ, _, hstep⟩
  let B := TauCeti.subdifferential (innerₗ H) ψ
  let ptilde := xtilde t - x t
  let μt := c * fbResNorm g B (x t) ^ ρ
  have hμt_pos : 0 < μt := mul_pos hc (Real.rpow_pos_of_pos hr_pos ρ)
  have hden_pos : 0 < L + 2 * γ * ‖ptilde‖ ^ δ := by positivity [hγ.1]
  have hthr_pos : 0 < μt * (L + 2 * γ * ‖ptilde‖ ^ δ)⁻¹ := mul_pos hμt_pos (inv_pos.mpr hden_pos)
  have hlim : Tendsto (fun m : ℕ ↦ β ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2
  obtain ⟨m, hm⟩ := (hlim.eventually (Iio_mem_nhds hthr_pos)).exists
  have hm_armijo := armijo_sufficient_of_le (δ := δ) hψ hconv hlsc hf_lip hL hγ.1 hxt_top
    (hstep t).1 hp_ne (pow_nonneg hβ.1.le m) (pow_le_one₀ hβ.1.le hβ.2.le) hm.le
  have hex : ∃ m : ℕ,
      let a := β ^ m
      let y := x t + a • (xtilde t - x t)
      let xbar := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) y
      TauCeti.compositeObj f ψ xbar ≤
        TauCeti.compositeObj f ψ (x t) - γ * a ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) := ⟨m, hm_armijo⟩
  have hnot : ¬ (xtilde t - x t = 0 ∨ fbResNorm g B (x t) = 0) :=
    fun h ↦ h.elim hp_ne hr_pos.ne'
  obtain ⟨hα_eq, hx_eq⟩ := (hstep t).2.2 hnot
  have hfind := Nat.find_spec hex
  have hmt_eq : alg2BacktrackExp f g ψ L β γ δ (x t) ptilde = Nat.find hex := by
    rw [alg2BacktrackExp_def]; dsimp only [ptilde]; rw [dite_eq_left hex]
  refine ⟨hex, ?_⟩
  rw [hx_eq, hα_eq, hmt_eq]
  exact hfind

/-- Lower bound on the accepted step size in Algorithm 2 (`lemma:ls`, `eq:lsbound`, `L1125–1177`).
-/
theorem lemma_ls {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α) (t : ℕ) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    α t = 1 ∨
      α t ≥ β * (c * fbResNorm g B (x t) ^ ρ) *
        (L + 2 * γ * ‖xtilde t - x t‖ ^ δ)⁻¹ := by
  intro B
  have htr := htrace
  rw [isAlg2Trace_def] at htr
  by_cases hterm : xtilde t - x t = 0 ∨ fbResNorm g B (x t) = 0
  · exact Or.inl ((htr.2.2.2.2.2.2.2.2.2.2 t).2.1 hterm).1
  · have hxt_top : ψ (x t) ≠ ⊤ := alg2_psi_ne_top hψ hconv hlsc htrace t
    obtain ⟨hex, _⟩ := alg2_backtrack_terminates hψ hconv hlsc hf_lip htrace
      (fun h ↦ hterm (Or.inl h)) (lt_of_le_of_ne (fbResNorm_nonneg _ _ _)
        (fun h ↦ hterm (Or.inr h.symm)))
    rcases htr with ⟨hL, hβ, hγ, _, hρ, _, hc, _, hδ, _, hstep⟩
    obtain ⟨hα_eq, _⟩ := (hstep t).2.2 hterm
    have hmt_eq : alg2BacktrackExp f g ψ L β γ δ (x t) (xtilde t - x t) = Nat.find hex := by
      rw [alg2BacktrackExp_def, dite_eq_left hex]
    rw [hmt_eq] at hα_eq
    rcases eq_or_ne (Nat.find hex) 0 with h0 | hne
    · left; rw [hα_eq, h0, pow_zero]
    · right
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have hk_lt : k < Nat.find hex := by omega
      have hfail := Nat.find_min hex hk_lt
      have hnot_le : ¬ (β ^ k ≤
          (c * fbResNorm g B (x t) ^ ρ) * (L + 2 * γ * ‖xtilde t - x t‖ ^ δ)⁻¹) := by
        intro hle
        exact hfail (armijo_sufficient_of_le (δ := δ) hψ hconv hlsc hf_lip hL hγ.1 hxt_top
          (hstep t).1 (fun h ↦ hterm (Or.inl h)) (pow_nonneg hβ.1.le k)
          (pow_le_one₀ hβ.1.le hβ.2.le) hle)
      have hgt := lt_of_not_ge hnot_le
      have hmul := mul_lt_mul_of_pos_left hgt hβ.1
      rw [hα_eq, hk, pow_succ']
      linarith

end Complete

end DomainAndLineSearch

section GlobalConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sum_range_sub_succ (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (u i - u (i + 1)) = u 0 - u n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma rpow_le_mul_of_ge {r ε₀ e : ℝ} (hε₀ : 0 < ε₀) (hr : ε₀ ≤ r) (he : e ≤ 1) :
    r ^ e ≤ ε₀ ^ (e - 1) * r := by
  have hr_pos : 0 < r := hε₀.trans_le hr
  have he1 : r ^ (e - 1) ≤ ε₀ ^ (e - 1) :=
    Real.rpow_le_rpow_of_nonpos hε₀ hr (sub_nonpos.mpr he)
  calc r ^ e = r ^ (e - 1 + 1) := by ring_nf
    _ = r ^ (e - 1) * r := by rw [Real.rpow_add hr_pos, Real.rpow_one]
    _ ≤ ε₀ ^ (e - 1) * r := mul_le_mul_of_nonneg_right he1 hr_pos.le

private lemma alg2_step_lower_bound {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H}
    {ψ : H → EReal} {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H}
    {α : ℕ → ℝ} (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hg_deriv : ∀ z, HasFDerivAt g (H2 z) z)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α)
    (hθ1 : θ ≤ 1) (hδ2 : δ ≤ 2) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ lb > 0, ∀ t : ℕ,
      let B := TauCeti.subdifferential (innerₗ H) ψ
      ε₀ ≤ fbResNorm g B (x t) →
      lb ≤ α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) := by
  have hB : MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) ψ) :=
    MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc
  have htrace' := htrace
  rw [isAlg2Trace_def] at htrace
  rcases htrace with ⟨hL, hβ, hγ, hν, hρ, hρθ, hc, hCJ, hδ0, _, hstep⟩
  let M₀ : ℝ := (L + 2) * ε₀⁻¹ + c * ε₀ ^ (ρ - 1) + C_J * ε₀ ^ (θ - 1)
  have hM₀ : 0 < M₀ := by positivity
  let p₀ : ℝ := (1 - ν) / M₀
  have hp₀ : 0 < p₀ := div_pos (sub_pos.mpr hν.2) hM₀
  let μ₀ : ℝ := c * ε₀ ^ ρ
  have hμ₀ : 0 < μ₀ := mul_pos hc (Real.rpow_pos_of_pos hε₀ ρ)
  let lb : ℝ := if δ = 0 then
      min (p₀ ^ 2) (β ^ 2 * μ₀ ^ 2 * p₀ ^ 2 / (L + 2 * γ) ^ 2)
    else
      min (p₀ ^ (2 + δ))
        (min (β ^ 2 * μ₀ ^ 2 * p₀ ^ (2 + δ) / (2 * L) ^ 2)
          (β ^ 2 * μ₀ ^ 2 * p₀ ^ (2 - δ) / (16 * γ ^ 2)))
  have hlb_pos : 0 < lb := by
    dsimp only [lb]
    split_ifs
    · exact lt_min (by positivity) (by positivity [hβ.1, hγ.1])
    · exact lt_min (Real.rpow_pos_of_pos hp₀ _)
        (lt_min (by positivity [hβ.1, Real.rpow_pos_of_pos hp₀ (2 + δ)])
          (by positivity [hβ.1, hγ.1, Real.rpow_pos_of_pos hp₀ (2 - δ)]))
  refine ⟨lb, hlb_pos, fun t hrt_ge ↦ ?_⟩
  let B := TauCeti.subdifferential (innerₗ H) ψ
  let rt := fbResNorm g B (x t)
  let ptilde := xtilde t - x t
  let μt := c * rt ^ ρ
  let Ht := μt • ContinuousLinearMap.id ℝ H + J t
  have hrt_pos : 0 < rt := hε₀.trans_le hrt_ge
  have hH2_le : ‖H2 (x t)‖ ≤ L := norm_fderiv_le_of_lipschitz_nhds hf_lip.nonneg
    (hg_deriv (x t)) (Eventually.of_forall fun y ↦ hf_lip.lipschitz y (x t))
  have hcand := (hstep t).1
  rw [isSubprobCandidate_def] at hcand
  have hJ_err : ‖J t - H2 (x t)‖ ≤ C_J * rt ^ θ := hcand.2.2.1
  have hJ_le : ‖J t‖ ≤ L + C_J * rt ^ θ := by
    have htri : ‖J t‖ ≤ ‖J t - H2 (x t)‖ + ‖H2 (x t)‖ := by
      simpa using norm_add_le (J t - H2 (x t)) (H2 (x t))
    linarith
  have hμt_nn : 0 ≤ μt := by positivity [hrt_pos.le]
  have hHt_le : ‖Ht‖ ≤ L + μt + C_J * rt ^ θ := by
    have hid : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖Ht‖ ≤ ‖μt • ContinuousLinearMap.id ℝ H‖ + ‖J t‖ := norm_add_le _ _
      _ ≤ μt * 1 + (L + C_J * rt ^ θ) := by
          rw [norm_smul, Real.norm_of_nonneg hμt_nn]; gcongr
      _ = L + μt + C_J * rt ^ θ := by ring
  have hstop : inexactResNorm B Ht g (x t) (xtilde t) ≤ ν * rt :=
    hcand.2.2.2.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hν.1)
  have hrt_bd := fbResNorm_le_norm_sub_of_stop hB hstop
  have h1_le : 1 ≤ ε₀⁻¹ * rt := by
    rw [inv_mul_eq_div, one_le_div hε₀]
    exact hrt_ge
  have hρ_le : rt ^ ρ ≤ ε₀ ^ (ρ - 1) * rt := rpow_le_mul_of_ge hε₀ hrt_ge hρ.2
  have hθ_le : rt ^ θ ≤ ε₀ ^ (θ - 1) * rt := rpow_le_mul_of_ge hε₀ hrt_ge hθ1
  have hHt2_le : ‖Ht‖ + 2 ≤ M₀ * rt := by
    calc ‖Ht‖ + 2 ≤ (L + 2) * 1 + c * rt ^ ρ + C_J * rt ^ θ := by linarith
      _ ≤ (L + 2) * (ε₀⁻¹ * rt) + c * (ε₀ ^ (ρ - 1) * rt) + C_J * (ε₀ ^ (θ - 1) * rt) := by
          gcongr
      _ = M₀ * rt := by dsimp [M₀]; ring
  have hp_ge : p₀ ≤ ‖ptilde‖ := by
    have hmul : (1 - ν) * rt ≤ (M₀ * rt) * ‖ptilde‖ :=
      hrt_bd.trans (mul_le_mul_of_nonneg_right hHt2_le (norm_nonneg _))
    have hmul' : (1 - ν) ≤ M₀ * ‖ptilde‖ := by nlinarith
    exact (div_le_iff₀ hM₀).mpr (by linarith)
  have hp_pos : 0 < ‖ptilde‖ := hp₀.trans_le hp_ge
  have hμt_ge : μ₀ ≤ μt := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hε₀.le hrt_ge hρ.1.le) hc.le
  rcases lemma_ls hψ hconv hlsc hf_lip htrace' t with hα1 | hα_ls
  · rw [hα1, one_pow, one_mul]
    have hpow_ge : p₀ ^ (2 + δ) ≤ ‖ptilde‖ ^ (2 + δ) :=
      Real.rpow_le_rpow hp₀.le hp_ge (by linarith)
    refine le_trans ?_ hpow_ge
    dsimp only [lb]
    split_ifs with hδ_eq
    · subst hδ_eq; simp
    · exact min_le_left _ _
  · have hα_nn : 0 ≤ α t := le_trans (by positivity [hβ.1, hγ.1]) hα_ls
    have hden_pos : 0 < L + 2 * γ * ‖ptilde‖ ^ δ := by positivity [hγ.1]
    have hα_sq : (β * μ₀ * (L + 2 * γ * ‖ptilde‖ ^ δ)⁻¹) ^ 2 ≤ α t ^ 2 := by
      have h1 : β * μ₀ * (L + 2 * γ * ‖ptilde‖ ^ δ)⁻¹ ≤ α t := by
        calc β * μ₀ * (L + 2 * γ * ‖ptilde‖ ^ δ)⁻¹
            ≤ β * μt * (L + 2 * γ * ‖ptilde‖ ^ δ)⁻¹ := by gcongr; exact hβ.1.le
          _ ≤ α t := hα_ls
      exact pow_le_pow_left₀ (by positivity [hβ.1]) h1 2
    have hmain : β ^ 2 * μ₀ ^ 2 * (‖ptilde‖ ^ (2 + δ) / (L + 2 * γ * ‖ptilde‖ ^ δ) ^ 2) ≤
        α t ^ 2 * ‖ptilde‖ ^ (2 + δ) := by
      calc β ^ 2 * μ₀ ^ 2 * (‖ptilde‖ ^ (2 + δ) / (L + 2 * γ * ‖ptilde‖ ^ δ) ^ 2)
          = (β * μ₀ * (L + 2 * γ * ‖ptilde‖ ^ δ)⁻¹) ^ 2 * ‖ptilde‖ ^ (2 + δ) := by
              field_simp [hden_pos.ne']
        _ ≤ α t ^ 2 * ‖ptilde‖ ^ (2 + δ) := by gcongr
    refine le_trans ?_ hmain
    dsimp only [lb]
    split_ifs with hδ_eq
    · have h0 : δ = 0 := hδ_eq
      subst h0
      rw [Real.rpow_zero, mul_one, add_zero, Real.rpow_two]
      refine (min_le_right _ _).trans ?_
      have hp2 : p₀ ^ 2 ≤ ‖ptilde‖ ^ 2 := pow_le_pow_left₀ hp₀.le hp_ge 2
      have hden0 : (L + 2 * γ) ^ 2 > 0 := by positivity [hγ.1]
      calc β ^ 2 * μ₀ ^ 2 * p₀ ^ 2 / (L + 2 * γ) ^ 2
          = β ^ 2 * μ₀ ^ 2 * (p₀ ^ 2 / (L + 2 * γ) ^ 2) := by ring
        _ ≤ β ^ 2 * μ₀ ^ 2 * (‖ptilde‖ ^ 2 / (L + 2 * γ) ^ 2) := by
            gcongr
    · refine (min_le_right _ _).trans ?_
      rcases le_or_gt (‖ptilde‖ ^ δ) (L / (2 * γ)) with hK2a | hK2b
      · refine (min_le_left _ _).trans ?_
        have hden_le : L + 2 * γ * ‖ptilde‖ ^ δ ≤ 2 * L := by
          have hmul : 2 * γ * ‖ptilde‖ ^ δ ≤ L := (le_div_iff₀' (by linarith [hγ.1])).mp hK2a
          linarith
        have hsq_le : (L + 2 * γ * ‖ptilde‖ ^ δ) ^ 2 ≤ (2 * L) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le hden_le 2
        have hpow_ge : p₀ ^ (2 + δ) ≤ ‖ptilde‖ ^ (2 + δ) :=
          Real.rpow_le_rpow hp₀.le hp_ge (by linarith)
        calc β ^ 2 * μ₀ ^ 2 * p₀ ^ (2 + δ) / (2 * L) ^ 2
            = β ^ 2 * μ₀ ^ 2 * (p₀ ^ (2 + δ) / (2 * L) ^ 2) := by ring
          _ ≤ β ^ 2 * μ₀ ^ 2 * (‖ptilde‖ ^ (2 + δ) / (L + 2 * γ * ‖ptilde‖ ^ δ) ^ 2) := by
              gcongr
      · refine (min_le_right _ _).trans ?_
        have hden_le : L + 2 * γ * ‖ptilde‖ ^ δ ≤ 4 * γ * ‖ptilde‖ ^ δ := by
          have hmul : L < 2 * γ * ‖ptilde‖ ^ δ := (div_lt_iff₀' (by linarith [hγ.1])).mp hK2b
          linarith
        have hsq_le : (L + 2 * γ * ‖ptilde‖ ^ δ) ^ 2 ≤ (4 * γ * ‖ptilde‖ ^ δ) ^ 2 :=
          pow_le_pow_left₀ hden_pos.le hden_le 2
        have hdiv_ge : ‖ptilde‖ ^ (2 + δ) / (4 * γ * ‖ptilde‖ ^ δ) ^ 2 ≤
            ‖ptilde‖ ^ (2 + δ) / (L + 2 * γ * ‖ptilde‖ ^ δ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
        have hsub_eq : ‖ptilde‖ ^ (2 + δ) / (4 * γ * ‖ptilde‖ ^ δ) ^ 2 =
            ‖ptilde‖ ^ (2 - δ) / (16 * γ ^ 2) := by
          have hr1 : ‖ptilde‖ ^ (2 + δ) = ‖ptilde‖ ^ (2 - δ) * ‖ptilde‖ ^ (2 * δ) := by
            rw [← Real.rpow_add hp_pos, show (2 - δ) + 2 * δ = 2 + δ by ring]
          have hr2 : (‖ptilde‖ ^ δ) ^ 2 = ‖ptilde‖ ^ (2 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm, Nat.cast_ofNat]
          have hr2_ne : ‖ptilde‖ ^ (2 * δ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
          rw [mul_pow, mul_pow, hr2, hr1]
          field_simp [hγ.1.ne', hr2_ne]
          norm_num
        have hpow_ge : p₀ ^ (2 - δ) ≤ ‖ptilde‖ ^ (2 - δ) :=
          Real.rpow_le_rpow hp₀.le hp_ge (sub_nonneg.mpr hδ2)
        calc β ^ 2 * μ₀ ^ 2 * p₀ ^ (2 - δ) / (16 * γ ^ 2)
            = β ^ 2 * μ₀ ^ 2 * (p₀ ^ (2 - δ) / (16 * γ ^ 2)) := by ring
          _ ≤ β ^ 2 * μ₀ ^ 2 * (‖ptilde‖ ^ (2 - δ) / (16 * γ ^ 2)) := by gcongr
          _ = β ^ 2 * μ₀ ^ 2 * (‖ptilde‖ ^ (2 + δ) / (4 * γ * ‖ptilde‖ ^ δ) ^ 2) := by
              rw [hsub_eq]
          _ ≤ β ^ 2 * μ₀ ^ 2 * (‖ptilde‖ ^ (2 + δ) / (L + 2 * γ * ‖ptilde‖ ^ δ) ^ 2) := by
              gcongr

/-- Global convergence of Algorithm 2 (`lemma:global`, `eq:globalconv`, `L1187–1304`):
either the method terminates finitely at a stationary point `r(x_{t₀}) = 0`, or `r(x_t) > 0` for
all `t` and `r(x_t) → 0`. -/
theorem lemma_global {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hg_deriv : ∀ z, HasFDerivAt g (H2 z) z)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α)
    (hθ1 : θ ≤ 1) (hδ2 : δ ≤ 2)
    (hF_bdd : ∃ Fbar : ℝ, ∀ z : H, ψ z ≠ ⊤ → Fbar ≤ TauCeti.compositeObj f ψ z) :
    let B := TauCeti.subdifferential (innerₗ H) ψ
    (∃ t₀ : ℕ, fbResNorm g B (x t₀) = 0 ∧ ∀ t ≥ t₀, x t = x t₀) ∨
      ((∀ t : ℕ, 0 < fbResNorm g B (x t)) ∧
        Tendsto (fun t ↦ fbResNorm g B (x t)) atTop (𝓝 0)) := by
  intro B
  have htr := htrace
  rw [isAlg2Trace_def] at htr
  by_cases hzero : ∃ t₀ : ℕ, fbResNorm g B (x t₀) = 0
  · obtain ⟨t₀, ht₀⟩ := hzero
    refine Or.inl ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction k with
    | zero => rfl
    | succ k ih =>
      have hterm : xtilde (t₀ + k) - x (t₀ + k) = 0 ∨ fbResNorm g B (x (t₀ + k)) = 0 :=
        Or.inr (by rw [ih]; exact ht₀)
      rw [← Nat.add_assoc, ((htr.2.2.2.2.2.2.2.2.2.2 (t₀ + k)).2.1 hterm).2, ih]
  · push Not at hzero
    have hr_pos : ∀ t : ℕ, 0 < fbResNorm g B (x t) := fun t ↦
      lt_of_le_of_ne (fbResNorm_nonneg g B (x t)) (Ne.symm (hzero t))
    refine Or.inr ⟨hr_pos, ?_⟩
    have hp_ne : ∀ t : ℕ, xtilde t - x t ≠ 0 := fun t hp ↦
      hzero t (fbResNorm_eq_zero_of_xtilde_eq htr.2.2.2.1.2 (htr.2.2.2.2.2.2.2.2.2.2 t).1 hp)
    have hψ_top : ∀ t : ℕ, ψ (x t) ≠ ⊤ := alg2_psi_ne_top hψ hconv hlsc htrace
    obtain ⟨Fbar, hFbar⟩ := hF_bdd
    have hdec : ∀ t : ℕ, γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) ≤
        TauCeti.compositeObj f ψ (x t) - TauCeti.compositeObj f ψ (x (t + 1)) := fun t ↦ by
      have h := (alg2_backtrack_terminates hψ hconv hlsc hf_lip htrace (hp_ne t) (hr_pos t)).2
      linarith
    have hsum_bd : ∀ n : ℕ,
        ∑ t ∈ Finset.range n, γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ) ≤
          TauCeti.compositeObj f ψ (x 0) - Fbar := fun n ↦
      calc ∑ t ∈ Finset.range n, γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)
          ≤ ∑ t ∈ Finset.range n,
              (TauCeti.compositeObj f ψ (x t) - TauCeti.compositeObj f ψ (x (t + 1))) :=
            Finset.sum_le_sum fun t _ ↦ hdec t
        _ = TauCeti.compositeObj f ψ (x 0) - TauCeti.compositeObj f ψ (x n) :=
            sum_range_sub_succ (fun t ↦ TauCeti.compositeObj f ψ (x t)) n
        _ ≤ TauCeti.compositeObj f ψ (x 0) - Fbar := by linarith [hFbar (x n) (hψ_top n)]
    have hγ_pos : 0 < γ := htr.2.2.1.1
    have hδ0 : 0 ≤ δ := htr.2.2.2.2.2.2.2.2.1
    have hsumm : Summable (fun t : ℕ ↦ γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)) :=
      summable_of_sum_range_le (fun t ↦ by positivity) hsum_bd
    have hlim_γ : Tendsto (fun t : ℕ ↦ γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)) atTop (𝓝 0) :=
      Nat.cofinite_eq_atTop ▸ hsumm.tendsto_cofinite_zero
    have hlim : Tendsto (fun t : ℕ ↦ α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun t : ℕ ↦ γ⁻¹ * (γ * α t ^ 2 * ‖xtilde t - x t‖ ^ (2 + δ)))
          atTop (𝓝 (γ⁻¹ * 0)) := hlim_γ.const_mul γ⁻¹
      rw [mul_zero] at hmul
      refine hmul.congr fun t ↦ ?_
      field_simp [hγ_pos.ne']
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ t in atTop, ε₀ ≤ fbResNorm g B (x t) :=
      Filter.frequently_atTop.mpr fun N ↦ by
        obtain ⟨t, htN, hdt⟩ := hfreq N
        rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos t)] at hdt
        exact ⟨t, htN, hdt⟩
    obtain ⟨lb, hlb, hlb_bd⟩ :=
      alg2_step_lower_bound hψ hconv hlsc hf_lip hg_deriv htrace hθ1 hδ2 hε₀
    obtain ⟨t, hlt, hge⟩ := ((hlim.eventually (Iio_mem_nhds hlb)).and_frequently hfreq').exists
    linarith [hlb_bd t hge]

/-- Both branches of `lemma_global` yield `fbResNorm g B (x t) → 0` as `t → ∞`. -/
theorem alg2_tendsto_fbResNorm_zero {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hg_deriv : ∀ z, HasFDerivAt g (H2 z) z)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α)
    (hθ1 : θ ≤ 1) (hδ2 : δ ≤ 2)
    (hF_bdd : ∃ Fbar : ℝ, ∀ z : H, ψ z ≠ ⊤ → Fbar ≤ TauCeti.compositeObj f ψ z) :
    Tendsto (fun t ↦ fbResNorm g (TauCeti.subdifferential (innerₗ H) ψ) (x t)) atTop (𝓝 0) := by
  rcases lemma_global hψ hconv hlsc hf_lip hg_deriv htrace hθ1 hδ2 hF_bdd with
      ⟨t₀, ht₀, hconst⟩ | ⟨_, hlim⟩
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
    dsimp only; rw [hconst t ht, ht₀]
  · exact hlim

/-- Any cluster point of a sequence with `fbResNorm A B (x t) → 0` lies in `solSet A B` (without
assuming `(solSet A B).Nonempty`). -/
theorem alg2_mapClusterPt_mem_solSet {A : H → H} {B : H → Set H} (hA : Continuous A)
    (hB : MonotoneOperator.IsMaximalMonotone B) {x : ℕ → H} {xStar : H}
    (hlim : Tendsto (fun t ↦ fbResNorm A B (x t)) atTop (𝓝 0))
    (hclust : MapClusterPt xStar atTop x) :
    xStar ∈ solSet A B := by
  have hcont : ContinuousAt (fbResNorm A B) xStar := (continuous_fbResNorm hA hB).continuousAt
  have hcl : ClusterPt (fbResNorm A B xStar) (𝓝 (0 : ℝ)) := hclust.map hcont hlim
  exact mem_solSet_iff.mpr (fbResNorm_eq_zero_iff.mp (eq_of_nhds_neBot hcl))

/-- Any cluster point of an Algorithm 2 sequence under `lemma_global` lies in `solSet g B`. -/
theorem alg2_clusterPt_mem_solSet {f : H → ℝ} {g : H → H} {H2 : H → H →L[ℝ] H} {ψ : H → EReal}
    {L β γ ν ρ θ c C_J δ : ℝ} {x xtilde : ℕ → H} {J : ℕ → H →L[ℝ] H} {α : ℕ → ℝ} {xStar : H}
    (hψ : VariationalAnalysis.IsProperPotential ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous ψ)
    (hf_lip : TauCeti.HasLipschitzGrad L f g) (hg_deriv : ∀ z, HasFDerivAt g (H2 z) z)
    (htrace : IsAlg2Trace f g H2 ψ L β γ ν ρ θ c C_J δ x xtilde J α)
    (hθ1 : θ ≤ 1) (hδ2 : δ ≤ 2)
    (hF_bdd : ∃ Fbar : ℝ, ∀ z : H, ψ z ≠ ⊤ → Fbar ≤ TauCeti.compositeObj f ψ z)
    (hclust : MapClusterPt xStar atTop x) :
    xStar ∈ solSet g (TauCeti.subdifferential (innerₗ H) ψ) :=
  alg2_mapClusterPt_mem_solSet hf_lip.continuous_grad
    (MonotoneOperator.isMaximalMonotone_subdifferential hψ hconv hlsc)
    (alg2_tendsto_fbResNorm_zero hψ hconv hlsc hf_lip hg_deriv htrace hθ1 hδ2 hF_bdd) hclust

end GlobalConvergence

section ExponentSufficiency

/-- Sufficiency of `eq:delta` (`δ > q⁻¹ - 1` and `2 + δ ≥ (1 + p) * (1 + q)`) for `eq:so1`
(`(2 + δ) * min 1 (1 + p - ρ / q) > 1 + q⁻¹`), and verification that `δ = 2` satisfies both
conditions whenever `q ≤ 1` (`L1318–1338`). -/
theorem eq_delta_suffices {p q ρ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) :
    (∀ {δ : ℝ}, δ > q⁻¹ - 1 → 2 + δ ≥ (1 + p) * (1 + q) →
      (2 + δ) * min 1 (1 + p - ρ / q) > 1 + q⁻¹) ∧
    (q ≤ 1 → (2 : ℝ) > q⁻¹ - 1 ∧ 2 + (2 : ℝ) ≥ (1 + p) * (1 + q)) := by
  refine ⟨fun {δ} hδ1 hδ2 ↦ ?_, fun hq1 ↦ ?_⟩
  · rcases le_total 1 (1 + p - ρ / q) with hm | hm
    · rw [min_eq_left hm, mul_one]; linarith
    · rw [min_eq_right hm]
      have hqpr_pos : 0 < q + p * q - ρ :=
        pos_of_mul_pos_left (zero_lt_one.trans hIneq.2.2) (by linarith)
      have hpos : 0 < 1 + p - ρ / q := by
        rw [show 1 + p - ρ / q = (q + p * q - ρ) / q by field_simp [hq0.ne']]
        exact div_pos hqpr_pos hq0
      have hmul1 : (1 + p) * (1 + q) * (1 + p - ρ / q) ≤ (2 + δ) * (1 + p - ρ / q) :=
        mul_le_mul_of_nonneg_right hδ2 hpos.le
      have hmul2 : 1 + q⁻¹ < (1 + p) * (1 + q) * (1 + p - ρ / q) := by
        have hid : (1 + p) * (1 + q) * (1 + p - ρ / q) =
            ((1 + q) / q) * ((q + p * q - ρ) * (1 + p)) := by
          field_simp [hq0.ne']
        have hid' : 1 + q⁻¹ = ((1 + q) / q) * 1 := by field_simp [hq0.ne']; ring
        rw [hid, hid']
        exact mul_lt_mul_of_pos_left hIneq.2.2 (div_pos (by linarith) hq0)
      exact hmul2.trans_le hmul1
  · have h2q : 1 < 2 * q := by nlinarith [hIneq.2.1]
    have hq_inv : q⁻¹ < 2 := (inv_lt_comm₀ hq0 (by norm_num)).mpr (by linarith)
    have hprod : (1 + p) * (1 + q) ≤ 2 * 2 := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- In particular, whenever `q ≤ 1` under `eq:ineqmono`, `δ = 2` satisfies `eq:so1` (`L1337`). -/
theorem eq_so1_of_delta_two {p q ρ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hIneq : (1 + ρ) * q > 1 ∧ (1 + p) * q > 1 ∧ (q + p * q - ρ) * (1 + p) > 1) :
    (2 + (2 : ℝ)) * min 1 (1 + p - ρ / q) > 1 + q⁻¹ :=
  let h := eq_delta_suffices hp0 hp1 hq0 hIneq
  let h2 := h.2 hq1
  h.1 h2.1 h2.2

end ExponentSufficiency

end Papers.arxiv_2602_10470
