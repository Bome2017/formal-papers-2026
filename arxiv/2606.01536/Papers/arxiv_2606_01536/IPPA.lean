module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Inexact Proximal Point and Tseng Algorithms with Nonsummable Errors to Solve
   Monotone Inclusions", arXiv:2606.01536v2, https://arxiv.org/abs/2606.01536v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01536.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of the Inexact Proximal Point Algorithm (IPPA)

This module formalizes Section 3 of `LMT2026.tex`:

1. **`Papers.arxiv_2606_01536.IsIPPASequence`**: the Tikhonov-regularized inexact proximal
   point iteration $x_{k+1} = J_{\gamma(A + \varepsilon I)}(x_k) + y_{k+1}$ with bounded
   nonsummable errors $\|y_{k+1}\| \le \delta$.
2. **Repaired Theorem 3**:
   - `ippa_limsup_infDist_le`: quantitative bound
     $\limsup_{k \to \infty} d(x_k, S) \le \delta(1 + \gamma^{-1}\varepsilon^{-1}) +
     \rho(\varepsilon a)$ under the required radius condition $\varepsilon a \le \sigma$ (where
     $a = \|P_S(0)\|$).
   - `ippa_limsup_infDist_le_of_globallyRContinuous`: unconditional fixed-$\varepsilon$ version when
     $A^{-1}$ is globally $R$-continuous at $0$.
   - `ippa_tendsto_zero_of_delta_sq`: choosing $\delta = \varepsilon^2$, the asymptotic
     convergence $\limsup_{k \to \infty} d(x_k, S) \to 0$ as $\varepsilon \to 0^+$ holds without
     requiring global $R$-continuity.
3. **Remark 1(ii)** (`ippa_finiteDimensional`): in finite-dimensional Hilbert spaces, compact
   $R$-continuity of $A^{-1}$ at $0$ holds automatically via sequential graph closedness and
   suffices on the compact ball $\overline{B}(0, a)$.
4. **Non-vacuity witness** (`exists_ippa_witness_euclideanFin2`): joint satisfiability of all
   hypotheses on `EuclideanSpace ℝ (Fin 2)` with a non-zero minimal-norm zero and nonsummable
   errors.

## Main declarations

- `Papers.arxiv_2606_01536.IsIPPASequence`, `isIPPASequence_def`, `isIPPASequence_iff`
- `Papers.arxiv_2606_01536.ippa_limsup_infDist_le`
- `Papers.arxiv_2606_01536.ippa_limsup_infDist_le_of_globallyRContinuous`
- `Papers.arxiv_2606_01536.ippa_tendsto_zero_of_delta_sq`
- `Papers.arxiv_2606_01536.ippa_finiteDimensional`
- `Papers.arxiv_2606_01536.exists_ippa_witness_euclideanFin2`

## Source correspondence

Anchored to `LMT2026.tex` (`arXiv:2606.01536v2`):
- Section 3, Theorem 3.
- Remark 1(ii).

## Formalization notes

Theorem 3 omits the radius hypothesis $\varepsilon a \le \sigma$ in its
fixed-$\varepsilon$ estimate (repaired in `ippa_limsup_infDist_le`; see
`README.md#formalization-notes` and
`Papers.arxiv_2606_01536.erratum_thm_prox_fixed_eps_counterexample`).
-/

@[expose] public section

open Filter PaperLib Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_01536

section IPPADef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An iteration pair `(x, y)` satisfies the Inexact Proximal Point Algorithm (IPPA) with stepsize
`γ`, Tikhonov parameter `ε`, and error bound `δ` if
`x (k + 1) = resolvent (tikhonovOp A ε) γ (x k) + y (k + 1)` and `‖y (k + 1)‖ ≤ δ` for all
`k : ℕ`. -/
def IsIPPASequence (A : H → Set H) (γ ε δ : ℝ) (x y : ℕ → H) : Prop :=
  (∀ k : ℕ, x (k + 1) = MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k) + y (k + 1)) ∧
    ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ

/-- Definitional unfolding of `Papers.arxiv_2606_01536.IsIPPASequence`. -/
theorem isIPPASequence_def (A : H → Set H) (γ ε δ : ℝ) (x y : ℕ → H) :
    IsIPPASequence A γ ε δ x y =
      ((∀ k : ℕ, x (k + 1) = MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k) + y (k + 1)) ∧
        ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ) := rfl

/-- Characterization of `Papers.arxiv_2606_01536.IsIPPASequence`. -/
@[simp, grind =]
theorem isIPPASequence_iff {A : H → Set H} {γ ε δ : ℝ} {x y : ℕ → H} :
    IsIPPASequence A γ ε δ x y ↔
      (∀ k : ℕ, x (k + 1) = MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k) + y (k + 1)) ∧
        ∀ k : ℕ, ‖y (k + 1)‖ ≤ δ :=
  Iff.rfl

end IPPADef

section IPPAConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_rMod_mul_zero {ρ : ℝ → ℝ}
    (h0 : ρ 0 = 0) (hlim : Filter.Tendsto ρ (𝓝[>] 0) (𝓝 0)) (a : ℝ) (ha_nn : 0 ≤ a) :
    Filter.Tendsto (fun ε : ℝ ↦ ρ (ε * a)) (𝓝[>] 0) (𝓝 0) := by
  by_cases ha : a = 0
  · subst ha
    simp [h0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha)
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ ε * a) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ ε * a) := continuous_id.mul continuous_const
        simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos (mem_Ioi.mp hε) ha_pos
    exact hlim.comp hmul

private lemma ippa_contraction_limsup {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {γ ε δ : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {x y : ℕ → H} (hseq : IsIPPASequence A γ ε δ x y)
    {dstar : ℝ}
    (hdstar : Metric.infDist (tikhonovZero A ε) (MonotoneOperator.zeroSet A) ≤ dstar) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) Filter.atTop ≤
        δ * (1 + γ⁻¹ * ε⁻¹) + dstar := by
  let w : ℕ → H := fun k ↦ match k with
    | 0 => x 0
    | k + 1 => MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k)
  let xstar : H := tikhonovZero A ε
  let κ : ℝ := (1 + γ * ε)⁻¹
  have hκ0 : 0 ≤ κ := inv_nonneg.mpr (by positivity)
  have hκ1 : κ < 1 := inv_lt_one_of_one_lt₀ (by linarith [mul_pos hγ hε])
  have hcontr := contractingWith_resolvent_tikhonovOp hA hγ hε
  have hfix : MonotoneOperator.resolvent (tikhonovOp A ε) γ xstar = xstar :=
    (isFixedPt_resolvent_tikhonovOp_iff hA hγ hε).mpr rfl
  have hxw : ∀ k : ℕ, ‖x k - w k‖ ≤ δ := fun k ↦ by
    cases k with
    | zero => simpa [w] using hδ
    | succ k =>
        have hstep := hseq.1 k
        have hdiff : x (k + 1) - w (k + 1) = y (k + 1) := by
          dsimp only [w]
          rw [hstep, add_sub_cancel_left]
        rw [hdiff]
        exact hseq.2 k
  have hrec : ∀ k : ℕ, ‖w (k + 1) - xstar‖ ≤ κ * δ + κ * ‖w k - xstar‖ := fun k ↦ by
    let J := MonotoneOperator.resolvent (tikhonovOp A ε) γ
    have hsplit : w (k + 1) - xstar = (J (x k) - J (w k)) + (J (w k) - J xstar) := by
      dsimp only [w, J]
      rw [hfix]
      abel
    have hlip1 : ‖J (x k) - J (w k)‖ ≤ κ * ‖x k - w k‖ := by
      have h := hcontr.2.dist_le_mul (x k) (w k)
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h
    have hlip2 : ‖J (w k) - J xstar‖ ≤ κ * ‖w k - xstar‖ := by
      have h := hcontr.2.dist_le_mul (w k) xstar
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h
    calc ‖w (k + 1) - xstar‖
        ≤ ‖J (x k) - J (w k)‖ + ‖J (w k) - J xstar‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ κ * ‖x k - w k‖ + κ * ‖w k - xstar‖ := add_le_add hlip1 hlip2
      _ ≤ κ * δ + κ * ‖w k - xstar‖ := by
          gcongr
          exact hxw k
  have hw_bdd := isBoundedUnder_norm_sub_of_contraction hκ0 hκ1 hδ hrec
  have hw_lim := limsup_norm_sub_le_of_contraction hκ0 hκ1 hδ hrec
  have hratio : κ / (1 - κ) = γ⁻¹ * ε⁻¹ := by
    dsimp only [κ]
    have hpos : 0 < 1 + γ * ε := by positivity
    field_simp [hpos.ne', hγ.ne', hε.ne']
    ring
  rw [hratio] at hw_lim
  obtain ⟨hbdd, hlim⟩ := limsup_infDist_le_of_approx (fun k _ ↦ hxw k) hw_bdd hw_lim hdstar
  refine ⟨hbdd, hlim.trans_eq ?_⟩
  ring

/-- **Repaired Theorem 3 (IPPA convergence for fixed $\varepsilon, \delta > 0$)**:
under $R$-continuity of $A^{-1}$ at $0$ with radius $\sigma > 0$ and modulus $\rho$, if
$\varepsilon a \le \sigma$ where $a = \|P_S(0)\|$ is the norm of the minimal-norm zero of $A$, then
$\limsup_{k \to \infty} d(x_k, S) \le \delta(1 + \gamma^{-1}\varepsilon^{-1}) +
\rho(\varepsilon a)$. -/
theorem ippa_limsup_infDist_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hS : (MonotoneOperator.zeroSet A).Nonempty)
    {γ ε δ σ : ℝ} {ρ : ℝ → ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ)
    (hR : MonotoneOperator.IsRContinuousAtWith (MonotoneOperator.opInv A) 0 σ ρ)
    (hball : ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ ≤ σ)
    {x y : ℕ → H} (hseq : IsIPPASequence A γ ε δ x y) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) Filter.atTop ≤
        δ * (1 + γ⁻¹ * ε⁻¹) +
          ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖) := by
  let xstar : H := tikhonovZero A ε
  have hxstar_norm :
      ‖-(ε • xstar) - 0‖ ≤ ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ := by
    rw [sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (norm_tikhonovZero_le hA hS hε) hε.le
  have hmem_inv : xstar ∈ MonotoneOperator.opInv A (-(ε • xstar)) := by
    rw [MonotoneOperator.mem_opInv_iff]
    exact neg_smul_tikhonovZero_mem hA hε
  have hinf_le : Metric.infDist xstar (MonotoneOperator.zeroSet A) ≤
      ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖) := by
    have hop0 : MonotoneOperator.opInv A 0 = MonotoneOperator.zeroSet A := by
      ext z; simp
    have hd := hR.infDist_le (hxstar_norm.trans hball) hmem_inv
    rw [hop0] at hd
    have hmono := hR.2.2.1
    have hle_rho : ρ ‖-(ε • xstar) - 0‖ ≤
        ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖) :=
      hmono (mem_Ici.mpr (norm_nonneg _))
        (mem_Ici.mpr (mul_nonneg hε.le (norm_nonneg _))) hxstar_norm
    exact hd.trans hle_rho
  exact ippa_contraction_limsup hA hγ hε hδ.le hseq hinf_le

/-- Fixed-$\varepsilon$ IPPA convergence under global $R$-continuity of $A^{-1}$ at $0$. -/
theorem ippa_limsup_infDist_le_of_globallyRContinuous {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hS : (MonotoneOperator.zeroSet A).Nonempty)
    {γ ε δ : ℝ} {ρ : ℝ → ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ)
    (hR : MonotoneOperator.IsGloballyRContinuousAtWith (MonotoneOperator.opInv A) 0 ρ)
    {x y : ℕ → H} (hseq : IsIPPASequence A γ ε δ x y) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) Filter.atTop ≤
        δ * (1 + γ⁻¹ * ε⁻¹) +
          ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖) := by
  let a : ℝ := ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖
  exact ippa_limsup_infDist_le hA hS hγ hε hδ
    (hR.isRContinuousAtWith (lt_of_lt_of_le zero_lt_one (le_max_left 1 (ε * a))))
    (le_max_right 1 (ε * a)) hseq

/-- **Second part of Theorem 3 ($\delta = \varepsilon^2$, $\varepsilon \to 0^+$)**:
assuming $A^{-1}$ is $R$-continuous at $0$, for every family `(x ε, y ε)` generated by IPPA with
tolerance `δ = ε ^ 2`, we have `limsup_{k → ∞} d(x ε k, zer A) → 0` as `ε → 0⁺`. -/
theorem ippa_tendsto_zero_of_delta_sq {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hS : (MonotoneOperator.zeroSet A).Nonempty)
    {γ : ℝ} (hγ : 0 < γ)
    (hR : MonotoneOperator.IsRContinuousAt (MonotoneOperator.opInv A) 0)
    {x y : ℝ → ℕ → H}
    (hseq : ∀ ε > 0, IsIPPASequence A γ ε (ε ^ 2) (x ε) (y ε)) :
    Filter.Tendsto
      (fun ε ↦ Filter.limsup (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A))
        Filter.atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨σ, ρ, hRw⟩ := PaperLib.MonotoneOperator.isRContinuousAt_iff_exists_with.mp hR
  let a : ℝ := ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖
  have hσ : 0 < σ := hRw.2.1
  have h0 : ρ 0 = 0 := hRw.2.2.2.1
  have hlim : Filter.Tendsto ρ (𝓝[>] 0) (𝓝 0) := hRw.2.2.2.2.1
  have hev_bound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ Filter.limsup (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A))
        Filter.atTop ∧
      Filter.limsup (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A))
        Filter.atTop ≤ ε ^ 2 + γ⁻¹ * ε + ρ (ε * a) := by
    have hev_small : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε * a ≤ σ := by
      by_cases ha : a = 0
      · filter_upwards [self_mem_nhdsWithin] with ε _
        rw [ha, mul_zero]
        exact hσ.le
      · have ha_pos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
        filter_upwards [Ioo_mem_nhdsGT (div_pos hσ ha_pos)] with ε hε
        exact ((mul_le_mul_of_nonneg_right hε.2.le ha_pos.le).trans_eq
          (div_mul_cancel₀ σ ha_pos.ne'))
    filter_upwards [self_mem_nhdsWithin, hev_small] with ε hε_pos hε_ball
    have hε0 : 0 < ε := mem_Ioi.mp hε_pos
    obtain ⟨hbdd, hle⟩ := ippa_limsup_infDist_le hA hS hγ hε0 (sq_pos_of_pos hε0)
      hRw hε_ball (hseq ε hε0)
    have hnonneg : 0 ≤ Filter.limsup
        (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A)) Filter.atTop :=
      Filter.le_limsup_of_frequently_le
        (Filter.Frequently.of_forall fun _ ↦ Metric.infDist_nonneg) hbdd
    have hsimp : ε ^ 2 * (1 + γ⁻¹ * ε⁻¹) + ρ (ε * a) = ε ^ 2 + γ⁻¹ * ε + ρ (ε * a) := by
      have hmul : ε ^ 2 * (γ⁻¹ * ε⁻¹) = γ⁻¹ * ε := by field_simp [hε0.ne']
      linarith [show ε ^ 2 * (1 + γ⁻¹ * ε⁻¹) = ε ^ 2 + ε ^ 2 * (γ⁻¹ * ε⁻¹) by ring]
    exact ⟨hnonneg, hsimp ▸ hle⟩
  have hrho_lim : Filter.Tendsto (fun ε : ℝ ↦ ρ (ε * a)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rMod_mul_zero h0 hlim a (norm_nonneg _)
  have hrhs_lim : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2 + γ⁻¹ * ε + ρ (ε * a))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpoly : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2 + γ⁻¹ * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 + γ⁻¹ * ε) :=
        (continuous_pow 2).add (continuous_const.mul continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hpoly.add hrho_lim
  exact squeeze_zero' (hev_bound.mono fun _ h ↦ h.1) (hev_bound.mono fun _ h ↦ h.2) hrhs_lim

end IPPAConvergence

section FiniteDimensionalIPPA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Remark 1(ii) (Finite-dimensional IPPA convergence)**: in any finite-dimensional real Hilbert
space, if `A` is maximally monotone with `zer A ≠ ∅`, then `A⁻¹` is automatically compactly
$R$-continuous at `0`, yielding `σ > 0` and modulus `ρ` on `closedBall 0 a` (`a = ‖P_S(0)‖`) such
that the IPPA bound holds whenever `ε * a ≤ σ`, and `limsup d(x_ε(k), zer A) → 0` as `ε → 0⁺`
when `δ = ε ^ 2`. -/
theorem ippa_finiteDimensional {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hS : (MonotoneOperator.zeroSet A).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
      MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Filter.Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
      (∀ {ε δ : ℝ} {x y : ℕ → H}, 0 < ε → 0 ≤ δ →
        ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ ≤ σ →
        IsIPPASequence A γ ε δ x y →
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
            (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) ∧
          Filter.limsup (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) Filter.atTop ≤
            δ * (1 + γ⁻¹ * ε⁻¹) +
              ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖)) ∧
      (∀ {x y : ℝ → ℕ → H}, (∀ ε > 0, IsIPPASequence A γ ε (ε ^ 2) (x ε) (y ε)) →
        Filter.Tendsto
          (fun ε ↦ Filter.limsup (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A))
            Filter.atTop)
          (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  let a : ℝ := ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖
  have hdom0 : (0 : H) ∈ MonotoneOperator.effectiveDomain (MonotoneOperator.opInv A) := by
    obtain ⟨z, hz⟩ := hS
    exact ⟨z, by simpa using hz⟩
  have hseq_closed : MonotoneOperator.IsSeqClosedGraphAt (MonotoneOperator.opInv A) 0 := by
    refine ⟨hdom0, fun u v v₀ hv hu hv_lim ↦ ?_⟩
    exact hA.opInv.mem_of_tendsto_toWeakSpace_of_tendsto
      ((toWeakSpaceCLM ℝ H).continuous.tendsto (0 : H) |>.comp hu) hv_lim hv
  have hcr : MonotoneOperator.IsCompactlyRContinuousAt (MonotoneOperator.opInv A) 0 :=
    (PaperLib.MonotoneOperator.isCompactlyRContinuousAt_zero_and_isClosed_iff_isSeqClosedGraphAt
      |>.mpr hseq_closed).1
  obtain ⟨σ, hσ, ρ, hmono, h0, hlim, hbound⟩ :=
    hcr.2 (Metric.closedBall 0 a) (isCompact_closedBall 0 a)
  have hinf_bound : ∀ {ε : ℝ}, 0 < ε → ε * a ≤ σ →
      Metric.infDist (tikhonovZero A ε) (MonotoneOperator.zeroSet A) ≤ ρ (ε * a) := by
    intro ε hε hεa
    let xstar : H := tikhonovZero A ε
    have hx_norm : ‖-(ε • xstar)‖ ≤ ε * a := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (norm_tikhonovZero_le hA hS hε) hε.le
    have hx_ball : -(ε • xstar) ∈ Metric.closedBall (0 : H) σ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx_norm.trans hεa
    have hx_K : xstar ∈ MonotoneOperator.opInv A (-(ε • xstar)) ∩ Metric.closedBall 0 a := by
      refine ⟨?_, ?_⟩
      · rw [MonotoneOperator.mem_opInv_iff]
        exact neg_smul_tikhonovZero_mem hA hε
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_tikhonovZero_le hA hS hε
    obtain ⟨z₀, hz₀, hle⟩ := hbound (-(ε • xstar)) hx_ball xstar hx_K
    have hz₀_mem : z₀ ∈ MonotoneOperator.zeroSet A := by simpa using hz₀
    have hinf := (Metric.infDist_le_dist_of_mem hz₀_mem).trans (by simpa [dist_eq_norm] using hle)
    have hx_norm' : ‖ε • xstar‖ ≤ ε * a := by rwa [norm_neg] at hx_norm
    exact hinf.trans (hmono (mem_Ici.mpr (norm_nonneg _))
      (mem_Ici.mpr (mul_nonneg hε.le (norm_nonneg _))) hx_norm')
  refine ⟨σ, hσ, ρ, hmono, h0, hlim, ?_, ?_⟩
  · intro ε δ x y hε hδ hεa hseq
    exact ippa_contraction_limsup hA hγ hε hδ hseq (hinf_bound hε hεa)
  · intro x y hseq
    have hev_bound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ Filter.limsup (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A))
          Filter.atTop ∧
        Filter.limsup (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A))
          Filter.atTop ≤ ε ^ 2 + γ⁻¹ * ε + ρ (ε * a) := by
      have hev_small : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε * a ≤ σ := by
        by_cases ha : a = 0
        · filter_upwards [self_mem_nhdsWithin] with ε _
          rw [ha, mul_zero]
          exact hσ.le
        · have ha_pos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
          filter_upwards [Ioo_mem_nhdsGT (div_pos hσ ha_pos)] with ε hε
          exact ((mul_le_mul_of_nonneg_right hε.2.le ha_pos.le).trans_eq
            (div_mul_cancel₀ σ ha_pos.ne'))
      filter_upwards [self_mem_nhdsWithin, hev_small] with ε hε_pos hε_ball
      have hε0 : 0 < ε := mem_Ioi.mp hε_pos
      obtain ⟨hbdd, hle⟩ := ippa_contraction_limsup hA hγ hε0 (sq_nonneg ε) (hseq ε hε0)
        (hinf_bound hε0 hε_ball)
      have hnonneg : 0 ≤ Filter.limsup
          (fun k ↦ Metric.infDist (x ε k) (MonotoneOperator.zeroSet A)) Filter.atTop :=
        Filter.le_limsup_of_frequently_le
          (Filter.Frequently.of_forall fun _ ↦ Metric.infDist_nonneg) hbdd
      have hsimp : ε ^ 2 * (1 + γ⁻¹ * ε⁻¹) + ρ (ε * a) = ε ^ 2 + γ⁻¹ * ε + ρ (ε * a) := by
        have hmul : ε ^ 2 * (γ⁻¹ * ε⁻¹) = γ⁻¹ * ε := by field_simp [hε0.ne']
        linarith [show ε ^ 2 * (1 + γ⁻¹ * ε⁻¹) = ε ^ 2 + ε ^ 2 * (γ⁻¹ * ε⁻¹) by ring]
      exact ⟨hnonneg, hsimp ▸ hle⟩
    have hrho_lim : Filter.Tendsto (fun ε : ℝ ↦ ρ (ε * a)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_rMod_mul_zero h0 hlim a (norm_nonneg _)
    have hrhs_lim : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2 + γ⁻¹ * ε + ρ (ε * a))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hpoly : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2 + γ⁻¹ * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 + γ⁻¹ * ε) :=
          (continuous_pow 2).add (continuous_const.mul continuous_id)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hpoly.add hrho_lim
    exact squeeze_zero' (hev_bound.mono fun _ h ↦ h.1) (hev_bound.mono fun _ h ↦ h.2) hrhs_lim

end FiniteDimensionalIPPA

section Witness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: all hypotheses of
`ippa_limsup_infDist_le` hold simultaneously with `a = 1 ≠ 0` and nonsummable constant-norm
errors `‖y (k + 1)‖ = δ > 0`. -/
theorem exists_ippa_witness_euclideanFin2 :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (γ ε δ σ : ℝ) (ρ : ℝ → ℝ) (x y : ℕ → EuclideanSpace ℝ (Fin 2)),
      MonotoneOperator.IsMaximalMonotone A ∧
      (MonotoneOperator.zeroSet A).Nonempty ∧
      0 < γ ∧ 0 < ε ∧ 0 < δ ∧
      MonotoneOperator.IsRContinuousAtWith (MonotoneOperator.opInv A) 0 σ ρ ∧
      ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ ≤ σ ∧
      ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ = 1 ∧
      IsIPPASequence A γ ε δ x y ∧
      (∀ k : ℕ, ‖y (k + 1)‖ = δ) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k) (MonotoneOperator.zeroSet A)) Filter.atTop ≤
        δ * (1 + γ⁻¹ * ε⁻¹) +
          ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    !₂[v 0 - 1, 0]
  let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    MonotoneOperator.ofFun f
  have hf_mono : IsMonotoneOperator f := fun u v ↦ by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two, f]
    nlinarith
  have hf_cont : Continuous f := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · have hc0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 - 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const
      simpa [f] using hc0
    · have hc1 : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := continuous_const
      simpa [f] using hc1
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hf_mono hf_cont
  let z0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hz0_mem : z0 ∈ MonotoneOperator.zeroSet A := by
    ext i
    fin_cases i <;> simp [f, z0]
  have hS : (MonotoneOperator.zeroSet A).Nonempty := ⟨z0, hz0_mem⟩
  have hproj : Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0 = z0 := by
    have hmem := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hS hA.isClosed_zeroSet
      hA.convex_zeroSet hz0_mem (v := -z0)).mp ?_
    · simpa using hmem
    · refine ⟨hz0_mem, fun z hz ↦ ?_⟩
      have hz0_eq : z 0 = 1 := by
        rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_ofFun_iff] at hz
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz
        simp only [PiLp.zero_apply, f, Matrix.cons_val_zero] at h0
        linarith
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, z0, hz0_eq]
  have hnorm_proj : ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ = 1 := by
    rw [hproj, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, z0]
  have hR : MonotoneOperator.IsRContinuousAtWith (MonotoneOperator.opInv A) 0 1 (fun r ↦ r) := by
    have hid : Continuous (fun r : ℝ ↦ r) := continuous_id
    refine ⟨⟨z0, by simpa using hz0_mem⟩, zero_lt_one,
      fun _ _ _ _ hle ↦ hle, rfl,
      (hid.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    intro u _ v hv
    have huv0 : v 0 - 1 = u 0 :=
      (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (by simpa [A, f] using hv)).symm
    have huv1 : u 1 = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (by simpa [A, f] using hv)
    let v0 : EuclideanSpace ℝ (Fin 2) := !₂[1, v 1]
    have hv0_mem : v0 ∈ MonotoneOperator.opInv A 0 := by
      ext i
      fin_cases i <;> simp [f, v0]
    refine ⟨v0, hv0_mem, ?_⟩
    have hdiff : v - v0 = u := by
      ext i
      fin_cases i
      · simp [v0]; linarith
      · simp [v0, huv1]
    rw [hdiff, sub_zero]
  let γ : ℝ := 1
  let ε : ℝ := 1 / 2
  let δ : ℝ := 1 / 4
  let err : EuclideanSpace ℝ (Fin 2) := !₂[0, δ]
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ err
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec 0 (fun _ prev ↦ MonotoneOperator.resolvent (tikhonovOp A ε) γ prev + err)
  have herr_norm : ‖err‖ = δ := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, err, δ]
  have hseq : IsIPPASequence A γ ε δ x y :=
    ⟨fun k ↦ rfl, fun k ↦ (herr_norm).le⟩
  have hball : ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ ≤ 1 := by
    rw [hnorm_proj]
    norm_num [ε]
  obtain ⟨_, hlim⟩ := ippa_limsup_infDist_le hA hS (by norm_num [γ]) (by norm_num [ε])
    (by norm_num [δ]) hR hball hseq
  exact ⟨A, γ, ε, δ, 1, fun r ↦ r, x, y, hA, hS, by norm_num, by norm_num, by norm_num,
    hR, hball, hnorm_proj, hseq, fun _ ↦ herr_norm, hlim⟩

end Witness

end Papers.arxiv_2606_01536
