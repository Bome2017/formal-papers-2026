module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshed Gal, Eldad Haber, Uri Ascher,
   "Score-Based Stabilization for Time-Dependent Problems", arXiv:2607.25119 (v1),
   https://arxiv.org/abs/2607.25119v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25119.ManifoldContraction

/-!
# Conditional Manifold Stability Uniformly Over Time

Global-in-time conditional manifold stability theorems on real Hilbert spaces for
`arXiv:2607.25119v1` under standard Lean axioms. Combining one-step numerical predictor residual
growth with gradient-based manifold contraction (`ManifoldContraction`) shows by induction on the
step index `j : ℕ` that whenever the provisional update stays in `energyBasin E E_max` and the
contraction inequality `contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε` holds,
every stabilized iterate `twoStageIter G_h (gradStabilizer E η K) u₀ j` satisfies
`constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε` uniformly in `j`.

Both trajectory-wise (`provisionalState`) and state-space uniform formulations are provided, under
global `TauCeti.HasLipschitzGrad` smoothness as well as convex-domain `LipschitzOnWith` smoothness,
and wired directly to flow-consistent one-step numerical methods via
`constraintResidual_provisionalState_le`.

## Main declarations

* `Papers.arxiv_2607_25119.conditional_manifold_stability_along_traj`,
  `Papers.arxiv_2607_25119.conditional_manifold_stability`,
  `Papers.arxiv_2607_25119.conditional_manifold_stability_of_flow`:
  uniform-in-time conditional manifold stability under global `L`-smoothness of `E`.
* `Papers.arxiv_2607_25119.conditional_manifold_stability_along_traj_on_convex`,
  `Papers.arxiv_2607_25119.conditional_manifold_stability_of_convex_basin`,
  `Papers.arxiv_2607_25119.conditional_manifold_stability_on_convex`:
  uniform-in-time conditional manifold stability under convex-domain `L`-smoothness of `E`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.25119v1`):

* `\label{sec:math_analysis}` and Appendix A (conditional manifold stability theorem):
  `conditional_manifold_stability_along_traj`, `conditional_manifold_stability`,
  `conditional_manifold_stability_of_flow`,
  `conditional_manifold_stability_along_traj_on_convex`,
  `conditional_manifold_stability_of_convex_basin`,
  `conditional_manifold_stability_on_convex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_25119

open Metric Set
open scoped Gradient NNReal

section ConditionalManifoldStability

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma stability_along_traj_of_contraction
    {M : Set X} {E : X → ℝ} {E_max c_minus c_plus μ η : ℝ} (K : ℕ)
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0)
    (hone_energy : ∀ w ∈ energyBasin E E_max,
      E (gradStabilizer E η 1 w) ≤ (1 - μ * η) ^ 1 * E w)
    (hcontract_step : ∀ w ∈ energyBasin E E_max,
      constraintResidual M (gradStabilizer E η K w) ≤
        contractionFactor c_minus c_plus μ η K * constraintResidual M w)
    {G_h : X → X} {L_h C h ε : ℝ} {q : ℕ} (hε : 0 < ε) {u₀ : X}
    (hpred_basin : ∀ m : ℕ,
      constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ m) ≤ ε →
        provisionalState G_h (gradStabilizer E η K) u₀ m ∈ energyBasin E E_max)
    (hpred_res : ∀ m : ℕ,
      constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ m) ≤ ε →
        constraintResidual M (provisionalState G_h (gradStabilizer E η K) u₀ m) ≤
          L_h * ε + C * h ^ q)
    (hcontract_le : contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε)
    (hu₀ : constraintResidual M u₀ ≤ ε) (j : ℕ) :
    constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε := by
  induction j with
  | zero => rw [twoStageIter_zero]; exact hu₀
  | succ m ih =>
    rw [twoStageIter_succ_eq_apply_provisionalState]
    set w : X := provisionalState G_h (gradStabilizer E η K) u₀ m
    have hw_basin : w ∈ energyBasin E E_max := hpred_basin m ih
    have hw_res : constraintResidual M w ≤ L_h * ε + C * h ^ q := hpred_res m ih
    by_cases hwM : w ∈ M
    · rw [gradStabilizer_eq_self_of_mem η K hgrad_zero hwM,
        constraintResidual_eq_zero_of_mem hwM]
      exact hε.le
    · have hEw_pos : 0 < E w := lt_of_le_of_ne (hE_nonneg w) (Ne.symm (mt (hE_zero w).mp hwM))
      have hμη_nonneg : 0 ≤ 1 - μ * η := by
        have h1 : 0 ≤ (1 - μ * η) * E w := by
          simpa only [pow_one] using (hE_nonneg (gradStabilizer E η 1 w)).trans
            (hone_energy w hw_basin)
        exact nonneg_of_mul_nonneg_left h1 hEw_pos
      have hρ_nonneg : 0 ≤ contractionFactor c_minus c_plus μ η K :=
        contractionFactor_nonneg c_minus c_plus hμη_nonneg K
      calc
        constraintResidual M (gradStabilizer E η K w) ≤
            contractionFactor c_minus c_plus μ η K * constraintResidual M w :=
          hcontract_step w hw_basin
        _ ≤ contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) :=
          mul_le_mul_of_nonneg_left hw_res hρ_nonneg
        _ ≤ ε := hcontract_le

/-- Trajectory-level conditional manifold stability: for `ε > 0`, suppose `E` and `0 < η ≤ 1 / L`
satisfy the global `L`-smooth manifold contraction hypotheses on `energyBasin E E_max`, and at
every step `m` where `r_m = constraintResidual M (u_m) ≤ ε`, the provisional update
`û_{m+1} = provisionalState G_h (gradStabilizer E η K) u₀ m` belongs to `energyBasin E E_max` with
`constraintResidual M û_{m+1} ≤ L_h * ε + C * h ^ q`. If
`contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε` and `r_0 ≤ ε`, then
`constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε` for all `j : ℕ`. -/
theorem conditional_manifold_stability_along_traj
    {M : Set X} {E : X → ℝ} {E_max c_minus c_plus L μ η : ℝ} {K : ℕ}
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {G_h : X → X} {L_h C h ε : ℝ} {q : ℕ} (hε : 0 < ε) {u₀ : X}
    (hpred_basin : ∀ m : ℕ,
      constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ m) ≤ ε →
        provisionalState G_h (gradStabilizer E η K) u₀ m ∈ energyBasin E E_max)
    (hpred_res : ∀ m : ℕ,
      constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ m) ≤ ε →
        constraintResidual M (provisionalState G_h (gradStabilizer E η K) u₀ m) ≤
          L_h * ε + C * h ^ q)
    (hcontract_le : contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε)
    (hu₀ : constraintResidual M u₀ ≤ ε) (j : ℕ) :
    constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε :=
  stability_along_traj_of_contraction K hE_nonneg hE_zero hgrad_zero
    (fun _ hw ↦ (score_stabilization_contracts_to_manifold (K := 1) hE_nonneg hE_zero hgrad_zero
      hc_minus hc_plus hlower hupper hsmooth hη_pos hη_le hpl hw).2.1)
    (fun _ hw ↦ (score_stabilization_contracts_to_manifold (K := K) hE_nonneg hE_zero hgrad_zero
      hc_minus hc_plus hlower hupper hsmooth hη_pos hη_le hpl hw).2.2)
    hε hpred_basin hpred_res hcontract_le hu₀ j

/-- Conditional manifold stability: for `ε > 0`, suppose the energy functional `E` and step size
`0 < η ≤ 1 / L` satisfy the global `L`-smooth manifold contraction hypotheses on
`energyBasin E E_max`, and whenever `constraintResidual M v ≤ ε`, the predictor `G_h v` stays in
`energyBasin E E_max` with residual at most `L_h * ε + C * h ^ q`. If
`contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε` and
`constraintResidual M u₀ ≤ ε`, then
`constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε` for every step `j : ℕ`,
uniformly and independently of the number of time steps. -/
theorem conditional_manifold_stability
    {M : Set X} {E : X → ℝ} {E_max c_minus c_plus L μ η : ℝ} {K : ℕ}
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {G_h : X → X} {L_h C h ε : ℝ} {q : ℕ} (hε : 0 < ε)
    (hpred_basin : ∀ v : X, constraintResidual M v ≤ ε → G_h v ∈ energyBasin E E_max)
    (hpred_res : ∀ v : X, constraintResidual M v ≤ ε →
      constraintResidual M (G_h v) ≤ L_h * ε + C * h ^ q)
    (hcontract_le : contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε)
    {u₀ : X} (hu₀ : constraintResidual M u₀ ≤ ε) (j : ℕ) :
    constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε :=
  conditional_manifold_stability_along_traj hE_nonneg hE_zero hgrad_zero hc_minus hc_plus
    hlower hupper hsmooth hη_pos hη_le hpl hε
    (fun m hm ↦ by rw [provisionalState_apply]; exact hpred_basin _ hm)
    (fun m hm ↦ by rw [provisionalState_apply]; exact hpred_res _ hm)
    hcontract_le hu₀ j

/-- End-to-end conditional manifold stability for a numerical integrator `G_h` consistent of order
`q` on nonempty `M` with an `M`-invariant flow `Φ_h` and `L_h`-Lipschitz on an enclosing
neighborhood `U` of `Metric.cthickening ε M`, stabilized by `gradStabilizer E η K` of a globally
`L`-smooth energy `E`. -/
theorem conditional_manifold_stability_of_flow
    {M U : Set X} (hM : M.Nonempty) {E : X → ℝ} {E_max c_minus c_plus L μ η : ℝ} {K : ℕ}
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {G_h Φ_h : X → X} {L_h : ℝ≥0} {C h ε : ℝ} {q : ℕ} (hε : 0 < ε)
    (hcons : ∀ u ∈ M, ‖G_h u - Φ_h u‖ ≤ C * h ^ q) (hlip : LipschitzOnWith L_h G_h U)
    (hinv : Set.MapsTo Φ_h M M) (hnhd : Metric.cthickening ε M ⊆ U)
    (hpred_basin : ∀ v : X, constraintResidual M v ≤ ε → G_h v ∈ energyBasin E E_max)
    (hcontract_le : contractionFactor c_minus c_plus μ η K * ((L_h : ℝ) * ε + C * h ^ q) ≤ ε)
    {u₀ : X} (hu₀ : constraintResidual M u₀ ≤ ε) (j : ℕ) :
    constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε :=
  conditional_manifold_stability_along_traj hE_nonneg hE_zero hgrad_zero hc_minus hc_plus
    hlower hupper hsmooth hη_pos hη_le hpl hε
    (fun m hm ↦ by rw [provisionalState_apply]; exact hpred_basin _ hm)
    (fun _ hm ↦ constraintResidual_provisionalState_le hM (gradStabilizer E η K) hcons hlip hinv
      hnhd hm)
    hcontract_le hu₀ j

/-- Trajectory-level conditional manifold stability under convex-domain `L`-smoothness of `E` on an
enclosing convex set `D ⊇ energyBasin E E_max` with
`Set.MapsTo (gradDescentStep E η) (energyBasin E E_max) D`. -/
theorem conditional_manifold_stability_along_traj_on_convex
    {M D : Set X} {E : X → ℝ} {E_max c_minus c_plus μ η : ℝ} {L : ℝ≥0} {K : ℕ}
    (hD_conv : Convex ℝ D) (hbasin_sub : energyBasin E E_max ⊆ D)
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hdiff : ∀ x ∈ D, HasGradientAt E (∇ E x) x) (hlip_grad : LipschitzOnWith L (∇ E) D)
    (hstep_D : Set.MapsTo (gradDescentStep E η) (energyBasin E E_max) D)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (L : ℝ))
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {G_h : X → X} {L_h C h ε : ℝ} {q : ℕ} (hε : 0 < ε) {u₀ : X}
    (hpred_basin : ∀ m : ℕ,
      constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ m) ≤ ε →
        provisionalState G_h (gradStabilizer E η K) u₀ m ∈ energyBasin E E_max)
    (hpred_res : ∀ m : ℕ,
      constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ m) ≤ ε →
        constraintResidual M (provisionalState G_h (gradStabilizer E η K) u₀ m) ≤
          L_h * ε + C * h ^ q)
    (hcontract_le : contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε)
    (hu₀ : constraintResidual M u₀ ≤ ε) (j : ℕ) :
    constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε :=
  stability_along_traj_of_contraction K hE_nonneg hE_zero hgrad_zero
    (fun _ hw ↦ (score_stabilization_contracts_on_convex (K := 1) hD_conv hbasin_sub hE_nonneg
      hE_zero hgrad_zero hc_minus hc_plus hlower hupper hdiff hlip_grad hstep_D hη_pos hη_le
      hpl hw).2.1)
    (fun _ hw ↦ (score_stabilization_contracts_on_convex (K := K) hD_conv hbasin_sub hE_nonneg
      hE_zero hgrad_zero hc_minus hc_plus hlower hupper hdiff hlip_grad hstep_D hη_pos hη_le
      hpl hw).2.2)
    hε hpred_basin hpred_res hcontract_le hu₀ j

/-- Conditional manifold stability under convex-domain `L`-smoothness of `E` on an enclosing
convex set `D ⊇ energyBasin E E_max` with `Set.MapsTo (gradDescentStep E η) (energyBasin E E_max)
D`. -/
theorem conditional_manifold_stability_of_convex_basin
    {M D : Set X} {E : X → ℝ} {E_max c_minus c_plus μ η : ℝ} {L : ℝ≥0} {K : ℕ}
    (hD_conv : Convex ℝ D) (hbasin_sub : energyBasin E E_max ⊆ D)
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hdiff : ∀ x ∈ D, HasGradientAt E (∇ E x) x) (hlip_grad : LipschitzOnWith L (∇ E) D)
    (hstep_D : Set.MapsTo (gradDescentStep E η) (energyBasin E E_max) D)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (L : ℝ))
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {G_h : X → X} {L_h C h ε : ℝ} {q : ℕ} (hε : 0 < ε)
    (hpred_basin : ∀ v : X, constraintResidual M v ≤ ε → G_h v ∈ energyBasin E E_max)
    (hpred_res : ∀ v : X, constraintResidual M v ≤ ε →
      constraintResidual M (G_h v) ≤ L_h * ε + C * h ^ q)
    (hcontract_le : contractionFactor c_minus c_plus μ η K * (L_h * ε + C * h ^ q) ≤ ε)
    {u₀ : X} (hu₀ : constraintResidual M u₀ ≤ ε) (j : ℕ) :
    constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε :=
  conditional_manifold_stability_along_traj_on_convex hD_conv hbasin_sub hE_nonneg hE_zero
    hgrad_zero hc_minus hc_plus hlower hupper hdiff hlip_grad hstep_D hη_pos hη_le hpl hε
    (fun m hm ↦ by rw [provisionalState_apply]; exact hpred_basin _ hm)
    (fun m hm ↦ by rw [provisionalState_apply]; exact hpred_res _ hm)
    hcontract_le hu₀ j

/-- End-to-end conditional manifold stability coupling flow-consistent numerical predictor bounds
with convex-domain `L`-smooth gradient stabilization on `D ⊇ energyBasin E E_max`. -/
theorem conditional_manifold_stability_on_convex
    {M U D : Set X} (hM : M.Nonempty)
    {E : X → ℝ} {E_max c_minus c_plus μ η : ℝ} {L : ℝ≥0} {K : ℕ}
    (hD_conv : Convex ℝ D) (hbasin_sub : energyBasin E E_max ⊆ D)
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hdiff : ∀ x ∈ D, HasGradientAt E (∇ E x) x) (hlip_grad : LipschitzOnWith L (∇ E) D)
    (hstep_D : Set.MapsTo (gradDescentStep E η) (energyBasin E E_max) D)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (L : ℝ))
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {G_h Φ_h : X → X} {L_h : ℝ≥0} {C h ε : ℝ} {q : ℕ} (hε : 0 < ε)
    (hcons : ∀ u ∈ M, ‖G_h u - Φ_h u‖ ≤ C * h ^ q) (hlip : LipschitzOnWith L_h G_h U)
    (hinv : Set.MapsTo Φ_h M M) (hnhd : Metric.cthickening ε M ⊆ U)
    (hpred_basin : ∀ v : X, constraintResidual M v ≤ ε → G_h v ∈ energyBasin E E_max)
    (hcontract_le : contractionFactor c_minus c_plus μ η K * ((L_h : ℝ) * ε + C * h ^ q) ≤ ε)
    {u₀ : X} (hu₀ : constraintResidual M u₀ ≤ ε) (j : ℕ) :
    constraintResidual M (twoStageIter G_h (gradStabilizer E η K) u₀ j) ≤ ε :=
  conditional_manifold_stability_along_traj_on_convex hD_conv hbasin_sub hE_nonneg hE_zero
    hgrad_zero hc_minus hc_plus hlower hupper hdiff hlip_grad hstep_D hη_pos hη_le hpl hε
    (fun m hm ↦ by rw [provisionalState_apply]; exact hpred_basin _ hm)
    (fun _ hm ↦ constraintResidual_provisionalState_le hM (gradStabilizer E η K) hcons hlip hinv
      hnhd hm)
    hcontract_le hu₀ j

end ConditionalManifoldStability

end Papers.arxiv_2607_25119
