module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikel Landajuela, "Robin-Neumann Coupling
   of PINN and FEM Solvers: A Steklov-Poincaré View, with Application to Fluid-Structure
   Interaction with Contact", arXiv:2606.14181 (v1), https://arxiv.org/abs/2606.14181v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14181.SteklovIteration
public import Papers.arxiv_2606_14181.ContinuumSpectra
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Inexact-PINN Robin–Neumann Contraction, Spectral Cap, and Fourier Probe

This module formalizes under standard Lean axioms the basis-free inexact-PINN Robin–Neumann
(RN) error contraction and `O(ε_P)` floor analysis, the spectral-cap contractive band mechanism
(including a non-commuting eigenbasis-mismatched 2D SPD witness), the a-posteriori elliptic
loss-to-floor control, the Rayleigh-quotient Fourier Steklov probe (`L²(0, W)` cosine-mode
projection), and an end-to-end 2D stacked-slab non-vacuity bridge from `arXiv:2606.14181v1`.

## Main declarations

* `perturbedPinnOp`, `perturbedRnErrorOp`, `effectiveRnRate`,
  `perturbedRnErrorOp_eq_rnErrorOp_sub`, `effectiveRnRate_le_add`,
  `inexactRn_iterate_eq`, `norm_inexactRn_iterate_le`, `limsup_norm_inexactRn_iterate_le`,
  `abs_effectiveRnRate_sub_le`, `tendsto_effectiveRnRate_zero`: basis-free inexact-PINN RN
  operator decomposition, triangle norm bound, telescoping recurrence, finite-step and guarded
  `limsup` `O(ε_P)` floor bounds, and zero-error recovery.
* `robinInv_mem_invariant_submodule`, `norm_robinInv_restrict_le`,
  `perturbedRnErrorOp_exact_cap_apply`, `norm_perturbedRnErrorOp_exact_cap_le`,
  `norm_perturbedRnErrorOp_approx_cap_le`, `exists_noncommuting_cap_opens_contractive_band`:
  invariant-subspace high-mode resolvent estimate, exact and approximate spectral-cap contraction
  on `V_cap`, and an explicit non-commuting 2D witness where exact `rnErrorOp` diverges while
  high-mode capping makes `perturbedRnErrorOp` a strict contraction.
* `pinnResidualLoss`, `elliptic_stability_of_coercive`,
  `trace_error_le_of_elliptic_stability`, `limsup_norm_inexactRn_iterate_le_loss`,
  `exists_concrete_normal_elliptic_coercivity`: Hilbert-space normal-equation coercivity,
  a-posteriori elliptic stability estimate controlling the interface trace error by `O(L_P^{1/2})`,
  combined asymptotic RN plateau, and concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
* `rayleighQuotient_eq_inner_div_inner`, `rayleighQuotient_eq_of_eigenvector`,
  `abs_rayleighQuotient_perturbed_sub_le`, `slab_fourier_probe_projection`,
  `coupled_two_slab_inexact_pinn_rn_contraction`: Mathlib `ContinuousLinearMap.rayleighQuotient`
  Steklov probe identity, perturbation accuracy, `L²(0, W)` cosine-mode recovery, and a
  general-dimension 2D stacked-slab non-vacuity bridge connecting `ContinuumSpectra` and
  `SteklovIteration`.

## Source correspondence

* Inexact-PINN RN floor: `perturbedPinnOp`,
  `perturbedRnErrorOp`, `effectiveRnRate`, `perturbedRnErrorOp_eq_rnErrorOp_sub`,
  `effectiveRnRate_le_add`, `inexactRn_iterate_eq`, `norm_inexactRn_iterate_le`,
  `limsup_norm_inexactRn_iterate_le`, `abs_effectiveRnRate_sub_le`.
* Spectral-cap contractive band: `robinInv_mem_invariant_submodule`,
  `norm_robinInv_restrict_le`, `perturbedRnErrorOp_exact_cap_apply`,
  `norm_perturbedRnErrorOp_exact_cap_le`, `norm_perturbedRnErrorOp_approx_cap_le`,
  `exists_noncommuting_cap_opens_contractive_band`.
* Loss-controlled floor: `pinnResidualLoss`,
  `elliptic_stability_of_coercive`, `trace_error_le_of_elliptic_stability`,
  `limsup_norm_inexactRn_iterate_le_loss`, `exists_concrete_normal_elliptic_coercivity`.
* Fourier Steklov probe:
  `rayleighQuotient_eq_inner_div_inner`, `rayleighQuotient_eq_of_eigenvector`,
  `abs_rayleighQuotient_perturbed_sub_le`, `slab_fourier_probe_projection`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2606_14181

/-! ### 1. Inexact-PINN RN Contraction and `O(ε_P)` Floor -/

section InexactPinnFloor

section PerturbedOps
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma clm_pow_succ_apply' (T : V →L[ℝ] V) (m : ℕ) (v : V) :
    (T ^ (m + 1)) v = T ((T ^ m) v) := by rw [pow_succ', mul_apply_eq_comp]

private lemma norm_clm_pow_apply_le' (T : V →L[ℝ] V) (m : ℕ) (v : V) :
    ‖(T ^ m) v‖ ≤ ‖T‖ ^ m * ‖v‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [clm_pow_succ_apply', pow_succ']
    calc ‖T ((T ^ m) v)‖ ≤ ‖T‖ * ‖(T ^ m) v‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖ ^ m * ‖v‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg T)
      _ = ‖T‖ * ‖T‖ ^ m * ‖v‖ := by ring

/-- Perturbed PINN Steklov operator `S_hat_P = S_P + E_P` incorporating the measured spectral cap
or approximation perturbation `E_P`. -/
def perturbedPinnOp (S_P E_P : V →L[ℝ] V) : V →L[ℝ] V := S_P + E_P

theorem perturbedPinnOp_def (S_P E_P : V →L[ℝ] V) :
    perturbedPinnOp S_P E_P = S_P + E_P := by rfl

@[simp, grind =]
theorem perturbedPinnOp_apply (S_P E_P : V →L[ℝ] V) (v : V) :
    perturbedPinnOp S_P E_P v = S_P v + E_P v := by rfl

end PerturbedOps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Realized inexact-PINN Robin–Neumann error operator
`T_hat(α) = (α I - (S_P + E_P)) (α I + S_F)⁻¹`. -/
def perturbedRnErrorOp (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) : V →L[ℝ] V :=
  rnErrorOp S_F hSF (perturbedPinnOp S_P E_P) α hα

theorem perturbedRnErrorOp_def (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    perturbedRnErrorOp S_F hSF S_P E_P α hα =
      rnErrorOp S_F hSF (perturbedPinnOp S_P E_P) α hα := by rfl

/-- Effective operator-norm contraction factor `ρ_hat(α) = ‖T_hat(α)‖` of the realized
inexact-PINN Robin–Neumann iteration. -/
def effectiveRnRate (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) : ℝ :=
  ‖perturbedRnErrorOp S_F hSF S_P E_P α hα‖

theorem effectiveRnRate_def (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    effectiveRnRate S_F hSF S_P E_P α hα =
      ‖perturbedRnErrorOp S_F hSF S_P E_P α hα‖ := by rfl

/-- Non-negativity of the effective operator-norm contraction factor `effectiveRnRate`. -/
theorem effectiveRnRate_nonneg (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    0 ≤ effectiveRnRate S_F hSF S_P E_P α hα := norm_nonneg _

/-- Exact operator decomposition `T_hat(α) = T_RN(α) - E_P (α I + S_F)⁻¹` by linearity alone,
requiring no shared eigenbasis between `S_F` and `S_P`. -/
theorem perturbedRnErrorOp_eq_rnErrorOp_sub (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    perturbedRnErrorOp S_F hSF S_P E_P α hα =
      rnErrorOp S_F hSF S_P α hα - E_P.comp (robinInv S_F hSF hα) := by
  ext v
  rw [perturbedRnErrorOp_def, rnErrorOp_def, rnErrorOp_def]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    perturbedPinnOp_apply]
  abel

@[simp, grind =]
theorem perturbedRnErrorOp_apply (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    perturbedRnErrorOp S_F hSF S_P E_P α hα v =
      rnErrorOp S_F hSF S_P α hα v - E_P (robinInv S_F hSF hα v) := by
  rw [perturbedRnErrorOp_eq_rnErrorOp_sub, sub_apply, ContinuousLinearMap.comp_apply]

/-- Triangle bound on the effective contraction rate `ρ_hat(α) ≤ ‖T_RN(α)‖ + ‖E_P‖ / (α + σ_F_min)`
in a general Hilbert space without shared-eigenbasis assumptions. -/
theorem effectiveRnRate_le_add (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    effectiveRnRate S_F hSF S_P E_P α hα ≤
      ‖rnErrorOp S_F hSF S_P α hα‖ + ‖E_P‖ / (α + σ_F_min) := by
  rw [effectiveRnRate_def, perturbedRnErrorOp_eq_rnErrorOp_sub]
  have htri : ‖rnErrorOp S_F hSF S_P α hα - E_P.comp (robinInv S_F hSF hα)‖ ≤
      ‖rnErrorOp S_F hSF S_P α hα‖ + ‖E_P.comp (robinInv S_F hSF hα)‖ := norm_sub_le _ _
  have hcomp : ‖E_P.comp (robinInv S_F hSF hα)‖ ≤ ‖E_P‖ / (α + σ_F_min) := by
    calc ‖E_P.comp (robinInv S_F hSF hα)‖
        ≤ ‖E_P‖ * ‖robinInv S_F hSF hα‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖E_P‖ * (1 / (α + σ_F_min)) :=
          mul_le_mul_of_nonneg_left (norm_robinInv_le S_F hSF hα) (norm_nonneg E_P)
      _ = ‖E_P‖ / (α + σ_F_min) := mul_one_div _ _
  exact htri.trans (add_le_add_right hcomp _)

/-- Attained-resolvent-norm form when `S_F` attains its coercivity floor `σ_F_min` on a nonzero
eigenvector `v ≠ 0`: `C_α = ‖(α I + S_F)⁻¹‖ = 1 / (α + σ_F_min)`. -/
theorem effectiveRnRate_le_add_norm_robinInv (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    {v : V} (hv : v ≠ 0) (heig : S_F v = σ_F_min • v) :
    ‖robinInv S_F hSF hα‖ = 1 / (α + σ_F_min) ∧
      effectiveRnRate S_F hSF S_P E_P α hα ≤
        ‖rnErrorOp S_F hSF S_P α hα‖ + ‖E_P‖ * ‖robinInv S_F hSF hα‖ := by
  have hrob : ‖robinInv S_F hSF hα‖ = 1 / (α + σ_F_min) := norm_robinInv_eq S_F hSF hα hv heig
  refine ⟨hrob, ?_⟩
  rw [hrob, mul_one_div]
  exact effectiveRnRate_le_add S_F hSF S_P E_P α hα

/-- Telescoping identity for the perturbed linear recurrence `e_{k+1} = T_hat e_k + r_tilde_k`:
`e_k = T_hat^k e_0 + ∑ j < k, T_hat^{k - 1 - j} r_tilde_j`. -/
theorem inexactRn_iterate_eq (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) (e r_tilde : ℕ → V)
    (hrec : ∀ k : ℕ, e (k + 1) = perturbedRnErrorOp S_F hSF S_P E_P α hα (e k) + r_tilde k) :
    ∀ k : ℕ, e k = ((perturbedRnErrorOp S_F hSF S_P E_P α hα) ^ k) (e 0) +
      ∑ j ∈ Finset.range k,
        ((perturbedRnErrorOp S_F hSF S_P E_P α hα) ^ (k - 1 - j)) (r_tilde j) := by
  let T := perturbedRnErrorOp S_F hSF S_P E_P α hα
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (∑ j ∈ Finset.range (k + 1), (T ^ (k + 1 - 1 - j)) (r_tilde j)) =
        (∑ j ∈ Finset.range k, T ((T ^ (k - 1 - j)) (r_tilde j))) + r_tilde k := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_apply_eq_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hidx' : k - j = (k - 1 - j) + 1 := by omega
      change (T ^ (k - j)) (r_tilde j) = T ((T ^ (k - 1 - j)) (r_tilde j))
      rw [hidx', clm_pow_succ_apply']
    calc e (k + 1) = T (e k) + r_tilde k := hrec k
      _ = T ((T ^ k) (e 0) + ∑ j ∈ Finset.range k, (T ^ (k - 1 - j)) (r_tilde j)) +
            r_tilde k := by rw [ih]
      _ = (T ^ (k + 1)) (e 0) +
            ((∑ j ∈ Finset.range k, T ((T ^ (k - 1 - j)) (r_tilde j))) + r_tilde k) := by
            rw [map_add, clm_pow_succ_apply', map_sum]; abel
      _ = (T ^ (k + 1)) (e 0) +
            ∑ j ∈ Finset.range (k + 1), (T ^ (k + 1 - 1 - j)) (r_tilde j) := by rw [hsplit]

private lemma sum_pow_range_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ i ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (∑ i ∈ Finset.range k, r ^ i) * (1 - r) = 1 - r ^ k := geom_sum_mul_neg r k
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  rw [le_div_iff₀ h1r]
  linarith

omit [CompleteSpace V] in
private lemma norm_sum_telescoped_le (T : V →L[ℝ] V) (hT1 : ‖T‖ < 1) (B : ℝ) (hB0 : 0 ≤ B)
    (r_tilde : ℕ → V) (hr : ∀ j : ℕ, ‖r_tilde j‖ ≤ B) (k : ℕ) :
    ‖∑ j ∈ Finset.range k, (T ^ (k - 1 - j)) (r_tilde j)‖ ≤ B / (1 - ‖T‖) := by
  have hT0 : 0 ≤ ‖T‖ := norm_nonneg T
  calc ‖∑ j ∈ Finset.range k, (T ^ (k - 1 - j)) (r_tilde j)‖
      ≤ ∑ j ∈ Finset.range k, ‖(T ^ (k - 1 - j)) (r_tilde j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range k, ‖T‖ ^ (k - 1 - j) * B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (norm_clm_pow_apply_le' T (k - 1 - j) (r_tilde j)).trans
          (mul_le_mul_of_nonneg_left (hr j) (pow_nonneg hT0 _))
    _ = (∑ j ∈ Finset.range k, ‖T‖ ^ (k - 1 - j)) * B := (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ Finset.range k, ‖T‖ ^ i) * B := by
        congr 1; rw [← Finset.sum_range_reflect (fun i ↦ ‖T‖ ^ i) k]
    _ ≤ (1 / (1 - ‖T‖)) * B :=
        mul_le_mul_of_nonneg_right (sum_pow_range_le_inv_one_sub hT0 hT1 k) hB0
    _ = B / (1 - ‖T‖) := one_div_mul_eq_div _ _

/-- Finite-step `O(ε_P)` floor bound for the inexact-PINN RN recurrence when
`effectiveRnRate < 1` and `∀ k, ‖r_tilde k‖ ≤ (1 / (α + σ_F_min)) * ε_P`. -/
theorem norm_inexactRn_iterate_le (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    (hrate : effectiveRnRate S_F hSF S_P E_P α hα < 1)
    (ε_P : ℝ) (hε : 0 ≤ ε_P) (e r_tilde : ℕ → V)
    (hrec : ∀ k : ℕ, e (k + 1) = perturbedRnErrorOp S_F hSF S_P E_P α hα (e k) + r_tilde k)
    (hr : ∀ k : ℕ, ‖r_tilde k‖ ≤ (1 / (α + σ_F_min)) * ε_P) (k : ℕ) :
    ‖e k‖ ≤ effectiveRnRate S_F hSF S_P E_P α hα ^ k * ‖e 0‖ +
      ((1 / (α + σ_F_min)) * ε_P) / (1 - effectiveRnRate S_F hSF S_P E_P α hα) := by
  let T := perturbedRnErrorOp S_F hSF S_P E_P α hα
  let B := (1 / (α + σ_F_min)) * ε_P
  have hden : 0 < α + σ_F_min := by linarith [hSF.pos]
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  rw [inexactRn_iterate_eq S_F hSF S_P E_P α hα e r_tilde hrec k]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_clm_pow_apply_le' T k (e 0))
      (norm_sum_telescoped_le T hrate B hB0 r_tilde hr k))

/-- Finite-step `O(ε_P)` floor bound using the exact resolvent operator norm `C_α = ‖robinInv‖`. -/
theorem norm_inexactRn_iterate_le_robinInv (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    (hrate : effectiveRnRate S_F hSF S_P E_P α hα < 1)
    (ε_P : ℝ) (hε : 0 ≤ ε_P) (e r_tilde : ℕ → V)
    (hrec : ∀ k : ℕ, e (k + 1) = perturbedRnErrorOp S_F hSF S_P E_P α hα (e k) + r_tilde k)
    (hr : ∀ k : ℕ, ‖r_tilde k‖ ≤ ‖robinInv S_F hSF hα‖ * ε_P) (k : ℕ) :
    ‖e k‖ ≤ effectiveRnRate S_F hSF S_P E_P α hα ^ k * ‖e 0‖ +
      (‖robinInv S_F hSF hα‖ * ε_P) / (1 - effectiveRnRate S_F hSF S_P E_P α hα) := by
  let T := perturbedRnErrorOp S_F hSF S_P E_P α hα
  let B := ‖robinInv S_F hSF hα‖ * ε_P
  have hB0 : 0 ≤ B := mul_nonneg (norm_nonneg _) hε
  rw [inexactRn_iterate_eq S_F hSF S_P E_P α hα e r_tilde hrec k]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_clm_pow_apply_le' T k (e 0))
      (norm_sum_telescoped_le T hrate B hB0 r_tilde hr k))

/-- Guarded asymptotic `O(ε_P)` floor bound: `Filter.IsBoundedUnder (· ≤ ·)` holds along
`Filter.atTop`, and `Filter.limsup` is bounded by `((1 / (α + σ_F_min)) * ε_P) / (1 - ρ_hat)`. -/
theorem limsup_norm_inexactRn_iterate_le (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    (hrate : effectiveRnRate S_F hSF S_P E_P α hα < 1)
    (ε_P : ℝ) (hε : 0 ≤ ε_P) (e r_tilde : ℕ → V)
    (hrec : ∀ k : ℕ, e (k + 1) = perturbedRnErrorOp S_F hSF S_P E_P α hα (e k) + r_tilde k)
    (hr : ∀ k : ℕ, ‖r_tilde k‖ ≤ (1 / (α + σ_F_min)) * ε_P) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖) ∧
      Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤
        ((1 / (α + σ_F_min)) * ε_P) / (1 - effectiveRnRate S_F hSF S_P E_P α hα) := by
  let ρ := effectiveRnRate S_F hSF S_P E_P α hα
  let F := ((1 / (α + σ_F_min)) * ε_P) / (1 - ρ)
  have hρ0 : 0 ≤ ρ := effectiveRnRate_nonneg S_F hSF S_P E_P α hα
  have hbound : ∀ k : ℕ, ‖e k‖ ≤ ρ ^ k * ‖e 0‖ + F := fun k ↦
    norm_inexactRn_iterate_le S_F hSF S_P E_P α hα hrate ε_P hε e r_tilde hrec hr k
  have h_top_bound : ∀ k : ℕ, ‖e k‖ ≤ ‖e 0‖ + F := fun k ↦ by
    have hpow : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hrate.le
    have hmul : ρ ^ k * ‖e 0‖ ≤ 1 * ‖e 0‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg (e 0))
    linarith [hbound k]
  have hbd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖) :=
    ⟨‖e 0‖ + F, Filter.eventually_map.mpr (Filter.Eventually.of_forall h_top_bound)⟩
  have hcobd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
      (Filter.Eventually.of_forall fun k ↦ norm_nonneg (e k))
  have htend_rhs : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * ‖e 0‖ + F) Filter.atTop (nhds F) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hrate).mul_const ‖e 0‖
    simpa [zero_mul, zero_add] using h0.add tendsto_const_nhds
  have hbd_rhs : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ρ ^ k * ‖e 0‖ + F) :=
    htend_rhs.isBoundedUnder_le
  have hlim : Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤ F := by
    calc Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop
        ≤ Filter.limsup (fun k : ℕ ↦ ρ ^ k * ‖e 0‖ + F) Filter.atTop :=
            Filter.limsup_le_limsup (Filter.Eventually.of_forall hbound) hcobd hbd_rhs
      _ = F := htend_rhs.limsup_eq
  exact ⟨hbd, hlim⟩

/-- Zero-error recovery of the rate: `|ρ_hat(α) - ‖T_RN(α)‖| ≤ ‖E_P‖ / (α + σ_F_min)`. -/
theorem abs_effectiveRnRate_sub_le (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    |effectiveRnRate S_F hSF S_P E_P α hα - ‖rnErrorOp S_F hSF S_P α hα‖| ≤
      ‖E_P‖ / (α + σ_F_min) := by
  rw [effectiveRnRate_def, perturbedRnErrorOp_eq_rnErrorOp_sub]
  have hcomp : ‖E_P.comp (robinInv S_F hSF hα)‖ ≤ ‖E_P‖ / (α + σ_F_min) := by
    calc ‖E_P.comp (robinInv S_F hSF hα)‖
        ≤ ‖E_P‖ * ‖robinInv S_F hSF hα‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖E_P‖ * (1 / (α + σ_F_min)) :=
          mul_le_mul_of_nonneg_left (norm_robinInv_le S_F hSF hα) (norm_nonneg E_P)
      _ = ‖E_P‖ / (α + σ_F_min) := mul_one_div _ _
  calc |‖rnErrorOp S_F hSF S_P α hα - E_P.comp (robinInv S_F hSF hα)‖ -
        ‖rnErrorOp S_F hSF S_P α hα‖|
      ≤ ‖(rnErrorOp S_F hSF S_P α hα - E_P.comp (robinInv S_F hSF hα)) -
          rnErrorOp S_F hSF S_P α hα‖ := abs_norm_sub_norm_le _ _
    _ = ‖-E_P.comp (robinInv S_F hSF hα)‖ := by rw [sub_sub_cancel_left]
    _ = ‖E_P.comp (robinInv S_F hSF hα)‖ := norm_neg _
    _ ≤ ‖E_P‖ / (α + σ_F_min) := hcomp

/-- Zero-error limit: as `E_P → 0`, `effectiveRnRate` converges to `‖T_RN(α)‖`,
and as `ε_P → 0`, the `O(ε_P)` floor vanishes. -/
theorem tendsto_effectiveRnRate_zero (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α) :
    Filter.Tendsto (fun E_P : V →L[ℝ] V ↦ effectiveRnRate S_F hSF S_P E_P α hα)
      (nhds 0) (nhds ‖rnErrorOp S_F hSF S_P α hα‖) ∧
      ∀ ρ : ℝ, ρ < 1 →
        Filter.Tendsto (fun ε_P : ℝ ↦ ((1 / (α + σ_F_min)) * ε_P) / (1 - ρ))
          (nhds 0) (nhds 0) := by
  refine ⟨?_, fun ρ _ ↦ ?_⟩
  · have hbound : Filter.Tendsto (fun E_P : V →L[ℝ] V ↦ ‖E_P‖ / (α + σ_F_min))
        (nhds 0) (nhds 0) := by
      have h0 := (continuous_norm.tendsto (0 : V →L[ℝ] V)).div_const (α + σ_F_min)
      simpa only [norm_zero, zero_div] using h0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun E_P ↦ ?_) hbound
    simpa only [Real.norm_eq_abs] using abs_effectiveRnRate_sub_le S_F hSF S_P E_P α hα
  · have hc : Continuous (fun ε_P : ℝ ↦ ((1 / (α + σ_F_min)) * ε_P) / (1 - ρ)) := by continuity
    simpa using hc.tendsto 0

end InexactPinnFloor

/-! ### 2. Spectral-Cap Contractive Band and Non-Commuting Witness -/

section SpectralCap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- If `V_cap` is a closed `S_F`-invariant subspace of a complete real Hilbert space `V` and
`S_F` is `σ_F_min`-coercive (`0 ≤ α`), then `(α I + S_F)⁻¹` preserves `V_cap`. -/
theorem robinInv_mem_invariant_submodule (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α)
    (V_cap : Submodule ℝ V) (hclosed : IsClosed (V_cap : Set V))
    (hinv : ∀ v ∈ V_cap, S_F v ∈ V_cap) {v : V} (hv : v ∈ V_cap) :
    robinInv S_F hSF hα v ∈ V_cap := by
  have hrob_inv : ∀ w ∈ V_cap, robinOp S_F α w ∈ V_cap := fun w hw ↦ by
    rw [robinOp_apply]
    exact V_cap.add_mem (V_cap.smul_mem α hw) (hinv w hw)
  let R_cap : V_cap →L[ℝ] V_cap := (robinOp S_F α).restrict hrob_inv
  have hR_coercive : IsCoerciveOp R_cap (α + σ_F_min) := by
    rw [isCoerciveOp_iff]
    refine ⟨by linarith [hSF.pos], fun w ↦ ?_⟩
    have hinner : ⟪R_cap w, w⟫_ℝ = ⟪robinOp S_F α (w : V), (w : V)⟫_ℝ := rfl
    have hnorm : ‖(w : V)‖ = ‖w‖ := rfl
    rw [hinner, ← hnorm]
    exact (isCoerciveOp_robinOp hSF hα).le_inner (w : V)
  have hcomp : CompleteSpace V_cap := hclosed.completeSpace_coe
  let e_cap := coerciveEquiv R_cap hR_coercive
  let w : V_cap := e_cap.symm ⟨v, hv⟩
  have hRw : R_cap w = ⟨v, hv⟩ := apply_coerciveEquiv_symm R_cap hR_coercive ⟨v, hv⟩
  have hcoe : robinOp S_F α (w : V) = v := congrArg Subtype.val hRw
  have heq : robinInv S_F hSF hα v = (w : V) := by
    calc robinInv S_F hSF hα v = robinInv S_F hSF hα (robinOp S_F α (w : V)) := by rw [hcoe]
      _ = (w : V) := robinInv_robinOp_apply S_F hSF hα (w : V)
  rw [heq]
  exact w.2

/-- High-mode resolvent bound on an `S_F`-invariant closed subspace `V_cap`: if `0 < σ_F_high`
and `S_F.LowerFormBoundOn V_cap σ_F_high`, then for all `v ∈ V_cap`,
`‖(α I + S_F)⁻¹ v‖ ≤ (1 / (α + σ_F_high)) * ‖v‖`. -/
theorem norm_robinInv_restrict_le (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) {α : ℝ} (hα : 0 ≤ α)
    (V_cap : Submodule ℝ V) (hclosed : IsClosed (V_cap : Set V))
    (hinv : ∀ v ∈ V_cap, S_F v ∈ V_cap) {σ_F_high : ℝ} (hhigh_pos : 0 < σ_F_high)
    (hhigh : S_F.LowerFormBoundOn V_cap σ_F_high)
    {v : V} (hv : v ∈ V_cap) :
    ‖robinInv S_F hSF hα v‖ ≤ (1 / (α + σ_F_high)) * ‖v‖ := by
  let w : V := robinInv S_F hSF hα v
  have hw_mem : w ∈ V_cap := robinInv_mem_invariant_submodule S_F hSF hα V_cap hclosed hinv hv
  have hden : 0 < α + σ_F_high := by linarith
  have hrob_w : robinOp S_F α w = v := robinOp_robinInv_apply S_F hSF hα v
  have hhw : σ_F_high * ‖w‖ ^ 2 ≤ ⟪S_F w, w⟫_ℝ := by
    simpa using (S_F.lowerFormBoundOn_iff V_cap σ_F_high).mp hhigh w hw_mem
  have hquad : (α + σ_F_high) * ‖w‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
    have hrhs : ⟪v, w⟫_ℝ = α * ‖w‖ ^ 2 + ⟪S_F w, w⟫_ℝ := by
      rw [← hrob_w, robinOp_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    linarith
  have hcs : ⟪v, w⟫_ℝ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
  have hmul : (α + σ_F_high) * ‖w‖ ≤ ‖v‖ := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0, mul_zero]; exact norm_nonneg v
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      nlinarith
  rw [one_div_mul_eq_div, le_div_iff₀ hden, mul_comm]
  exact hmul

/-- Exact spectral cap identity on `V_cap`: when `S_F` leaves `V_cap` invariant and the realized
PINN operator vanishes on `V_cap`, `T_hat(α) v = α • (α I + S_F)⁻¹ v` for all `v ∈ V_cap`. -/
theorem perturbedRnErrorOp_exact_cap_apply (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    (V_cap : Submodule ℝ V) (hclosed : IsClosed (V_cap : Set V))
    (hinv : ∀ v ∈ V_cap, S_F v ∈ V_cap)
    (hcap : ∀ w ∈ V_cap, perturbedPinnOp S_P E_P w = 0) {v : V} (hv : v ∈ V_cap) :
    perturbedRnErrorOp S_F hSF S_P E_P α hα v = α • robinInv S_F hSF hα v := by
  have hw : robinInv S_F hSF hα v ∈ V_cap :=
    robinInv_mem_invariant_submodule S_F hSF hα V_cap hclosed hinv hv
  rw [perturbedRnErrorOp_def, rnErrorOp_def, ContinuousLinearMap.comp_apply,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, hcap _ hw, sub_zero]

/-- Exact spectral-cap contraction on the high-mode subspace `V_cap`:
`‖T_hat(α) v‖ ≤ (α / (α + σ_F_high)) * ‖v‖` with `α / (α + σ_F_high) < 1`. -/
theorem norm_perturbedRnErrorOp_exact_cap_le (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 < α)
    (V_cap : Submodule ℝ V) (hclosed : IsClosed (V_cap : Set V))
    (hinv : ∀ v ∈ V_cap, S_F v ∈ V_cap) {σ_F_high : ℝ} (hhigh_pos : 0 < σ_F_high)
    (hhigh : S_F.LowerFormBoundOn V_cap σ_F_high)
    (hcap : ∀ w ∈ V_cap, perturbedPinnOp S_P E_P w = 0) {v : V} (hv : v ∈ V_cap) :
    ‖perturbedRnErrorOp S_F hSF S_P E_P α hα.le v‖ ≤ (α / (α + σ_F_high)) * ‖v‖ ∧
      α / (α + σ_F_high) < 1 := by
  refine ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
  rw [perturbedRnErrorOp_exact_cap_apply S_F hSF S_P E_P α hα.le V_cap hclosed hinv hcap hv,
    norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  calc α * ‖robinInv S_F hSF hα.le v‖
      ≤ α * ((1 / (α + σ_F_high)) * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (norm_robinInv_restrict_le S_F hSF hα.le V_cap hclosed hinv hhigh_pos hhigh hv)
            hα.le
    _ = (α / (α + σ_F_high)) * ‖v‖ := by ring

/-- Approximate spectral-cap contraction on `V_cap`: if `‖(S_P + E_P) w‖ ≤ δ * ‖w‖` on `V_cap`
with `0 ≤ δ < σ_F_high`, then `‖T_hat(α) v‖ ≤ ((α + δ) / (α + σ_F_high)) * ‖v‖` with
`(α + δ) / (α + σ_F_high) < 1`. -/
theorem norm_perturbedRnErrorOp_approx_cap_le (S_F : V →L[ℝ] V) {σ_F_min : ℝ}
    (hSF : IsCoerciveOp S_F σ_F_min) (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    (V_cap : Submodule ℝ V) (hclosed : IsClosed (V_cap : Set V))
    (hinv : ∀ v ∈ V_cap, S_F v ∈ V_cap) {σ_F_high δ : ℝ} (hhigh_pos : 0 < σ_F_high)
    (hhigh : S_F.LowerFormBoundOn V_cap σ_F_high)
    (hδ0 : 0 ≤ δ) (hδlt : δ < σ_F_high)
    (hcap : ∀ w ∈ V_cap, ‖perturbedPinnOp S_P E_P w‖ ≤ δ * ‖w‖) {v : V} (hv : v ∈ V_cap) :
    ‖perturbedRnErrorOp S_F hSF S_P E_P α hα v‖ ≤ ((α + δ) / (α + σ_F_high)) * ‖v‖ ∧
      (α + δ) / (α + σ_F_high) < 1 := by
  let w := robinInv S_F hSF hα v
  have hw_mem : w ∈ V_cap := robinInv_mem_invariant_submodule S_F hSF hα V_cap hclosed hinv hv
  have hres : ‖w‖ ≤ (1 / (α + σ_F_high)) * ‖v‖ :=
    norm_robinInv_restrict_le S_F hSF hα V_cap hclosed hinv hhigh_pos hhigh hv
  have hstep : ‖perturbedRnErrorOp S_F hSF S_P E_P α hα v‖ ≤ (α + δ) * ‖w‖ := by
    rw [perturbedRnErrorOp_def, rnErrorOp_def, ContinuousLinearMap.comp_apply,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    calc ‖α • w - perturbedPinnOp S_P E_P w‖
        ≤ ‖α • w‖ + ‖perturbedPinnOp S_P E_P w‖ := norm_sub_le _ _
      _ ≤ α * ‖w‖ + δ * ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
          exact add_le_add_right (hcap w hw_mem) _
      _ = (α + δ) * ‖w‖ := by ring
  refine ⟨?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
  calc ‖perturbedRnErrorOp S_F hSF S_P E_P α hα v‖
      ≤ (α + δ) * ‖w‖ := hstep
    _ ≤ (α + δ) * ((1 / (α + σ_F_high)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hres (add_nonneg hα hδ0)
    _ = ((α + δ) / (α + σ_F_high)) * ‖v‖ := by ring

private def e2CLM (a b c d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
private lemma e2CLM_apply_zero (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    e2CLM a b c d v 0 = a * v 0 + b * v 1 := rfl

@[simp]
private lemma e2CLM_apply_one (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    e2CLM a b c d v 1 = c * v 0 + d * v 1 := rfl

private lemma e2CLM_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma e2CLM_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

/-- Genuine non-commuting eigenbasis-mismatch witness on `EuclideanSpace ℝ (Fin 2)`:
`S_F = diag(1, 10)` in the standard basis and `S_P` has eigenvalues `(1, 100)` in the `45°`
rotated orthonormal basis `(e₀ + e₁)/√2, (e₀ - e₁)/√2` (so `S_P` has matrix `[[50.5, -49.5],
[-49.5, 50.5]]`). Both `S_F` and `S_P` are symmetric and coercive (`IsCoerciveOp`), yet do NOT
commute (`S_F.comp S_P ≠ S_P.comp S_F`). At `α = 5`, the exact `rnErrorOp` diverges strongly
(`1 < ‖rnErrorOp‖`, verified by `‖T_RN(5) (e₀ - e₁)‖ > ‖e₀ - e₁‖`), while a spectral cap `E_P`
zeroing the high `S_P`-mode opens a contractive band where `effectiveRnRate < 1`. -/
theorem exists_noncommuting_cap_opens_contractive_band :
    ∃ (S_F S_P E_P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (σ_F σ_P α : ℝ) (hSF : IsCoerciveOp S_F σ_F) (hα : 0 < α),
      IsCoerciveOp S_P σ_P ∧
      S_F.toLinearMap.IsSymmetric ∧ S_P.toLinearMap.IsSymmetric ∧
      S_F.comp S_P ≠ S_P.comp S_F ∧
      1 < ‖rnErrorOp S_F hSF S_P α hα.le‖ ∧
      effectiveRnRate S_F hSF S_P E_P α hα.le < 1 := by
  let S_F := e2CLM 1 0 0 10
  let S_P := e2CLM (101 / 2) (-99 / 2) (-99 / 2) (101 / 2)
  let E_P := e2CLM (-50) 50 50 (-50)
  have hSF : IsCoerciveOp S_F 1 := by
    rw [isCoerciveOp_iff]
    refine ⟨by norm_num, fun v ↦ ?_⟩
    rw [e2CLM_inner, e2CLM_norm_sq]
    simp only [S_F, e2CLM_apply_zero, e2CLM_apply_one]
    nlinarith [sq_nonneg (v 1)]
  have hSP : IsCoerciveOp S_P 1 := by
    rw [isCoerciveOp_iff]
    refine ⟨by norm_num, fun v ↦ ?_⟩
    rw [e2CLM_inner, e2CLM_norm_sq]
    simp only [S_P, e2CLM_apply_zero, e2CLM_apply_one]
    nlinarith [sq_nonneg (v 0 - v 1)]
  have hSF_sym : S_F.toLinearMap.IsSymmetric := fun u v ↦ by
    change ⟪S_F u, v⟫_ℝ = ⟪u, S_F v⟫_ℝ
    rw [e2CLM_inner, e2CLM_inner]
    simp only [S_F, e2CLM_apply_zero, e2CLM_apply_one]; ring
  have hSP_sym : S_P.toLinearMap.IsSymmetric := fun u v ↦ by
    change ⟪S_P u, v⟫_ℝ = ⟪u, S_P v⟫_ℝ
    rw [e2CLM_inner, e2CLM_inner]
    simp only [S_P, e2CLM_apply_zero, e2CLM_apply_one]; ring
  have hnoncomm : S_F.comp S_P ≠ S_P.comp S_F := by
    intro heq
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      T e0 1) heq
    simp only [ContinuousLinearMap.comp_apply, S_F, S_P, e2CLM_apply_zero, e2CLM_apply_one,
      e0] at h0
    norm_num at h0
  have hα : (0 : ℝ) < 5 := by norm_num
  have hdiv_norm : 1 < ‖rnErrorOp S_F hSF S_P 5 hα.le‖ := by
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hw_norm_sq : ‖w‖ ^ 2 = 2 := by
      rw [e2CLM_norm_sq]; simp [w]; norm_num
    let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 6, -1 / 15]
    have hrob_u0 : robinOp S_F 5 u0 = w := by
      ext i; fin_cases i
      · change (robinOp S_F 5 u0) 0 = w 0
        rw [robinOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [S_F]; rw [e2CLM_apply_zero]
        have hu0 : u0 0 = 1 / 6 := rfl
        have hu1 : u0 1 = -1 / 15 := rfl
        have hw0 : w 0 = 1 := rfl
        rw [hu0, hu1, hw0]; norm_num
      · change (robinOp S_F 5 u0) 1 = w 1
        rw [robinOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [S_F]; rw [e2CLM_apply_one]
        have hu0 : u0 0 = 1 / 6 := rfl
        have hu1 : u0 1 = -1 / 15 := rfl
        have hw1 : w 1 = -1 := rfl
        rw [hu0, hu1, hw1]; norm_num
    have hrob_inv_w : robinInv S_F hSF hα.le w = u0 := by
      rw [← hrob_u0, robinInv_robinOp_apply]
    have hT_w0 : (rnErrorOp S_F hSF S_P 5 hα.le w) 0 = (-653 / 60 : ℝ) := by
      rw [rnErrorOp_def, ContinuousLinearMap.comp_apply, hrob_inv_w, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [S_P]; rw [e2CLM_apply_zero]
      have hu0 : u0 0 = 1 / 6 := rfl
      have hu1 : u0 1 = -1 / 15 := rfl
      rw [hu0, hu1]; norm_num
    have hT_w1 : (rnErrorOp S_F hSF S_P 5 hα.le w) 1 = (677 / 60 : ℝ) := by
      rw [rnErrorOp_def, ContinuousLinearMap.comp_apply, hrob_inv_w, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [S_P]; rw [e2CLM_apply_one]
      have hu0 : u0 0 = 1 / 6 := rfl
      have hu1 : u0 1 = -1 / 15 := rfl
      rw [hu0, hu1]; norm_num
    have hT_w_norm_sq : 2 < ‖rnErrorOp S_F hSF S_P 5 hα.le w‖ ^ 2 := by
      rw [e2CLM_norm_sq, hT_w0, hT_w1]; norm_num
    have hle := (rnErrorOp S_F hSF S_P 5 hα.le).le_opNorm w
    have hsq : ‖rnErrorOp S_F hSF S_P 5 hα.le w‖ ^ 2 ≤
        ‖rnErrorOp S_F hSF S_P 5 hα.le‖ ^ 2 * ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg (rnErrorOp S_F hSF S_P 5 hα.le w),
        mul_nonneg (norm_nonneg (rnErrorOp S_F hSF S_P 5 hα.le)) (norm_nonneg w)]
    rw [hw_norm_sq] at hsq
    nlinarith [hT_w_norm_sq, norm_nonneg (rnErrorOp S_F hSF S_P 5 hα.le)]
  have hcap_norm : effectiveRnRate S_F hSF S_P E_P 5 hα.le < 1 := by
    rw [effectiveRnRate_def, perturbedRnErrorOp_def]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_)
      (by norm_num : (4 / 5 : ℝ) < 1)
    let u := robinInv S_F hSF hα.le v
    have hv_eq : v = robinOp S_F 5 u := (robinOp_robinInv_apply S_F hSF hα.le v).symm
    have hv0 : v 0 = 6 * u 0 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hv_eq
      simp only [robinOp_apply, S_F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        e2CLM_apply_zero] at h
      linarith
    have hv1 : v 1 = 15 * u 1 := by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hv_eq
      simp only [robinOp_apply, S_F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        e2CLM_apply_one] at h
      linarith
    have hTv0 : rnErrorOp S_F hSF (perturbedPinnOp S_P E_P) 5 hα.le v 0 =
        (45 / 60) * v 0 + (-5 / 150) * v 1 := by
      rw [rnErrorOp_def, ContinuousLinearMap.comp_apply]
      change ((5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        perturbedPinnOp S_P E_P) u 0 = _
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, perturbedPinnOp_apply,
        S_P, E_P, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2CLM_apply_zero]
      rw [hv0, hv1]; ring
    have hTv1 : rnErrorOp S_F hSF (perturbedPinnOp S_P E_P) 5 hα.le v 1 =
        (-5 / 60) * v 0 + (45 / 150) * v 1 := by
      rw [rnErrorOp_def, ContinuousLinearMap.comp_apply]
      change ((5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        perturbedPinnOp S_P E_P) u 1 = _
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, perturbedPinnOp_apply,
        S_P, E_P, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2CLM_apply_one]
      rw [hv0, hv1]; ring
    have hsq : ‖rnErrorOp S_F hSF (perturbedPinnOp S_P E_P) 5 hα.le v‖ ^ 2 ≤
        ((4 / 5 : ℝ) * ‖v‖) ^ 2 := by
      rw [e2CLM_norm_sq, hTv0, hTv1, mul_pow, e2CLM_norm_sq]
      nlinarith [sq_nonneg (v 0 + 3 * v 1), sq_nonneg (v 1)]
    nlinarith [norm_nonneg (rnErrorOp S_F hSF (perturbedPinnOp S_P E_P) 5 hα.le v),
      norm_nonneg v]
  exact ⟨S_F, S_P, E_P, 1, 1, 5, hSF, hα, hSP, hSF_sym, hSP_sym, hnoncomm, hdiv_norm, hcap_norm⟩

end SpectralCap

/-! ### 3. Loss-Controlled Floor: Coercive Elliptic Stability -/

section LossFloor

variable {W R_bulk R_bdy V : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup R_bulk] [InnerProductSpace ℝ R_bulk]
  [NormedAddCommGroup R_bdy] [InnerProductSpace ℝ R_bdy]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Strong-form PINN residual training loss
`L_P(u) = ‖L_pde u - f‖² + ‖B_neu u + g‖²` for the Neumann/Robin subdomain problem. -/
def pinnResidualLoss (L_pde : W →L[ℝ] R_bulk) (B_neu : W →L[ℝ] R_bdy)
    (f : R_bulk) (g : R_bdy) (u : W) : ℝ :=
  ‖L_pde u - f‖ ^ 2 + ‖B_neu u + g‖ ^ 2

theorem pinnResidualLoss_def (L_pde : W →L[ℝ] R_bulk) (B_neu : W →L[ℝ] R_bdy)
    (f : R_bulk) (g : R_bdy) (u : W) :
    pinnResidualLoss L_pde B_neu f g u = ‖L_pde u - f‖ ^ 2 + ‖B_neu u + g‖ ^ 2 := by rfl

/-- Non-negativity of the strong-form squared PINN residual loss `pinnResidualLoss`. -/
theorem pinnResidualLoss_nonneg (L_pde : W →L[ℝ] R_bulk) (B_neu : W →L[ℝ] R_bdy)
    (f : R_bulk) (g : R_bdy) (u : W) :
    0 ≤ pinnResidualLoss L_pde B_neu f g u := by
  rw [pinnResidualLoss_def]; positivity

section LossFloorComplete
variable [CompleteSpace W] [CompleteSpace R_bulk] [CompleteSpace R_bdy]

/-- Elliptic stability from Hilbert-space normal-equation coercivity: if the normal operator
`L_pde^* L_pde + B_neu^* B_neu` is `(μ ^ 2)`-coercive (`0 < μ`), then every `w : W` satisfies
`μ * ‖w‖ ≤ √(‖L_pde w‖² + ‖B_neu w‖²)`. -/
theorem elliptic_stability_of_coercive
    (L_pde : W →L[ℝ] R_bulk) (B_neu : W →L[ℝ] R_bdy) {μ : ℝ} (hμ : 0 < μ)
    (hcoer : IsCoerciveOp (L_pde.adjoint.comp L_pde + B_neu.adjoint.comp B_neu) (μ ^ 2))
    (w : W) :
    μ * ‖w‖ ≤ Real.sqrt (‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2) := by
  have hinner :
      ⟪(L_pde.adjoint.comp L_pde + B_neu.adjoint.comp B_neu) w, w⟫_ℝ =
        ‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2 := by
    rw [add_apply, inner_add_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hsq : (μ * ‖w‖) ^ 2 ≤ ‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2 := by
    rw [mul_pow, ← hinner]
    exact hcoer.le_inner w
  calc μ * ‖w‖ = Real.sqrt ((μ * ‖w‖) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg hμ.le (norm_nonneg w))).symm
    _ ≤ Real.sqrt (‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2) := Real.sqrt_le_sqrt hsq

/-- A-posteriori elliptic loss-to-trace bound from Hilbert-space normal coercivity: if
`L_pde^* L_pde + B_neu^* B_neu` is `(μ ^ 2)`-coercive (`0 < μ`), `L_pde u_exact = f`, and
`B_neu u_exact = -g`, then
`‖γ_tr u - γ_tr u_exact‖ ≤ (‖γ_tr‖ / μ) * √(pinnResidualLoss L_pde B_neu f g u)`. -/
theorem trace_error_le_of_elliptic_stability
    (L_pde : W →L[ℝ] R_bulk) (B_neu : W →L[ℝ] R_bdy) (γ_tr : W →L[ℝ] V)
    {μ : ℝ} (hμ : 0 < μ)
    (hcoer : IsCoerciveOp (L_pde.adjoint.comp L_pde + B_neu.adjoint.comp B_neu) (μ ^ 2))
    {f : R_bulk} {g : R_bdy} {u_exact : W}
    (hpde : L_pde u_exact = f) (hbdy : B_neu u_exact = -g) (u : W) :
    ‖γ_tr u - γ_tr u_exact‖ ≤
      (‖γ_tr‖ / μ) * Real.sqrt (pinnResidualLoss L_pde B_neu f g u) := by
  let w := u - u_exact
  have hLw : L_pde w = L_pde u - f := by rw [map_sub, hpde]
  have hBw : B_neu w = B_neu u + g := by rw [map_sub, hbdy, sub_neg_eq_add]
  have hloss : ‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2 = pinnResidualLoss L_pde B_neu f g u := by
    rw [hLw, hBw, pinnResidualLoss_def]
  have hstab : ‖w‖ ≤ (1 / μ) * Real.sqrt (‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2) := by
    have hmul := elliptic_stability_of_coercive L_pde B_neu hμ hcoer w
    rw [one_div_mul_eq_div, le_div_iff₀ hμ, mul_comm]
    exact hmul
  calc ‖γ_tr u - γ_tr u_exact‖ = ‖γ_tr w‖ := by rw [← map_sub]
    _ ≤ ‖γ_tr‖ * ‖w‖ := γ_tr.le_opNorm w
    _ ≤ ‖γ_tr‖ * ((1 / μ) * Real.sqrt (‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hstab (norm_nonneg γ_tr)
    _ = (‖γ_tr‖ / μ) * Real.sqrt (pinnResidualLoss L_pde B_neu f g u) := by
        rw [hloss, ← mul_assoc, mul_one_div]

/-- Loss-controlled RN plateau bound: under normal-equation coercivity
`IsCoerciveOp (L_pde^* L_pde + B_neu^* B_neu) (μ ^ 2)` (`0 < μ`), the asymptotic RN plateau is
bounded by `((1 / (α + σ_F_min)) * ((‖γ_tr‖ / μ) * √L_tol)) / (1 - ρ_hat)`, scaling linearly
in `√L_tol`. -/
theorem limsup_norm_inexactRn_iterate_le_loss [CompleteSpace V]
    (S_F : V →L[ℝ] V) {σ_F_min : ℝ} (hSF : IsCoerciveOp S_F σ_F_min)
    (S_P E_P : V →L[ℝ] V) (α : ℝ) (hα : 0 ≤ α)
    (hrate : effectiveRnRate S_F hSF S_P E_P α hα < 1)
    (L_pde : W →L[ℝ] R_bulk) (B_neu : W →L[ℝ] R_bdy) (γ_tr : W →L[ℝ] V)
    {μ L_tol : ℝ} (hμ : 0 < μ)
    (hcoer : IsCoerciveOp (L_pde.adjoint.comp L_pde + B_neu.adjoint.comp B_neu) (μ ^ 2))
    (f : ℕ → R_bulk) (g : ℕ → R_bdy) (u u_exact : ℕ → W)
    (hpde : ∀ k, L_pde (u_exact k) = f k) (hbdy : ∀ k, B_neu (u_exact k) = -g k)
    (hloss_tol : ∀ k, pinnResidualLoss L_pde B_neu (f k) (g k) (u k) ≤ L_tol)
    (e r_tilde : ℕ → V)
    (hrec : ∀ k : ℕ, e (k + 1) = perturbedRnErrorOp S_F hSF S_P E_P α hα (e k) + r_tilde k)
    (hr : ∀ k : ℕ, ‖r_tilde k‖ ≤ (1 / (α + σ_F_min)) * ‖γ_tr (u k) - γ_tr (u_exact k)‖) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖) ∧
      Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤
        ((1 / (α + σ_F_min)) * ((‖γ_tr‖ / μ) * Real.sqrt L_tol)) /
          (1 - effectiveRnRate S_F hSF S_P E_P α hα) := by
  have hden : 0 < α + σ_F_min := by linarith [hSF.pos]
  have hL : 0 ≤ L_tol :=
    (pinnResidualLoss_nonneg L_pde B_neu (f 0) (g 0) (u 0)).trans (hloss_tol 0)
  have hε_nonneg : 0 ≤ (‖γ_tr‖ / μ) * Real.sqrt L_tol := by positivity
  have hr_tol : ∀ k : ℕ,
      ‖r_tilde k‖ ≤ (1 / (α + σ_F_min)) * ((‖γ_tr‖ / μ) * Real.sqrt L_tol) := fun k ↦ by
    have htr_err : ‖γ_tr (u k) - γ_tr (u_exact k)‖ ≤
        (‖γ_tr‖ / μ) * Real.sqrt (pinnResidualLoss L_pde B_neu (f k) (g k) (u k)) :=
      trace_error_le_of_elliptic_stability L_pde B_neu γ_tr hμ hcoer
        (hpde k) (hbdy k) (u k)
    have hsqrt_le : Real.sqrt (pinnResidualLoss L_pde B_neu (f k) (g k) (u k)) ≤
        Real.sqrt L_tol := Real.sqrt_le_sqrt (hloss_tol k)
    have hprod : ‖γ_tr (u k) - γ_tr (u_exact k)‖ ≤ (‖γ_tr‖ / μ) * Real.sqrt L_tol :=
      htr_err.trans (mul_le_mul_of_nonneg_left hsqrt_le (div_nonneg (norm_nonneg γ_tr) hμ.le))
    exact (hr k).trans (mul_le_mul_of_nonneg_left hprod (by positivity))
  exact limsup_norm_inexactRn_iterate_le S_F hSF S_P E_P α hα hrate
    ((‖γ_tr‖ / μ) * Real.sqrt L_tol) hε_nonneg e r_tilde hrec hr_tol

end LossFloorComplete

/-- Concrete non-vacuity witness for `LossFloor` on `EuclideanSpace ℝ (Fin 2)`: the coupled
bulk-and-Neumann boundary operator pair `L_pde = diag(2, 3)` and `B_neu = diag(1, 0)` (nonzero
boundary flux on mode `0`, Dirichlet-interior constraint on mode `1`) satisfies normal-equation
coercivity `IsCoerciveOp (L_pde^* L_pde + B_neu^* B_neu) (√5 ^ 2)`. -/
theorem exists_concrete_normal_elliptic_coercivity :
    ∃ (L_pde B_neu : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (μ : ℝ),
      0 < μ ∧
      IsCoerciveOp (L_pde.adjoint.comp L_pde + B_neu.adjoint.comp B_neu) (μ ^ 2) := by
  let L_pde : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := e2CLM 2 0 0 3
  let B_neu : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := e2CLM 1 0 0 0
  let μ : ℝ := Real.sqrt 5
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hcoer : IsCoerciveOp (L_pde.adjoint.comp L_pde + B_neu.adjoint.comp B_neu) (μ ^ 2) := by
    rw [isCoerciveOp_iff]
    refine ⟨by dsimp [μ]; positivity, fun w ↦ ?_⟩
    have hinner :
        ⟪(L_pde.adjoint.comp L_pde + B_neu.adjoint.comp B_neu) w, w⟫_ℝ =
          ‖L_pde w‖ ^ 2 + ‖B_neu w‖ ^ 2 := by
      rw [add_apply, inner_add_left, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    rw [hinner, e2CLM_norm_sq, e2CLM_norm_sq, e2CLM_norm_sq]
    simp only [L_pde, B_neu, e2CLM_apply_zero, e2CLM_apply_one]
    have hμ2 : μ ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [hμ2]
    nlinarith [sq_nonneg (w 1)]
  exact ⟨L_pde, B_neu, μ, hμ, hcoer⟩

end LossFloor

/-! ### 4. Fourier Rayleigh Steklov Probe and 2D Slab Non-Vacuity Bridge -/

section FourierProbeAndBridge

section ProbeDefs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Over `ℝ`, Mathlib's `ContinuousLinearMap.rayleighQuotient` equals the normalized inner-product
projection `⟪S φ, φ⟫_ℝ / ⟪φ, φ⟫_ℝ` used by the Fourier Steklov probe. -/
theorem rayleighQuotient_eq_inner_div_inner (S : V →L[ℝ] V) (φ : V) :
    S.rayleighQuotient φ = ⟪S φ, φ⟫_ℝ / ⟪φ, φ⟫_ℝ := by
  simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]

/-- Guarded exact eigenvalue recovery: if `S φ = σ • φ` and `φ ≠ 0`, then
`S.rayleighQuotient φ = σ`. -/
theorem rayleighQuotient_eq_of_eigenvector (S : V →L[ℝ] V) {φ : V} (hφ : φ ≠ 0) {σ : ℝ}
    (heig : S φ = σ • φ) :
    S.rayleighQuotient φ = σ := by
  have hden : ⟪φ, φ⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
  rw [rayleighQuotient_eq_inner_div_inner, heig, real_inner_smul_left,
    mul_div_cancel_right₀ _ hden]

/-- Perturbation accuracy and cap collapse of `ContinuousLinearMap.rayleighQuotient` on
`perturbedPinnOp S E_P`:
1. `|(perturbedPinnOp S E_P).rayleighQuotient φ - σ| ≤ ‖E_P‖` when `S φ = σ • φ` (`φ ≠ 0`);
2. `(perturbedPinnOp S E_P).rayleighQuotient φ = σ` whenever `E_P φ = 0` (resolved band);
3. `(perturbedPinnOp S E_P).rayleighQuotient φ = 0` whenever `(S + E_P) φ = 0` (capped band). -/
theorem abs_rayleighQuotient_perturbed_sub_le (S E_P : V →L[ℝ] V)
    {φ : V} (hφ : φ ≠ 0) {σ : ℝ} (heig : S φ = σ • φ) :
    |(perturbedPinnOp S E_P).rayleighQuotient φ - σ| ≤ ‖E_P‖ ∧
      (E_P φ = 0 → (perturbedPinnOp S E_P).rayleighQuotient φ = σ) ∧
      (perturbedPinnOp S E_P φ = 0 → (perturbedPinnOp S E_P).rayleighQuotient φ = 0) := by
  have hdiff : (perturbedPinnOp S E_P).rayleighQuotient φ - σ = E_P.rayleighQuotient φ := by
    rw [perturbedPinnOp_def, ContinuousLinearMap.rayleighQuotient_add,
      rayleighQuotient_eq_of_eigenvector S hφ heig, add_sub_cancel_left]
  refine ⟨?_, fun hres ↦ ?_, fun hcap ↦ ?_⟩
  · rw [hdiff]
    exact E_P.rayleighQuotient_le_norm φ
  · have hE0 : E_P.rayleighQuotient φ = 0 := by
      rw [rayleighQuotient_eq_inner_div_inner, hres, inner_zero_left, zero_div]
    linarith
  · rw [rayleighQuotient_eq_inner_div_inner, hcap, inner_zero_left, zero_div]

end ProbeDefs

/-- Exact `L²(0, W)` Fourier-mode projection recovery on `slabLateralMode`:
for any finite linear combination `g x = ∑ j ∈ s, c j * slabLateralMode W j x` (`0 < W`,
`k ∈ s`, `1 ≤ k`), the normalized `L²(0, W)` Rayleigh projection onto `slabLateralMode W k`
recovers `c k` exactly. -/
theorem slab_fourier_probe_projection {W : ℝ} (hW : 0 < W) (s : Finset ℕ) (c : ℕ → ℝ)
    {k : ℕ} (hk_mem : k ∈ s) (hk_pos : 1 ≤ k) :
    let g := fun x : ℝ ↦ ∑ j ∈ s, c j * slabLateralMode W j x
    (∫ x in (0 : ℝ)..W, g x * slabLateralMode W k x) /
      (∫ x in (0 : ℝ)..W, slabLateralMode W k x * slabLateralMode W k x) = c k := by
  intro g
  have hint : ∀ j ∈ s,
      IntervalIntegrable (fun x ↦ c j * (slabLateralMode W j x * slabLateralMode W k x))
        MeasureTheory.volume 0 W := fun j _ ↦
    (intervalIntegrable_slabLateralMode_mul W j k 0 W).const_mul (c j)
  have h_prod : (fun x ↦ g x * slabLateralMode W k x) =
      fun x ↦ ∑ j ∈ s, c j * (slabLateralMode W j x * slabLateralMode W k x) := by
    ext x
    dsimp [g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hnum : (∫ x in (0 : ℝ)..W, g x * slabLateralMode W k x) = c k * (W / 2) := by
    rw [h_prod, intervalIntegral.integral_finsetSum hint]
    have hterm : ∀ j ∈ s,
        (∫ x in (0 : ℝ)..W, c j * (slabLateralMode W j x * slabLateralMode W k x)) =
          if j = k then c k * (W / 2) else 0 := fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul]
      split_ifs with hjk
      · subst hjk
        rw [slabLateralMode_sq_integral_pos hW hk_pos]
      · rw [slabLateralMode_orthogonal hW hjk, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left_iff]
    intro hnot; exfalso; exact hnot hk_mem
  rw [hnum, slabLateralMode_sq_integral_pos hW hk_pos, mul_div_cancel_right₀ _ (by linarith)]

private lemma norm_diag_finK {K : ℕ} (hK : 1 ≤ K) (T : EuclideanSpace ℝ (Fin K) →L[ℝ]
    EuclideanSpace ℝ (Fin K)) {μ : Fin K → ℝ}
    (hT : ∀ k : Fin K, T (EuclideanSpace.basisFun (Fin K) ℝ k) = μ k •
      EuclideanSpace.basisFun (Fin K) ℝ k) :
    ‖T‖ = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ |μ k|) := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let b := EuclideanSpace.basisFun (Fin K) ℝ
  let M := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ |μ k|)
  have hM0 : 0 ≤ M := (abs_nonneg (μ hne.some)).trans
    (Finset.le_sup' (f := fun k ↦ |μ k|) (Finset.mem_univ hne.some))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM0 fun v ↦ ?_) ?_
  · have hT_inner : ∀ k : Fin K, ⟪b k, T v⟫_ℝ = μ k * ⟪b k, v⟫_ℝ := fun k ↦ by
      classical
      have hv : T v = ∑ j : Fin K, (⟪b j, v⟫_ℝ * μ j) • b j := by
        conv_lhs => rw [← b.sum_repr' v]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hT j, smul_smul]
      rw [hv, inner_sum]
      have hterm : ∀ j : Fin K, ⟪b k, (⟪b j, v⟫_ℝ * μ j) • b j⟫_ℝ =
          if k = j then μ k * ⟪b k, v⟫_ℝ else 0 := fun j ↦ by
        rw [real_inner_smul_right, b.inner_eq_ite]
        split_ifs with hkj <;> [subst hkj; skip] <;> ring
      simp_rw [hterm]
      simp
    have hsq : ‖T v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
      rw [← b.sum_sq_inner_right (T v), mul_pow, ← b.sum_sq_inner_right v, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hT_inner k, mul_pow, ← sq_abs (μ k)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _)
          (Finset.le_sup' (f := fun j ↦ |μ j|) (Finset.mem_univ k)) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (T v), mul_nonneg hM0 (norm_nonneg v)]
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    calc |μ k| = ‖T (b k)‖ := by rw [hT k, norm_smul, b.norm_eq_one k, mul_one, Real.norm_eq_abs]
      _ ≤ ‖T‖ * ‖b k‖ := T.le_opNorm (b k)
      _ = ‖T‖ := by rw [b.norm_eq_one k, mul_one]

/-- End-to-end intended-domain non-vacuity bridge combining continuum stacked-slab spectra,
shared positive eigenbasis, and the inexact-PINN RN floor on `EuclideanSpace ℝ (Fin (m + 2))`:
for any positive stacked-slab physical parameters (`0 < W, L_F, L_P, κ_F, κ_P`) and cutoff index
`k_star : Fin (m + 2)`, the genuine 2D slab Steklov spectra
`slabSteklov κ_F L_F (slabWavenumber W (k+1))` and `slabSteklov κ_P L_P (slabWavenumber W (k+1))`
instantiate `HasSharedPosEigenbasis` and `IsCoerciveOp`, and under a high-mode spectral cap `E_P`
zeroing modes `k_star < k` with `(1/2) max_{j ≤ k_star} max(0, σ_P j - σ_F j) < α`, both
`effectiveRnRate < 1` and the full asymptotic `O(ε_P)` floor bound hold unconditionally on the
genuine 2D continuum PDE spectra. -/
theorem coupled_two_slab_inexact_pinn_rn_contraction (m : ℕ)
    {W L_F L_P κ_F κ_P : ℝ} (hW : 0 < W) (hLF : 0 < L_F) (hLP : 0 < L_P)
    (hκF : 0 < κ_F) (hκP : 0 < κ_P) (k_star : Fin (m + 2))
    {α : ℝ} (hα_band :
      (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 2) ↦
        max 0 ((if k ≤ k_star then slabSteklov κ_P L_P (slabWavenumber W (k.1 + 1)) else 0) -
          slabSteklov κ_F L_F (slabWavenumber W (k.1 + 1)))) < α)
    (ε_P : ℝ) (hε : 0 ≤ ε_P)
    (e r_tilde : ℕ → EuclideanSpace ℝ (Fin (m + 2))) :
    let b := EuclideanSpace.basisFun (Fin (m + 2)) ℝ
    let σ_F : Fin (m + 2) → ℝ := fun k ↦ slabSteklov κ_F L_F (slabWavenumber W (k.1 + 1))
    let σ_P : Fin (m + 2) → ℝ := fun k ↦ slabSteklov κ_P L_P (slabWavenumber W (k.1 + 1))
    let S_F := diagOp b σ_F
    let S_P := diagOp b σ_P
    let E_P := diagOp b (fun k ↦ if k ≤ k_star then 0 else -σ_P k)
    HasSharedPosEigenbasis b S_F S_P σ_F σ_P ∧
      ∃ (hSF : IsCoerciveOp S_F (sigmaMin σ_F))
        (hα : 0 ≤ α),
        effectiveRnRate S_F hSF S_P E_P α hα < 1 ∧
        ((∀ k : ℕ, e (k + 1) = perturbedRnErrorOp S_F hSF S_P E_P α hα (e k) + r_tilde k) →
         (∀ k : ℕ, ‖r_tilde k‖ ≤ (1 / (α + sigmaMin σ_F)) * ε_P) →
         Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖) ∧
           Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤
             ((1 / (α + sigmaMin σ_F)) * ε_P) /
               (1 - effectiveRnRate S_F hSF S_P E_P α hα)) := by
  intro b σ_F σ_P S_F S_P E_P
  have hq_pos : ∀ k : Fin (m + 2), 0 < slabWavenumber W (k.1 + 1) := fun k ↦ by
    rw [slabWavenumber_def]
    exact div_pos (mul_pos (by exact_mod_cast Nat.succ_pos k.1) Real.pi_pos) hW
  have hσF_pos : ∀ k : Fin (m + 2), 0 < σ_F k := fun k ↦ slabSteklov_pos hκF hLF (hq_pos k)
  have hσP_pos : ∀ k : Fin (m + 2), 0 < σ_P k := fun k ↦ slabSteklov_pos hκP hLP (hq_pos k)
  have hbasis : HasSharedPosEigenbasis b S_F S_P σ_F σ_P :=
    hasSharedPosEigenbasis_diagOp b hσF_pos hσP_pos
  have hSF_raw : IsCoerciveOp S_F (Finset.univ.inf' Finset.univ_nonempty σ_F) :=
    hbasis.isCoerciveOp_F
  have hSF : IsCoerciveOp S_F (sigmaMin σ_F) := by rwa [sigmaMin_def]
  let σ_hat : Fin (m + 2) → ℝ := fun k ↦ if k ≤ k_star then σ_P k else 0
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 2) ↦
      max 0 (σ_hat k - σ_F k)) :=
    (le_max_left 0 _).trans
      (Finset.le_sup' (f := fun k : Fin (m + 2) ↦ max 0 (σ_hat k - σ_F k))
        (Finset.mem_univ k_star))
  have hα_pos : 0 < α := lt_of_le_of_lt (mul_nonneg (by norm_num) hsup_nonneg) hα_band
  have hα_nonneg : 0 ≤ α := hα_pos.le
  have hThat_diag : ∀ k : Fin (m + 2),
      perturbedRnErrorOp S_F hSF S_P E_P α hα_nonneg (b k) =
        ((α - σ_hat k) / (α + σ_F k)) • b k := fun k ↦ by
    have hrob_inv : robinInv S_F hSF hα_nonneg (b k) = (α + σ_F k)⁻¹ • b k := by
      rw [robinInv_congr S_F hSF hSF_raw hα_nonneg hα_nonneg]
      exact HasSharedPosEigenbasis.robinInv_apply_basis hbasis hα_nonneg k
    have hrn : rnErrorOp S_F hSF S_P α hα_nonneg (b k) = ((α - σ_P k) / (α + σ_F k)) • b k := by
      rw [rnErrorOp_def, ContinuousLinearMap.comp_apply, hrob_inv, map_smul, sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, hbasis.apply_P k, ← sub_smul, smul_smul, inv_mul_eq_div]
    have hEP_k : E_P (b k) = (if k ≤ k_star then 0 else -σ_P k) • b k :=
      diagOp_apply_basis b (fun j ↦ if j ≤ k_star then 0 else -σ_P j) k
    rw [perturbedRnErrorOp_apply, hrn, hrob_inv, map_smul, hEP_k, smul_smul, ← sub_smul]
    congr 1
    dsimp [σ_hat]
    split_ifs <;> field_simp [(by linarith [hσF_pos k] : α + σ_F k ≠ 0)] <;> ring
  have hrate_eq : effectiveRnRate S_F hSF S_P E_P α hα_nonneg =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (m + 2) ↦ |α - σ_hat k| / (α + σ_F k)) := by
    rw [effectiveRnRate_def, norm_diag_finK (by omega : 1 ≤ m + 2)
      (perturbedRnErrorOp S_F hSF S_P E_P α hα_nonneg) hThat_diag]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
    have hden : 0 < α + σ_F k := by linarith [hσF_pos k]
    rw [abs_div, abs_of_pos hden]
  have hrate_lt : effectiveRnRate S_F hSF S_P E_P α hα_nonneg < 1 := by
    rw [hrate_eq, Finset.sup'_lt_iff]
    intro k _
    have hden : 0 < α + σ_F k := by linarith [hσF_pos k]
    have hgap : σ_hat k - σ_F k < 2 * α := by
      have hk_sup := Finset.le_sup' (f := fun j : Fin (m + 2) ↦ max 0 (σ_hat j - σ_F j))
        (Finset.mem_univ k)
      exact (le_max_right 0 (σ_hat k - σ_F k)).trans_lt (hk_sup.trans_lt (by linarith))
    have hσ_hat_nonneg : 0 ≤ σ_hat k := by
      dsimp [σ_hat]; split_ifs <;> [exact (hσP_pos k).le; exact le_rfl]
    rw [div_lt_one hden, abs_lt]
    exact ⟨by linarith, by linarith [hσF_pos k]⟩
  refine ⟨hbasis, hSF, hα_nonneg, hrate_lt, fun hrec hr ↦ ?_⟩
  exact limsup_norm_inexactRn_iterate_le S_F hSF S_P E_P α hα_nonneg hrate_lt
    ε_P hε e r_tilde hrec hr

end FourierProbeAndBridge

end Papers.arxiv_2606_14181

end
end
