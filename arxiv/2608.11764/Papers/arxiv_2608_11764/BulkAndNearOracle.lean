module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Francis Dixon, "Schur-Riesz
   Variational Enrichment: A Generalized Refinement Framework for Finite Elements",
   arXiv:2608.11764, https://arxiv.org/abs/2608.11764. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_11764.Defs
public import Papers.arxiv_2608_11764.ProspectiveAndCalculus

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bulk-Coverage Contraction, Near-Oracle Bounds, and Algorithm 3.1 (`arXiv:2608.11764`)

This module formalizes the global contraction, finite-run complexity, mixed-refinement
near-oracle, and adaptive-loop certification results of Matthew Francis Dixon,
*Schur--Riesz Refinement for Variational Approximation* (`arXiv:2608.11764`), under standard
Lean axioms.

## Main definitions
- `Papers.arxiv_2608_11764.poolGain`: exact aggregate gain `‖P_{W_m} r_m‖²` of an orthogonal
  candidate innovation subspace `W_m ⊆ Z_mᗮ`.
- `Papers.arxiv_2608_11764.coverageFraction` and
  `Papers.arxiv_2608_11764.retainedGainFraction`: observed coverage and retained-gain ratios
  (Eq. `eq:coverage-diagnostics`).
- `Papers.arxiv_2608_11764.enrichedSpace`: enriched image subspace obtained by adjoining a
  finite subset `S` of candidate blocks to `Z₀`.
- `Papers.arxiv_2608_11764.capturedGain` and `Papers.arxiv_2608_11764.marginalGain`:
  captured residual energy set function `ℱ(S)` (Eq. `eq:captured-gain-set-function`) and
  single-block marginal gain `ℱ(S ∪ {q}) - ℱ(S)`.
- `Papers.arxiv_2608_11764.jointBlock` and `Papers.arxiv_2608_11764.jointInnovationOp`:
  concatenated block operator and joint conditional innovation operator on `PiLp 2`.
- `Papers.arxiv_2608_11764.stepErrorBound`: step inexactness margin `2 max_{q ∉ S_m} Ξ_m(q)`.

## Main results
- **Theorem 3.5 (`thm:bulk-coverage`)**: `bulk_coverage_contraction`,
  `bulk_coverage_contraction_certified`, `bulk_coverage_geometric_rate`, and
  `bulk_coverage_geometric_convergence`.
- **Corollary 3.6 (`cor:finite-run-complexity`)**: `finite_run_residual_envelope`,
  `finite_run_batch_bound`, `finite_run_dimension_work_certificate`,
  `finite_run_dimension_work_certificate_of_injective`, and
  `finite_run_batch_dimension_work_certificate`.
- **Theorem 3.7 (`thm:mixed-near-oracle`, Appendix B)**: `marginalGain_eq_schurGain`,
  `norm_sq_schurResidual_jointInnovationOp`, `sum_marginalGain_ge_gamma_mul_gap`,
  `mixed_near_oracle_one_step`, `mixed_near_oracle_step`, `mixed_near_oracle_k`, and
  `mixed_near_oracle_residual_k`.
- **Algorithm 3.1 (`alg:hpc`) & Non-Vacuity**: `algorithm_candidate_gate_sound`,
  `algorithm_prospective_gate_sound`, `algorithm_step_contraction_sound`,
  `nonvacuity_bulk_and_near_oracle`, and `nonvacuity_finite_run_dimension_work`.
-/

public section

namespace Papers.arxiv_2608_11764

open scoped InnerProductSpace

/-! ### Bulk-coverage contraction -/

section BulkCoverage

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Exact aggregate residual-energy gain `‖P_W r‖²` of an orthogonal innovation subspace `W`. -/
noncomputable def poolGain (Z W : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (g : Y) : ℝ :=
  ‖W.starProjection (minresResidual Z g)‖ ^ 2

theorem poolGain_def (Z W : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (g : Y) :
    poolGain Z W g = ‖W.starProjection (minresResidual Z g)‖ ^ 2 := by
  rfl

/-- For `W ≤ Zᗮ`, the aggregate pool gain equals the squared residual drop from `Z` to `Z ⊔ W`. -/
theorem poolGain_eq_residual_drop {Z W : Submodule ℝ Y}
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] [(Z ⊔ W).HasOrthogonalProjection]
    (hW : W ≤ Zᗮ) (g : Y) :
    poolGain Z W g = ‖minresResidual Z g‖ ^ 2 - ‖minresResidual (Z ⊔ W) g‖ ^ 2 := by
  rw [poolGain_def, norm_sq_minresResidual_sub_of_le_orthogonal hW g]

/-- For `W ≤ Zᗮ`, the aggregate pool gain is bounded above by the squared residual norm. -/
theorem poolGain_le_norm_sq {Z W : Submodule ℝ Y}
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hW : W ≤ Zᗮ) (g : Y) :
    poolGain Z W g ≤ ‖minresResidual Z g‖ ^ 2 := by
  have _ : (Z ⊔ W).HasOrthogonalProjection := hasOrthogonalProjection_sup_of_le_orthogonal hW
  rw [poolGain_eq_residual_drop hW g]
  linarith [sq_nonneg ‖minresResidual (Z ⊔ W) g‖]

/-- Any valid coverage lower bound satisfies `α ≤ 1` when the current residual is nonzero. -/
theorem bulk_coverage_alpha_le_one {Z W : Submodule ℝ Y}
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hW : W ≤ Zᗮ) (g : Y)
    {G_pool_lo α : ℝ} (hG_pool_lo : G_pool_lo ≤ poolGain Z W g)
    (hα_cov : α * ‖minresResidual Z g‖ ^ 2 ≤ G_pool_lo) (hr_ne : minresResidual Z g ≠ 0) :
    α ≤ 1 := by
  have hle : α * ‖minresResidual Z g‖ ^ 2 ≤ ‖minresResidual Z g‖ ^ 2 :=
    hα_cov.trans (hG_pool_lo.trans (poolGain_le_norm_sq hW g))
  have hpos : 0 < ‖minresResidual Z g‖ ^ 2 := pow_pos (norm_pos_iff.2 hr_ne) 2
  nlinarith

/-- One-step bulk-coverage contraction of the squared minimum residual norm. -/
theorem bulk_coverage_contraction {Z_cur Z_next : Submodule ℝ Y}
    [Z_cur.HasOrthogonalProjection] [Z_next.HasOrthogonalProjection] (g : Y)
    {G_pool_lo G_sel_lo α θ : ℝ} (hθ : 0 ≤ θ)
    (hα_cov : α * ‖minresResidual Z_cur g‖ ^ 2 ≤ G_pool_lo)
    (hG_sel_lo : G_sel_lo ≤ ‖minresResidual Z_cur g‖ ^ 2 - ‖minresResidual Z_next g‖ ^ 2)
    (hθ_sel : θ * G_pool_lo ≤ G_sel_lo) :
    ‖minresResidual Z_next g‖ ^ 2 ≤ (1 - θ * α) * ‖minresResidual Z_cur g‖ ^ 2 := by
  have h1 : θ * (α * ‖minresResidual Z_cur g‖ ^ 2) ≤ θ * G_pool_lo :=
    mul_le_mul_of_nonneg_left hα_cov hθ
  nlinarith

/-- Certified one-step bulk-coverage contraction: for nonzero residual, the contraction factor
`1 - θ * α` lies in `[0, 1)` and bounds the updated squared residual. -/
theorem bulk_coverage_contraction_certified {Z_cur Z_next W : Submodule ℝ Y}
    [Z_cur.HasOrthogonalProjection] [Z_next.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hW : W ≤ Z_curᗮ) (g : Y) {G_pool_lo G_sel_lo α θ : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hG_pool_lo : G_pool_lo ≤ poolGain Z_cur W g)
    (hα_cov : α * ‖minresResidual Z_cur g‖ ^ 2 ≤ G_pool_lo)
    (hG_sel_lo : G_sel_lo ≤ ‖minresResidual Z_cur g‖ ^ 2 - ‖minresResidual Z_next g‖ ^ 2)
    (hθ_sel : θ * G_pool_lo ≤ G_sel_lo) (hr_ne : minresResidual Z_cur g ≠ 0) :
    0 ≤ 1 - θ * α ∧ 1 - θ * α < 1 ∧
      ‖minresResidual Z_next g‖ ^ 2 ≤ (1 - θ * α) * ‖minresResidual Z_cur g‖ ^ 2 := by
  have hα1 : α ≤ 1 := bulk_coverage_alpha_le_one hW g hG_pool_lo hα_cov hr_ne
  exact ⟨by nlinarith, by nlinarith, bulk_coverage_contraction g hθ.le hα_cov hG_sel_lo hθ_sel⟩

/-- Geometric decay rate of the squared minimum residual under uniform positive bulk-coverage
and retention lower bounds. -/
theorem bulk_coverage_geometric_rate (Z : ℕ → Submodule ℝ Y)
    [∀ m, (Z m).HasOrthogonalProjection] (g : Y) {α₀ θ₀ : ℝ} (hαθ : θ₀ * α₀ ≤ 1)
    (hstep : ∀ m, ‖minresResidual (Z (m + 1)) g‖ ^ 2 ≤
      (1 - θ₀ * α₀) * ‖minresResidual (Z m) g‖ ^ 2) :
    ∀ m, ‖minresResidual (Z m) g‖ ^ 2 ≤
      (1 - θ₀ * α₀) ^ m * ‖minresResidual (Z 0) g‖ ^ 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      ‖minresResidual (Z (m + 1)) g‖ ^ 2
          ≤ (1 - θ₀ * α₀) * ‖minresResidual (Z m) g‖ ^ 2 := hstep m
      _ ≤ (1 - θ₀ * α₀) * ((1 - θ₀ * α₀) ^ m * ‖minresResidual (Z 0) g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - θ₀ * α₀) ^ (m + 1) * ‖minresResidual (Z 0) g‖ ^ 2 := by rw [pow_succ']; ring

/-- Uniform positive lower bounds on coverage `α₀` and retained fraction `θ₀` imply geometric
convergence of the minimum residual norm to zero. -/
theorem bulk_coverage_geometric_convergence (Z : ℕ → Submodule ℝ Y)
    [∀ m, (Z m).HasOrthogonalProjection] (g : Y) {α₀ θ₀ : ℝ}
    (hα₀ : 0 < α₀) (hθ₀ : 0 < θ₀) (hαθ : θ₀ * α₀ ≤ 1)
    (hstep : ∀ m, ‖minresResidual (Z (m + 1)) g‖ ^ 2 ≤
      (1 - θ₀ * α₀) * ‖minresResidual (Z m) g‖ ^ 2) :
    Filter.Tendsto (fun m => ‖minresResidual (Z m) g‖) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun m => (1 - θ₀ * α₀) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by nlinarith)
  have hupper : Filter.Tendsto
      (fun m => (1 - θ₀ * α₀) ^ m * ‖minresResidual (Z 0) g‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa using hpow.mul_const (‖minresResidual (Z 0) g‖ ^ 2)
  have hsq : Filter.Tendsto (fun m => ‖minresResidual (Z m) g‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m => sq_nonneg _) (bulk_coverage_geometric_rate Z g hαθ hstep)
  have hsqrt : Filter.Tendsto (fun m => Real.sqrt (‖minresResidual (Z m) g‖ ^ 2))
      Filter.atTop (nhds 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hsq
  exact hsqrt.congr fun m => Real.sqrt_sq (norm_nonneg _)

end BulkCoverage

/-! ### Finite-run convergence and complexity certificate -/

section FiniteRunComplexity

section ResidualComplexity

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Observed coverage fraction `G_pool_lo / ‖r‖²`. -/
noncomputable def coverageFraction (G_pool_lo : ℝ) (r : Y) : ℝ :=
  G_pool_lo / ‖r‖ ^ 2

theorem coverageFraction_def (G_pool_lo : ℝ) (r : Y) :
    coverageFraction G_pool_lo r = G_pool_lo / ‖r‖ ^ 2 := by
  rfl

/-- Observed retained-gain fraction `G_sel_lo / G_pool_lo`. -/
noncomputable def retainedGainFraction (G_sel_lo G_pool_lo : ℝ) : ℝ :=
  G_sel_lo / G_pool_lo

theorem retainedGainFraction_def (G_sel_lo G_pool_lo : ℝ) :
    retainedGainFraction G_sel_lo G_pool_lo = G_sel_lo / G_pool_lo := by
  rfl

/-- Observed coverage and retained-gain fractions yield the per-step contraction inequality. -/
theorem diagnostic_one_step_contraction (r_cur r_next : Y) {G_pool_lo G_sel_lo : ℝ}
    (hr_ne : r_cur ≠ 0) (hpool_ne : G_pool_lo ≠ 0)
    (hG_sel_lo : G_sel_lo ≤ ‖r_cur‖ ^ 2 - ‖r_next‖ ^ 2) :
    ‖r_next‖ ^ 2 ≤
      (1 - coverageFraction G_pool_lo r_cur * retainedGainFraction G_sel_lo G_pool_lo) *
        ‖r_cur‖ ^ 2 := by
  have hr2 : ‖r_cur‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hr_ne)
  rw [coverageFraction_def, retainedGainFraction_def]
  have hprod : (G_pool_lo / ‖r_cur‖ ^ 2 * (G_sel_lo / G_pool_lo)) * ‖r_cur‖ ^ 2 = G_sel_lo := by
    field_simp [hr2, hpool_ne]
  linarith

/-- Finite-run product residual envelope after `N` accepted batches. -/
theorem finite_run_residual_envelope (r : ℕ → Y) (α θ : ℕ → ℝ) (N : ℕ)
    (hnonneg : ∀ m < N, 0 ≤ 1 - α m * θ m)
    (hstep : ∀ m < N, ‖r (m + 1)‖ ^ 2 ≤ (1 - α m * θ m) * ‖r m‖ ^ 2) :
    ‖r N‖ ^ 2 ≤ ‖r 0‖ ^ 2 * ∏ m ∈ Finset.range N, (1 - α m * θ m) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun m hm => hnonneg m (Nat.lt_succ_of_lt hm))
      (fun m hm => hstep m (Nat.lt_succ_of_lt hm))
    rw [Finset.prod_range_succ]
    calc
      ‖r (k + 1)‖ ^ 2 ≤ (1 - α k * θ k) * ‖r k‖ ^ 2 := hstep k (Nat.lt_succ_self k)
      _ ≤ (1 - α k * θ k) * (‖r 0‖ ^ 2 * ∏ m ∈ Finset.range k, (1 - α m * θ m)) :=
          mul_le_mul_of_nonneg_left hprev (hnonneg k (Nat.lt_succ_self k))
      _ = ‖r 0‖ ^ 2 * ((∏ m ∈ Finset.range k, (1 - α m * θ m)) * (1 - α k * θ k)) := by ring

/-- Upper bound on the number of accepted batches before the residual norm falls to `≤ τ`. -/
theorem finite_run_batch_bound (r : ℕ → Y) (α θ : ℕ → ℝ) {τ α₀ θ₀ : ℝ} {N : ℕ}
    (hτ : 0 < τ) (hα₀ : 0 < α₀) (hθ₀ : 0 < θ₀) (hαθ : α₀ * θ₀ < 1)
    (hstop : ∀ m < N, τ < ‖r m‖)
    (hα : ∀ m < N, α₀ ≤ α m) (hθ : ∀ m < N, θ₀ ≤ θ m)
    (hstep : ∀ m < N, ‖r (m + 1)‖ ^ 2 ≤ (1 - α m * θ m) * ‖r m‖ ^ 2) :
    N ≤ Nat.ceil (Real.log (‖r 0‖ ^ 2 / τ ^ 2) / (-Real.log (1 - α₀ * θ₀))) := by
  cases N with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hq_pos : 0 < 1 - α₀ * θ₀ := by linarith
    have hden_pos : 0 < -Real.log (1 - α₀ * θ₀) := by
      linarith [Real.log_neg hq_pos (by nlinarith : 1 - α₀ * θ₀ < 1)]
    have hgeom : ∀ j ≤ k, ‖r j‖ ^ 2 ≤ (1 - α₀ * θ₀) ^ j * ‖r 0‖ ^ 2 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < k + 1 := by omega
        have hmul_le : α₀ * θ₀ ≤ α j * θ j :=
          mul_le_mul (hα j hj_lt) (hθ j hj_lt) hθ₀.le (le_trans hα₀.le (hα j hj_lt))
        have hstep_j : ‖r (j + 1)‖ ^ 2 ≤ (1 - α₀ * θ₀) * ‖r j‖ ^ 2 :=
          (hstep j hj_lt).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        calc
          ‖r (j + 1)‖ ^ 2 ≤ (1 - α₀ * θ₀) * ‖r j‖ ^ 2 := hstep_j
          _ ≤ (1 - α₀ * θ₀) * ((1 - α₀ * θ₀) ^ j * ‖r 0‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) hq_pos.le
          _ = (1 - α₀ * θ₀) ^ (j + 1) * ‖r 0‖ ^ 2 := by rw [pow_succ']; ring
    have hrk : τ ^ 2 < ‖r k‖ ^ 2 := by
      have h := hstop k (Nat.lt_succ_self k)
      nlinarith [norm_nonneg (r k)]
    have hr0_pos : 0 < ‖r 0‖ ^ 2 := by
      have h := hstop 0 (Nat.succ_pos k)
      nlinarith [norm_nonneg (r 0)]
    have hτ2_pos : 0 < τ ^ 2 := pow_pos hτ 2
    have hlog_lt : Real.log (τ ^ 2) < Real.log ((1 - α₀ * θ₀) ^ k * ‖r 0‖ ^ 2) :=
      Real.log_lt_log hτ2_pos (lt_of_lt_of_le hrk (hgeom k le_rfl))
    rw [Real.log_mul (pow_ne_zero k hq_pos.ne') hr0_pos.ne',
      Real.log_pow (1 - α₀ * θ₀) k] at hlog_lt
    have hk_lt : (k : ℝ) < Real.log (‖r 0‖ ^ 2 / τ ^ 2) / (-Real.log (1 - α₀ * θ₀)) := by
      rw [lt_div_iff₀ hden_pos, Real.log_div hr0_pos.ne' hτ2_pos.ne']
      linarith
    exact Nat.succ_le_of_lt (Nat.cast_lt.1 (lt_of_lt_of_le hk_lt (Nat.le_ceil _)))

end ResidualComplexity

section SubspaceChainHelpers

variable {X Y E₀ : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]

private theorem innovationOp_ker_orth_map_injective
    (V₀ : Submodule ℝ X) (T : X →L[ℝ] Y)
    [(V₀.map T.toLinearMap).HasOrthogonalProjection] (C₀ : E₀ →L[ℝ] X) :
    Function.Injective
      (C₀.toLinearMap.comp
        (LinearMap.ker (innovationOp (V₀.map T.toLinearMap) T C₀).toLinearMap)ᗮ.subtype) := by
  set Q₀ := innovationOp (V₀.map T.toLinearMap) T C₀
  intro x y hxy
  have hsub : C₀ (x.1 - y.1) = 0 := by
    change C₀.toLinearMap (x.1 - y.1) = 0; rw [map_sub]; exact sub_eq_zero.2 hxy
  have hker : x.1 - y.1 ∈ LinearMap.ker Q₀.toLinearMap := by
    rw [LinearMap.mem_ker]; change Q₀ (x.1 - y.1) = 0
    rw [innovationOp_apply, hsub, map_zero, map_zero]
  have h0 : ⟪x.1 - y.1, x.1 - y.1⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Submodule.sub_mem _ x.2 y.2) _ hker
  exact Subtype.ext (sub_eq_zero.1 (inner_self_eq_zero.1 h0))

private theorem finrank_map_ker_orthogonal_eq_quotient [FiniteDimensional ℝ E₀]
    (V₀ : Submodule ℝ X) (T : X →L[ℝ] Y)
    [(V₀.map T.toLinearMap).HasOrthogonalProjection] (C₀ : E₀ →L[ℝ] X) :
    Module.finrank ℝ
        (((LinearMap.ker (innovationOp (V₀.map T.toLinearMap) T C₀).toLinearMap)ᗮ).map
          C₀.toLinearMap) =
      Module.finrank ℝ
        (E₀ ⧸ LinearMap.ker (innovationOp (V₀.map T.toLinearMap) T C₀).toLinearMap) := by
  set Q₀ := innovationOp (V₀.map T.toLinearMap) T C₀
  set K₀ := LinearMap.ker Q₀.toLinearMap
  have hmap_eq : K₀ᗮ.map C₀.toLinearMap =
      LinearMap.range (C₀.toLinearMap.comp K₀ᗮ.subtype) := by
    ext v; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hfin_range : Module.finrank ℝ (K₀ᗮ.map C₀.toLinearMap) = Module.finrank ℝ K₀ᗮ := by
    rw [hmap_eq]; exact LinearMap.finrank_range_of_inj (innovationOp_ker_orth_map_injective V₀ T C₀)
  have h1 := Submodule.finrank_add_finrank_orthogonal K₀
  have h2 := Submodule.finrank_quotient_add_finrank K₀
  omega

private theorem inf_map_ker_orthogonal_eq_bot
    (V₀ : Submodule ℝ X) (T : X →L[ℝ] Y)
    [(V₀.map T.toLinearMap).HasOrthogonalProjection] (C₀ : E₀ →L[ℝ] X) :
    V₀ ⊓ ((LinearMap.ker (innovationOp (V₀.map T.toLinearMap) T C₀).toLinearMap)ᗮ).map
        C₀.toLinearMap = ⊥ := by
  set Z₀ := V₀.map T.toLinearMap
  set Q₀ := innovationOp Z₀ T C₀
  rw [eq_bot_iff]
  rintro v ⟨hv, ⟨x, hx, rfl⟩⟩
  have hproj : Z₀.starProjection (T (C₀ x)) = T (C₀ x) :=
    Submodule.starProjection_eq_self_iff.2 ⟨C₀ x, hv, rfl⟩
  have hQ0 : Q₀ x = 0 := by
    rw [innovationOp_apply, ← minresResidual_eq_orthogonal_starProjection,
      minresResidual_def, hproj, sub_self]
  have hx_ker : x ∈ LinearMap.ker Q₀.toLinearMap := hQ0
  have hx0 : x = 0 :=
    inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hx _ hx_ker)
  simp [hx0]

private theorem exists_mem_sub_eq_of_innovationOp [FiniteDimensional ℝ E₀]
    (V₀ : Submodule ℝ X) (T : X →L[ℝ] Y)
    [(V₀.map T.toLinearMap).HasOrthogonalProjection] (C₀ : E₀ →L[ℝ] X) (e : E₀) :
    ∃ (v₀ : X) (e_orth : E₀), v₀ ∈ V₀ ∧
      e_orth ∈ (LinearMap.ker (innovationOp (V₀.map T.toLinearMap) T C₀).toLinearMap)ᗮ ∧
      T (C₀ e) = T (v₀ + C₀ e_orth) ∧ (Function.Injective T → C₀ e = v₀ + C₀ e_orth) := by
  set Z₀ := V₀.map T.toLinearMap
  set K₀ := LinearMap.ker (innovationOp Z₀ T C₀).toLinearMap
  have _ : FiniteDimensional ℝ K₀ := Submodule.finiteDimensional_of_le le_top
  have _ : K₀.HasOrthogonalProjection := inferInstance
  set e_ker := K₀.starProjection e
  set e_orth := K₀ᗮ.starProjection e
  have he_split : e_ker + e_orth = e := K₀.starProjection_add_starProjection_orthogonal e
  have hproj_eq : Z₀.starProjection (T (C₀ e_ker)) = T (C₀ e_ker) := by
    have h0 : Z₀ᗮ.starProjection (T (C₀ e_ker)) = 0 := by
      rw [← innovationOp_apply]
      exact K₀.starProjection_apply_mem e
    have hsum := Z₀.starProjection_add_starProjection_orthogonal (T (C₀ e_ker))
    rwa [h0, add_zero] at hsum
  rcases Z₀.starProjection_apply_mem (T (C₀ e_ker)) with ⟨v₀, hv₀, hv₀_eq⟩
  have hTv₀ : T v₀ = T (C₀ e_ker) := by
    change T.toLinearMap v₀ = T (C₀ e_ker); rw [hv₀_eq, hproj_eq]
  refine ⟨v₀, e_orth, hv₀, K₀ᗮ.starProjection_apply_mem e, ?_, fun hT => ?_⟩
  · rw [map_add, hTv₀, ← map_add, ← map_add, he_split]
  · rw [← he_split, map_add, hT hTv₀.symm]

private theorem map_sup_map_ker_orthogonal_eq [FiniteDimensional ℝ E₀]
    (V₀ : Submodule ℝ X) (T : X →L[ℝ] Y)
    [(V₀.map T.toLinearMap).HasOrthogonalProjection] (C₀ : E₀ →L[ℝ] X) :
    (V₀ ⊔ ((LinearMap.ker (innovationOp (V₀.map T.toLinearMap) T C₀).toLinearMap)ᗮ).map
        C₀.toLinearMap).map T.toLinearMap =
      V₀.map T.toLinearMap ⊔ LinearMap.range (T.comp C₀).toLinearMap := by
  apply le_antisymm
  · rw [Submodule.map_sup]
    refine sup_le_sup_left (by rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact ⟨x, rfl⟩) _
  · refine sup_le (Submodule.map_mono le_sup_left) ?_
    rintro _ ⟨e, rfl⟩
    rcases exists_mem_sub_eq_of_innovationOp V₀ T C₀ e with ⟨v₀, e_orth, hv₀, he_orth, hTeq, _⟩
    exact ⟨v₀ + C₀ e_orth, Submodule.add_mem _ (Submodule.mem_sup_left hv₀)
      (Submodule.mem_sup_right ⟨e_orth, he_orth, rfl⟩), hTeq.symm⟩

private theorem sup_range_eq_sup_map_ker_orthogonal_of_injective [FiniteDimensional ℝ E₀]
    (V₀ : Submodule ℝ X) (T : X →L[ℝ] Y) (hT : Function.Injective T)
    [(V₀.map T.toLinearMap).HasOrthogonalProjection] (C₀ : E₀ →L[ℝ] X) :
    V₀ ⊔ LinearMap.range C₀.toLinearMap =
      V₀ ⊔ ((LinearMap.ker (innovationOp (V₀.map T.toLinearMap) T C₀).toLinearMap)ᗮ).map
        C₀.toLinearMap := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨e, rfl⟩
    change C₀ e ∈ _
    rcases exists_mem_sub_eq_of_innovationOp V₀ T C₀ e with ⟨v₀, e_orth, hv₀, he_orth, _, hCeq⟩
    rw [hCeq hT]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv₀)
      (Submodule.mem_sup_right ⟨e_orth, he_orth, rfl⟩)
  · exact sup_le_sup_left LinearMap.map_le_range V₀

end SubspaceChainHelpers

/-- Certified representation dimension and accumulated refinement work after `N` batches for
nested trial subspaces `V m` updated in quotient innovation coordinates
`((ker Q_m)ᗮ).map (C m)`. -/
theorem finite_run_dimension_work_certificate
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, InnerProductSpace ℝ (E m)]
    [∀ m, FiniteDimensional ℝ (E m)]
    (V : ℕ → Submodule ℝ X) [FiniteDimensional ℝ (V 0)]
    (T : X →L[ℝ] Y)
    [∀ m, ((V m).map T.toLinearMap).HasOrthogonalProjection]
    (C : ∀ m, E m →L[ℝ] X) (work κ : ℕ → ℝ) (N : ℕ)
    (hV_step : ∀ m < N, V (m + 1) = V m ⊔
      ((LinearMap.ker (innovationOp ((V m).map T.toLinearMap) T (C m)).toLinearMap)ᗮ).map
        (C m).toLinearMap)
    (hwork0 : work 0 = 0)
    (hwork : ∀ m < N, work (m + 1) = work m + κ m) :
    (∀ m < N, V m ≤ V (m + 1)) ∧
      (∀ m < N, (V (m + 1)).map T.toLinearMap =
        (V m).map T.toLinearMap ⊔ LinearMap.range (T.comp (C m)).toLinearMap) ∧
      Module.finrank ℝ (V N) = Module.finrank ℝ (V 0) +
        ∑ m ∈ Finset.range N,
          Module.finrank ℝ
            (E m ⧸ LinearMap.ker
              (innovationOp ((V m).map T.toLinearMap) T (C m)).toLinearMap) ∧
      work N = ∑ m ∈ Finset.range N, κ m := by
  have hmono : ∀ m < N, V m ≤ V (m + 1) := by
    intro m hm
    rw [hV_step m hm]
    exact le_sup_left
  have hmap : ∀ m < N, (V (m + 1)).map T.toLinearMap =
      (V m).map T.toLinearMap ⊔ LinearMap.range (T.comp (C m)).toLinearMap := by
    intro m hm
    rw [hV_step m hm]
    exact map_sup_map_ker_orthogonal_eq (V m) T (C m)
  have hdim_ind : ∀ k ≤ N, FiniteDimensional ℝ (V k) ∧
      Module.finrank ℝ (V k) = Module.finrank ℝ (V 0) +
        ∑ m ∈ Finset.range k,
          Module.finrank ℝ
            (E m ⧸ LinearMap.ker
              (innovationOp ((V m).map T.toLinearMap) T (C m)).toLinearMap) := by
    intro k hk
    induction k with
    | zero => exact ⟨‹FiniteDimensional ℝ (V 0)›, by simp⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨hfin_k, hdim_k⟩
      have hk_lt : k < N := by omega
      set Q_k := innovationOp ((V k).map T.toLinearMap) T (C k)
      set W_k := ((LinearMap.ker Q_k.toLinearMap)ᗮ).map (C k).toLinearMap
      have hfin_W : FiniteDimensional ℝ W_k :=
        Submodule.finiteDimensional_of_le (LinearMap.map_le_range :
          W_k ≤ LinearMap.range (C k).toLinearMap)
      have hV_succ : V (k + 1) = V k ⊔ W_k := hV_step k hk_lt
      have hfin_succ : FiniteDimensional ℝ (V (k + 1)) := by
        rw [hV_succ]
        exact Submodule.finiteDimensional_sup (V k) W_k
      have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (V k) W_k
      have hinf : V k ⊓ W_k = ⊥ := inf_map_ker_orthogonal_eq_bot (V k) T (C k)
      have hW_dim : Module.finrank ℝ W_k =
          Module.finrank ℝ (E k ⧸ LinearMap.ker Q_k.toLinearMap) :=
        finrank_map_ker_orthogonal_eq_quotient (V k) T (C k)
      rw [← hV_succ, hinf, finrank_bot ℝ X, add_zero, hW_dim, hdim_k] at hsup_inf
      dsimp only [Q_k] at hsup_inf
      rw [hsup_inf, Finset.sum_range_succ, add_assoc]
      exact ⟨hfin_succ, rfl⟩
  have hwork_ind : ∀ k ≤ N, work k = ∑ m ∈ Finset.range k, κ m := by
    intro k hk
    induction k with
    | zero => simp [hwork0]
    | succ k ih =>
      rw [Finset.sum_range_succ, hwork k (by omega), ih (by omega)]
  exact ⟨hmono, hmap, (hdim_ind N le_rfl).2, hwork_ind N le_rfl⟩

/-- Certified representation dimension and accumulated refinement work when `T` is injective and
`V (m + 1) = V m ⊔ range (C m)`: redundant kernel directions in `ker Q_m` are already captured
in `V m`, so the dimension increment still equals the quotient innovation dimension. -/
theorem finite_run_dimension_work_certificate_of_injective
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, InnerProductSpace ℝ (E m)]
    [∀ m, FiniteDimensional ℝ (E m)]
    (V : ℕ → Submodule ℝ X) [FiniteDimensional ℝ (V 0)]
    (T : X →L[ℝ] Y) (hT : Function.Injective T)
    [∀ m, ((V m).map T.toLinearMap).HasOrthogonalProjection]
    (C : ∀ m, E m →L[ℝ] X) (work κ : ℕ → ℝ) (N : ℕ)
    (hV_step : ∀ m < N, V (m + 1) = V m ⊔ LinearMap.range (C m).toLinearMap)
    (hwork0 : work 0 = 0)
    (hwork : ∀ m < N, work (m + 1) = work m + κ m) :
    (∀ m < N, V m ≤ V (m + 1)) ∧
      (∀ m < N, (V (m + 1)).map T.toLinearMap =
        (V m).map T.toLinearMap ⊔ LinearMap.range (T.comp (C m)).toLinearMap) ∧
      Module.finrank ℝ (V N) = Module.finrank ℝ (V 0) +
        ∑ m ∈ Finset.range N,
          Module.finrank ℝ
            (E m ⧸ LinearMap.ker
              (innovationOp ((V m).map T.toLinearMap) T (C m)).toLinearMap) ∧
      work N = ∑ m ∈ Finset.range N, κ m :=
  finite_run_dimension_work_certificate V T C work κ N
    (fun m hm => by
      rw [hV_step m hm]
      exact sup_range_eq_sup_map_ker_orthogonal_of_injective (V m) T hT (C m))
    hwork0 hwork

end FiniteRunComplexity

/-! ### Certified mixed-refinement near-oracle bound -/

section MixedNearOracle

variable {X Y ι : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {E : ι → Type*}
  [∀ q, NormedAddCommGroup (E q)] [∀ q, InnerProductSpace ℝ (E q)]

/-- Enriched image subspace `Z₀ + ∑_{q ∈ S} range (T ∘ C_q)`. -/
noncomputable def enrichedSpace (Z₀ : Submodule ℝ Y) (T : X →L[ℝ] Y)
    (C : ∀ q : ι, E q →L[ℝ] X) (S : Finset ι) : Submodule ℝ Y :=
  Z₀ ⊔ ⨆ q ∈ S, LinearMap.range (T.comp (C q)).toLinearMap

theorem enrichedSpace_def (Z₀ : Submodule ℝ Y) (T : X →L[ℝ] Y)
    (C : ∀ q : ι, E q →L[ℝ] X) (S : Finset ι) :
    enrichedSpace Z₀ T C S = Z₀ ⊔ ⨆ q ∈ S, LinearMap.range (T.comp (C q)).toLinearMap := by
  rfl

@[simp]
theorem enrichedSpace_empty (Z₀ : Submodule ℝ Y) (T : X →L[ℝ] Y)
    (C : ∀ q : ι, E q →L[ℝ] X) :
    enrichedSpace Z₀ T C ∅ = Z₀ := by
  simp [enrichedSpace_def]

theorem enrichedSpace_insert [DecidableEq ι] (Z₀ : Submodule ℝ Y) (T : X →L[ℝ] Y)
    (C : ∀ q : ι, E q →L[ℝ] X) (S : Finset ι) (q : ι) :
    enrichedSpace Z₀ T C (insert q S) =
      enrichedSpace Z₀ T C S ⊔ LinearMap.range (T.comp (C q)).toLinearMap := by
  rw [enrichedSpace_def, enrichedSpace_def]
  simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
  rw [sup_comm (LinearMap.range (T.comp (C q)).toLinearMap), ← sup_assoc]

theorem enrichedSpace_mono {Z₀ : Submodule ℝ Y} {T : X →L[ℝ] Y}
    {C : ∀ q : ι, E q →L[ℝ] X} {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    enrichedSpace Z₀ T C S₁ ≤ enrichedSpace Z₀ T C S₂ := by
  rw [enrichedSpace_def, enrichedSpace_def]
  exact sup_le_sup_left (biSup_mono h) Z₀

/-- When `Z₀ = T(V₀)`, enriching `Z₀` by `S` equals the `T`-image of the enriched trial space. -/
theorem enrichedSpace_eq_map_sup (V₀ : Submodule ℝ X) (T : X →L[ℝ] Y)
    (C : ∀ q : ι, E q →L[ℝ] X) (S : Finset ι) :
    enrichedSpace (V₀.map T.toLinearMap) T C S =
      (V₀ ⊔ ⨆ q ∈ S, LinearMap.range (C q).toLinearMap).map T.toLinearMap := by
  rw [enrichedSpace_def, Submodule.map_sup, Submodule.map_iSup]
  congr 1
  refine iSup_congr fun q => ?_
  rw [Submodule.map_iSup]
  refine iSup_congr fun _ => ?_
  rw [← LinearMap.range_comp]
  rfl

/-- Every finite block enrichment of an orthogonally complemented subspace admits an orthogonal
projection. -/
scoped instance instHasOrthogonalProjectionEnrichedSpace [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection] (T : X →L[ℝ] Y)
    (C : ∀ q : ι, E q →L[ℝ] X) (S : Finset ι) :
    (enrichedSpace Z₀ T C S).HasOrthogonalProjection := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [enrichedSpace_empty]
    infer_instance
  | @insert q S _ ih =>
    rw [enrichedSpace_insert]
    exact hasOrthogonalProjection_sup_range_comp (enrichedSpace Z₀ T C S) T (C q)

private theorem minresResidual_congr {Z₁ Z₂ : Submodule ℝ Y}
    [Z₁.HasOrthogonalProjection] [Z₂.HasOrthogonalProjection] (h : Z₁ = Z₂) (g : Y) :
    minresResidual Z₁ g = minresResidual Z₂ g := by
  subst h
  rfl

/-- Total residual energy captured by a finite subset `S` of candidate blocks. -/
noncomputable def capturedGain [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S : Finset ι) : ℝ :=
  ‖minresResidual Z₀ g‖ ^ 2 - ‖minresResidual (enrichedSpace Z₀ T C S) g‖ ^ 2

theorem capturedGain_def [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S : Finset ι) :
    capturedGain Z₀ T C g S =
      ‖minresResidual Z₀ g‖ ^ 2 - ‖minresResidual (enrichedSpace Z₀ T C S) g‖ ^ 2 := by
  rfl

@[simp]
theorem capturedGain_empty [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) :
    capturedGain Z₀ T C g ∅ = 0 := by
  rw [capturedGain_def, minresResidual_congr (enrichedSpace_empty Z₀ T C) g, sub_self]

/-- Monotonicity of the captured residual energy set function. -/
theorem capturedGain_mono [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y)
    {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    capturedGain Z₀ T C g S₁ ≤ capturedGain Z₀ T C g S₂ := by
  rw [capturedGain_def, capturedGain_def]
  have hsq : ‖minresResidual (enrichedSpace Z₀ T C S₂) g‖ ^ 2 ≤
      ‖minresResidual (enrichedSpace Z₀ T C S₁) g‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (nesting_minres_monotone (enrichedSpace_mono h) g) 2
  linarith

theorem capturedGain_nonneg [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S : Finset ι) :
    0 ≤ capturedGain Z₀ T C g S := by
  rw [← capturedGain_empty Z₀ T C g]
  exact capturedGain_mono Z₀ T C g (Finset.empty_subset S)

/-- Exact single-block marginal gain `ℱ(S ∪ {q}) - ℱ(S)`. -/
noncomputable def marginalGain [DecidableEq ι] [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S : Finset ι) (q : ι) : ℝ :=
  capturedGain Z₀ T C g (insert q S) - capturedGain Z₀ T C g S

theorem marginalGain_def [DecidableEq ι] [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S : Finset ι) (q : ι) :
    marginalGain Z₀ T C g S q =
      capturedGain Z₀ T C g (insert q S) - capturedGain Z₀ T C g S := by
  rfl

theorem marginalGain_nonneg [DecidableEq ι] [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S : Finset ι) (q : ι) :
    0 ≤ marginalGain Z₀ T C g S q := by
  rw [marginalGain_def]
  linarith [capturedGain_mono Z₀ T C g (Finset.subset_insert q S)]

/-- The exact marginal gain of adjoining block `q` to `S` equals the conditional Schur gain. -/
theorem marginalGain_eq_schurGain [CompleteSpace Y] [DecidableEq ι]
    [∀ q, CompleteSpace (E q)] [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S : Finset ι) (q : ι) :
    marginalGain Z₀ T C g S q =
      schurGain (innovationOp (enrichedSpace Z₀ T C S) T (C q))
        (minresResidual (enrichedSpace Z₀ T C S) g) := by
  set Z := enrichedSpace Z₀ T C S
  have _ : (Z ⊔ LinearMap.range (T.comp (C q)).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_sup_range_comp Z T (C q)
  rw [marginalGain_def, capturedGain_def, capturedGain_def,
    minresResidual_congr (enrichedSpace_insert Z₀ T C S q) g]
  have hsub :
      (‖minresResidual Z₀ g‖ ^ 2 -
          ‖minresResidual (Z ⊔ LinearMap.range (T.comp (C q)).toLinearMap) g‖ ^ 2) -
        (‖minresResidual Z₀ g‖ ^ 2 - ‖minresResidual Z g‖ ^ 2) =
      ‖minresResidual Z g‖ ^ 2 -
        ‖minresResidual (Z ⊔ LinearMap.range (T.comp (C q)).toLinearMap) g‖ ^ 2 := by
    ring
  rw [hsub]
  exact schurGain_eq_residual_drop Z T (C q) g

/-- Concatenated candidate operator on the Hilbert direct sum `PiLp 2 (fun q : U => E q)`. -/
noncomputable def jointBlock (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι) :
    (PiLp 2 (fun q : U => E q)) →L[ℝ] X :=
  ∑ q : U, (C q.1).comp ((ContinuousLinearMap.proj (R := ℝ) q).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun q : U => E q)).toContinuousLinearMap)

@[simp]
theorem jointBlock_apply (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι)
    (x : PiLp 2 (fun q : U => E q)) :
    jointBlock C U x = ∑ q : U, C q.1 (x q) := by
  simp [jointBlock]

/-- Joint conditional innovation operator for a finite set `U` of candidate blocks. -/
noncomputable def jointInnovationOp (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι) :
    (PiLp 2 (fun q : U => E q)) →L[ℝ] Y :=
  innovationOp Z T (jointBlock C U)

theorem jointInnovationOp_def (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι) :
    jointInnovationOp Z T C U = innovationOp Z T (jointBlock C U) := by
  rfl

@[simp]
theorem jointInnovationOp_apply (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι)
    (x : PiLp 2 (fun q : U => E q)) :
    jointInnovationOp Z T C U x = ∑ q : U, innovationOp Z T (C q.1) (x q) := by
  rw [jointInnovationOp_def, innovationOp_apply, jointBlock_apply, map_sum, map_sum]
  simp only [innovationOp_apply]

/-- Coordinatewise formula for the joint projected residual vector `b_U = Q_U* r`. -/
theorem schurResidual_jointInnovationOp_apply [CompleteSpace Y] [∀ q, CompleteSpace (E q)]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι) (r : Y) (q : U) :
    schurResidual (jointInnovationOp Z T C U) r q =
      schurResidual (innovationOp Z T (C q.1)) r := by
  set v : PiLp 2 (fun p : U => E p) :=
    WithLp.toLp 2 (fun p : U => schurResidual (innovationOp Z T (C p.1)) r)
  have heq : schurResidual (jointInnovationOp Z T C U) r = v := by
    refine ext_inner_right ℝ fun x => ?_
    rw [schurResidual_def, ContinuousLinearMap.adjoint_inner_left, jointInnovationOp_apply,
      inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [v]
    rw [schurResidual_def]
    exact (ContinuousLinearMap.adjoint_inner_left (innovationOp Z T (C p.1)) (x p) r).symm
  rw [heq]

/-- Squared norm of the joint projected residual vector equals the sum of squared block norms. -/
theorem norm_sq_schurResidual_jointInnovationOp [CompleteSpace Y] [∀ q, CompleteSpace (E q)]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι) (r : Y) :
    ‖schurResidual (jointInnovationOp Z T C U) r‖ ^ 2 =
      ∑ q ∈ U, ‖schurResidual (innovationOp Z T (C q)) r‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [schurResidual_jointInnovationOp_apply]
  exact Finset.sum_attach U (fun q => ‖schurResidual (innovationOp Z T (C q)) r‖ ^ 2)

private theorem range_comp_jointBlock_eq_biSup (T : X →L[ℝ] Y)
    (C : ∀ q : ι, E q →L[ℝ] X) (U : Finset ι) :
    LinearMap.range (T.comp (jointBlock C U)).toLinearMap =
      ⨆ q ∈ U, LinearMap.range (T.comp (C q)).toLinearMap := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change T (jointBlock C U x) ∈ _
    rw [jointBlock_apply, map_sum]
    exact Submodule.sum_mem _ fun q _ =>
      Submodule.mem_iSup_of_mem q.1 (Submodule.mem_iSup_of_mem q.2 ⟨x q, rfl⟩)
  · refine iSup₂_le fun q hq => ?_
    rintro _ ⟨e, rfl⟩
    refine ⟨WithLp.toLp 2 (Pi.single (⟨q, hq⟩ : U) e), ?_⟩
    change T (jointBlock C U (WithLp.toLp 2 (Pi.single (⟨q, hq⟩ : U) e))) = T (C q e)
    rw [jointBlock_apply]
    congr 1
    rw [Finset.sum_eq_single (⟨q, hq⟩ : U)]
    · simp
    · intro p _ hp
      simp [Pi.single_eq_of_ne hp]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Enriching `Z₀` by `S ∪ O` equals adjoining `range (T ∘ jointBlock C (O \ S))` to
`enrichedSpace Z₀ T C S`. -/
theorem enrichedSpace_union_eq_sup_jointBlock [DecidableEq ι]
    (Z₀ : Submodule ℝ Y) (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (S O : Finset ι) :
    enrichedSpace Z₀ T C (S ∪ O) =
      enrichedSpace Z₀ T C S ⊔ LinearMap.range (T.comp (jointBlock C (O \ S))).toLinearMap := by
  rw [range_comp_jointBlock_eq_biSup, enrichedSpace_def, enrichedSpace_def, sup_assoc]
  congr 1
  rw [← Finset.union_sdiff_self_eq_union (s := S) (t := O)]
  simp only [Finset.mem_union, iSup_or, iSup_sup_eq]

/-- Joint gain from adjoining `O \ S` to `S` equals the Schur gain of `jointInnovationOp`. -/
theorem capturedGain_union_sub_eq_schurGain [CompleteSpace Y] [DecidableEq ι]
    [∀ q, CompleteSpace (E q)] [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S O : Finset ι) :
    capturedGain Z₀ T C g (S ∪ O) - capturedGain Z₀ T C g S =
      schurGain (jointInnovationOp (enrichedSpace Z₀ T C S) T C (O \ S))
        (minresResidual (enrichedSpace Z₀ T C S) g) := by
  set Z := enrichedSpace Z₀ T C S
  set J := jointBlock C (O \ S)
  have _ : (Z ⊔ LinearMap.range (T.comp J).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_sup_range_comp Z T J
  rw [capturedGain_def, capturedGain_def,
    minresResidual_congr (enrichedSpace_union_eq_sup_jointBlock Z₀ T C S O) g]
  have hsub :
      (‖minresResidual Z₀ g‖ ^ 2 -
          ‖minresResidual (Z ⊔ LinearMap.range (T.comp J).toLinearMap) g‖ ^ 2) -
        (‖minresResidual Z₀ g‖ ^ 2 - ‖minresResidual Z g‖ ^ 2) =
      ‖minresResidual Z g‖ ^ 2 -
        ‖minresResidual (Z ⊔ LinearMap.range (T.comp J).toLinearMap) g‖ ^ 2 := by
    ring
  rw [hsub, jointInnovationOp_def]
  exact schurGain_eq_residual_drop Z T J g

/-- Batch specialization of the representation dimension and work certificate for an injective
operator `T` and finite candidate batches `B m`, showing the dimension increment equals the
quotient rank of `jointInnovationOp` and the mapped trial spaces coincide with
`enrichedSpace`. -/
theorem finite_run_batch_dimension_work_certificate [∀ q, FiniteDimensional ℝ (E q)]
    (V : ℕ → Submodule ℝ X) [FiniteDimensional ℝ (V 0)]
    (T : X →L[ℝ] Y) (hT : Function.Injective T)
    [∀ m, ((V m).map T.toLinearMap).HasOrthogonalProjection]
    (B : ℕ → Finset ι) (C : ∀ q : ι, E q →L[ℝ] X) (work κ : ℕ → ℝ) (N : ℕ)
    (hV_step : ∀ m < N, V (m + 1) = V m ⊔ ⨆ q ∈ B m, LinearMap.range (C q).toLinearMap)
    (hwork0 : work 0 = 0)
    (hwork : ∀ m < N, work (m + 1) = work m + κ m) :
    (∀ m < N, V m ≤ V (m + 1)) ∧
      (∀ m < N, (V (m + 1)).map T.toLinearMap =
        enrichedSpace ((V m).map T.toLinearMap) T C (B m)) ∧
      Module.finrank ℝ (V N) = Module.finrank ℝ (V 0) +
        ∑ m ∈ Finset.range N,
          Module.finrank ℝ
            ((PiLp 2 (fun q : B m => E q.1)) ⧸ LinearMap.ker
              (jointInnovationOp ((V m).map T.toLinearMap) T C (B m)).toLinearMap) ∧
      work N = ∑ m ∈ Finset.range N, κ m := by
  have hV_step' : ∀ m < N,
      V (m + 1) = V m ⊔ LinearMap.range (jointBlock C (B m)).toLinearMap := by
    intro m hm
    rw [hV_step m hm]
    congr 1
    have hrange := range_comp_jointBlock_eq_biSup (ContinuousLinearMap.id ℝ X) C (B m)
    simpa [ContinuousLinearMap.id_comp] using hrange.symm
  rcases finite_run_dimension_work_certificate_of_injective V T hT
      (fun m => jointBlock C (B m)) work κ N hV_step' hwork0 hwork with
    ⟨hmono, hmap, hdim, hw⟩
  refine ⟨hmono, fun m hm => ?_, ?_, hw⟩
  · rw [hmap m hm, range_comp_jointBlock_eq_biSup, enrichedSpace_def]
  · exact hdim

/-- Weak-submodularity ratio inequality relating the sum of single-block marginal gains over
`O \ S` to the joint gap `ℱ(S ∪ O) - ℱ(S)` and comparator gap `ℱ(O) - ℱ(S)`. -/
theorem sum_marginalGain_ge_gamma_mul_gap [CompleteSpace Y] [DecidableEq ι]
    [∀ q, CompleteSpace (E q)] [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y) (S O : Finset ι)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlow : ∀ z ∈
        (LinearMap.ker (jointInnovationOp (enrichedSpace Z₀ T C S) T C (O \ S)).toLinearMap)ᗮ,
      A * ‖z‖ ^ 2 ≤
        ⟪z, schurGram (jointInnovationOp (enrichedSpace Z₀ T C S) T C (O \ S)) z⟫_ℝ)
    (hup : ∀ q ∈ O \ S, ∀ z ∈
        (LinearMap.ker (innovationOp (enrichedSpace Z₀ T C S) T (C q)).toLinearMap)ᗮ,
      ⟪z, schurGram (innovationOp (enrichedSpace Z₀ T C S) T (C q)) z⟫_ℝ ≤ B * ‖z‖ ^ 2) :
    (A / B) * (capturedGain Z₀ T C g (S ∪ O) - capturedGain Z₀ T C g S) ≤
      ∑ q ∈ O \ S, marginalGain Z₀ T C g S q ∧
    (A / B) * (capturedGain Z₀ T C g O - capturedGain Z₀ T C g S) ≤
      ∑ q ∈ O \ S, marginalGain Z₀ T C g S q := by
  set Z := enrichedSpace Z₀ T C S
  set r := minresResidual Z g
  have hjoint :
      capturedGain Z₀ T C g (S ∪ O) - capturedGain Z₀ T C g S ≤
        (∑ q ∈ O \ S, ‖schurResidual (innovationOp Z T (C q)) r‖ ^ 2) / A := by
    rw [capturedGain_union_sub_eq_schurGain,
      ← norm_sq_schurResidual_jointInnovationOp Z T C (O \ S) r]
    exact schurGain_le_div_of_lower_bound (jointInnovationOp Z T C (O \ S)) r hA hlow
  have hsum_lo :
      (∑ q ∈ O \ S, ‖schurResidual (innovationOp Z T (C q)) r‖ ^ 2) / B ≤
        ∑ q ∈ O \ S, marginalGain Z₀ T C g S q := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [marginalGain_eq_schurGain]
    exact div_le_schurGain_of_upper_bound (innovationOp Z T (C q)) r hB (hup q hq)
  have h1 : (A / B) * (capturedGain Z₀ T C g (S ∪ O) - capturedGain Z₀ T C g S) ≤
      ∑ q ∈ O \ S, marginalGain Z₀ T C g S q := by
    have hmul := mul_le_mul_of_nonneg_left hjoint (div_nonneg hA.le hB.le)
    have hcancel :
        A / B * ((∑ q ∈ O \ S, ‖schurResidual (innovationOp Z T (C q)) r‖ ^ 2) / A) =
          (∑ q ∈ O \ S, ‖schurResidual (innovationOp Z T (C q)) r‖ ^ 2) / B := by
      field_simp [hA.ne', hB.ne']
    rw [hcancel] at hmul
    exact hmul.trans hsum_lo
  have hmono : capturedGain Z₀ T C g O ≤ capturedGain Z₀ T C g (S ∪ O) :=
    capturedGain_mono Z₀ T C g Finset.subset_union_right
  exact ⟨h1, (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hA.le hB.le)).trans h1⟩

/-- Step inexactness bound `2 max_{q ∉ S} Ξ(q)` (zero when `S = univ`). -/
noncomputable def stepErrorBound [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (Ξ : ι → ℝ) : ℝ :=
  if h : (Finset.univ \ S).Nonempty then 2 * (Finset.univ \ S).sup' h Ξ else 0

theorem stepErrorBound_def [Fintype ι] [DecidableEq ι] (S : Finset ι) (Ξ : ι → ℝ) :
    stepErrorBound S Ξ =
      if h : (Finset.univ \ S).Nonempty then 2 * (Finset.univ \ S).sup' h Ξ else 0 := by
  rfl

private theorem add_le_stepErrorBound [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (Ξ : ι → ℝ) {q₁ q₂ : ι} (hq₁ : q₁ ∉ S) (hq₂ : q₂ ∉ S) :
    Ξ q₁ + Ξ q₂ ≤ stepErrorBound S Ξ := by
  have hm₁ : q₁ ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hq₁⟩
  have hm₂ : q₂ ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hq₂⟩
  have hne : (Finset.univ \ S).Nonempty := ⟨q₁, hm₁⟩
  simp only [stepErrorBound_def, hne, ↓reduceDIte]
  linarith [Finset.le_sup' Ξ hm₁, Finset.le_sup' Ξ hm₂]

private theorem stepErrorBound_nonneg [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (Ξ : ι → ℝ) (hnn : ∀ q ∉ S, 0 ≤ Ξ q) :
    0 ≤ stepErrorBound S Ξ := by
  rw [stepErrorBound_def]
  split_ifs with hne
  · rcases hne with ⟨q, hq⟩
    linarith [hnn q (Finset.mem_sdiff.1 hq).2, Finset.le_sup' Ξ hq]
  · exact le_rfl

/-- One-step near-oracle gap recursion `Δ_{m+1} ≤ (1 - γ / k) Δ_m + δ_m`. -/
theorem mixed_near_oracle_one_step [CompleteSpace Y] [Fintype ι] [DecidableEq ι]
    [∀ q, CompleteSpace (E q)] [∀ q, FiniteDimensional ℝ (E q)]
    (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y)
    {k : ℕ} (hk : 1 ≤ k) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (S O : Finset ι) (hO : O.card ≤ k)
    (hlow : ∀ z ∈
        (LinearMap.ker (jointInnovationOp (enrichedSpace Z₀ T C S) T C (O \ S)).toLinearMap)ᗮ,
      A * ‖z‖ ^ 2 ≤
        ⟪z, schurGram (jointInnovationOp (enrichedSpace Z₀ T C S) T C (O \ S)) z⟫_ℝ)
    (hup : ∀ q ∈ O \ S, ∀ z ∈
        (LinearMap.ker (innovationOp (enrichedSpace Z₀ T C S) T (C q)).toLinearMap)ᗮ,
      ⟪z, schurGram (innovationOp (enrichedSpace Z₀ T C S) T (C q)) z⟫_ℝ ≤ B * ‖z‖ ^ 2)
    (G_tilde Ξ : ι → ℝ) (q_sel : ι) (hq_sel : q_sel ∉ S)
    (hmax : ∀ q ∉ S, G_tilde q ≤ G_tilde q_sel)
    (herr : ∀ q ∉ S, |marginalGain Z₀ T C g S q - G_tilde q| ≤ Ξ q) :
    capturedGain Z₀ T C g O - capturedGain Z₀ T C g (insert q_sel S) ≤
      (1 - (A / B) / (k : ℝ)) * (capturedGain Z₀ T C g O - capturedGain Z₀ T C g S) +
        stepErrorBound S Ξ := by
  set γ := A / B
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ_nn : 0 ≤ stepErrorBound S Ξ :=
    stepErrorBound_nonneg S Ξ fun q hq => le_trans (abs_nonneg _) (herr q hq)
  by_cases hgap : capturedGain Z₀ T C g O ≤ capturedGain Z₀ T C g S
  · have hmono : capturedGain Z₀ T C g S ≤ capturedGain Z₀ T C g (insert q_sel S) :=
      capturedGain_mono Z₀ T C g (Finset.subset_insert q_sel S)
    have hcoeff : 0 < γ / (k : ℝ) := div_pos (div_pos hA hB) hk_pos
    nlinarith
  · push Not at hgap
    have hne : (O \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      linarith [capturedGain_mono Z₀ T C g hempty]
    obtain ⟨q_star, hq_star_mem, hq_star_max⟩ :=
      Finset.exists_max_image (O \ S) (fun q => marginalGain Z₀ T C g S q) hne
    have hsum_ge := (sum_marginalGain_ge_gamma_mul_gap Z₀ T C g S O hA hB hlow hup).2
    have hsum_le : ∑ q ∈ O \ S, marginalGain Z₀ T C g S q ≤
        ((O \ S).card : ℝ) * marginalGain Z₀ T C g S q_star := by
      calc
        ∑ q ∈ O \ S, marginalGain Z₀ T C g S q
            ≤ ∑ _q ∈ O \ S, marginalGain Z₀ T C g S q_star :=
              Finset.sum_le_sum fun q hq => hq_star_max q hq
        _ = ((O \ S).card : ℝ) * marginalGain Z₀ T C g S q_star := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((O \ S).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) hO
    have hk_bound : γ * (capturedGain Z₀ T C g O - capturedGain Z₀ T C g S) ≤
        (k : ℝ) * marginalGain Z₀ T C g S q_star :=
      hsum_ge.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le
        (marginalGain_nonneg Z₀ T C g S q_star)))
    have hstar_ge : (γ / (k : ℝ)) * (capturedGain Z₀ T C g O - capturedGain Z₀ T C g S) ≤
        marginalGain Z₀ T C g S q_star := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      linarith
    have hq_star_not_in : q_star ∉ S := (Finset.mem_sdiff.1 hq_star_mem).2
    have hsel_err := abs_sub_le_iff.1 (herr q_sel hq_sel)
    have hstar_err := abs_sub_le_iff.1 (herr q_star hq_star_not_in)
    have hsel_max := hmax q_star hq_star_not_in
    have hδ_bound := add_le_stepErrorBound S Ξ hq_star_not_in hq_sel
    rw [marginalGain_def] at hsel_err
    linarith

private theorem linear_recursion_unroll (Δ δ : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {k : ℕ} (hrec : ∀ m < k, Δ (m + 1) ≤ ρ * Δ m + δ m) :
    ∀ m ≤ k, Δ m ≤ ρ ^ m * Δ 0 + ∑ j ∈ Finset.range m, ρ ^ (m - 1 - j) * δ j := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul := mul_le_mul_of_nonneg_left (ih (by omega)) hρ
    have hsum :
        ρ * ∑ j ∈ Finset.range m, ρ ^ (m - 1 - j) * δ j + δ m =
          ∑ j ∈ Finset.range (m + 1), ρ ^ (m - j) * δ j := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < m := Finset.mem_range.1 hj
        have hexp : m - 1 - j + 1 = m - j := by omega
        rw [← mul_assoc, ← pow_succ', hexp]
      · simp
    have hstep_sum :
        ∑ j ∈ Finset.range (m + 1), ρ ^ ((m + 1) - 1 - j) * δ j =
          ∑ j ∈ Finset.range (m + 1), ρ ^ (m - j) * δ j := rfl
    rw [hstep_sum, ← hsum, pow_succ']
    linarith [hrec m (by omega)]

section NearOracleSequence

variable [CompleteSpace Y] [Fintype ι] [DecidableEq ι]
  [∀ q, CompleteSpace (E q)] [∀ q, FiniteDimensional ℝ (E q)]
  (Z₀ : Submodule ℝ Y) [Z₀.HasOrthogonalProjection]
  (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (g : Y)
  {k : ℕ} (hk : 1 ≤ k) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A ≤ B)
  (hlow : ∀ (S U : Finset ι), (S ∪ U).card ≤ 2 * k →
    ∀ z ∈ (LinearMap.ker (jointInnovationOp (enrichedSpace Z₀ T C S) T C U).toLinearMap)ᗮ,
      A * ‖z‖ ^ 2 ≤ ⟪z, schurGram (jointInnovationOp (enrichedSpace Z₀ T C S) T C U) z⟫_ℝ)
  (hup : ∀ (S : Finset ι) (q : ι), S.card ≤ k →
    ∀ z ∈ (LinearMap.ker (innovationOp (enrichedSpace Z₀ T C S) T (C q)).toLinearMap)ᗮ,
      ⟪z, schurGram (innovationOp (enrichedSpace Z₀ T C S) T (C q)) z⟫_ℝ ≤ B * ‖z‖ ^ 2)
  (S : ℕ → Finset ι) (q_sel : ℕ → ι) (G_tilde Ξ : ℕ → ι → ℝ)
  (hS0 : S 0 = ∅)
  (hS_step : ∀ m < k, S (m + 1) = insert (q_sel m) (S m))
  (hq_not_mem : ∀ m < k, q_sel m ∉ S m)
  (hmax : ∀ m < k, ∀ q ∉ S m, G_tilde m q ≤ G_tilde m (q_sel m))
  (herr : ∀ m < k, ∀ q ∉ S m, |marginalGain Z₀ T C g (S m) q - G_tilde m q| ≤ Ξ m q)
  (O : Finset ι) (hO : O.card ≤ k)

include hk hA hB hAB hlow hup q_sel G_tilde hS0 hS_step hq_not_mem hmax herr hO

/-- Certified mixed-refinement near-oracle lower bound at any step `m ≤ k`. -/
theorem mixed_near_oracle_step {m : ℕ} (hm : m ≤ k) :
    (1 - (1 - (A / B) / (k : ℝ)) ^ m) * capturedGain Z₀ T C g O -
        ∑ j ∈ Finset.range m,
          (1 - (A / B) / (k : ℝ)) ^ (m - 1 - j) * stepErrorBound (S j) (Ξ j) ≤
      capturedGain Z₀ T C g (S m) := by
  have hScard : ∀ j ≤ k, (S j).card ≤ j := by
    intro j hj
    induction j with
    | zero => simp [hS0]
    | succ j ih =>
      rw [hS_step j (by omega)]
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (by omega)))
  have hρ_nn : 0 ≤ 1 - (A / B) / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : (A / B) / (k : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (((div_le_one hB).2 hAB).trans hk1)
    linarith
  have hrec : ∀ j < k,
      capturedGain Z₀ T C g O - capturedGain Z₀ T C g (S (j + 1)) ≤
        (1 - (A / B) / (k : ℝ)) * (capturedGain Z₀ T C g O - capturedGain Z₀ T C g (S j)) +
          stepErrorBound (S j) (Ξ j) := by
    intro j hj
    rw [hS_step j hj]
    have hcard_union : (S j ∪ (O \ S j)).card ≤ 2 * k := by
      rw [Finset.union_sdiff_self_eq_union]
      have h1 := Finset.card_union_le (S j) O
      have h2 := hScard j (by omega)
      omega
    exact mixed_near_oracle_one_step Z₀ T C g hk hA hB (S j) O hO
      (hlow (S j) (O \ S j) hcard_union)
      (fun q _ => hup (S j) q (le_trans (hScard j (by omega)) (by omega)))
      (G_tilde j) (Ξ j) (q_sel j) (hq_not_mem j hj) (hmax j hj) (herr j hj)
  have hunroll := linear_recursion_unroll
    (fun j => capturedGain Z₀ T C g O - capturedGain Z₀ T C g (S j))
    (fun j => stepErrorBound (S j) (Ξ j)) hρ_nn hrec m hm
  rw [hS0, capturedGain_empty, sub_zero] at hunroll
  linarith

/-- Certified mixed-refinement near-oracle lower bound after `k` accepted blocks with
exponential factor `1 - exp (-γ)`. -/
theorem mixed_near_oracle_k :
    (1 - Real.exp (-(A / B))) * capturedGain Z₀ T C g O -
        ∑ j ∈ Finset.range k,
          (1 - (A / B) / (k : ℝ)) ^ (k - 1 - j) * stepErrorBound (S j) (Ξ j) ≤
      capturedGain Z₀ T C g (S k) := by
  have hstep := mixed_near_oracle_step Z₀ T C g hk hA hB hAB hlow hup S q_sel G_tilde Ξ
    hS0 hS_step hq_not_mem hmax herr O hO le_rfl
  have hρ_nn : 0 ≤ 1 - (A / B) / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : (A / B) / (k : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (((div_le_one hB).2 hAB).trans hk1)
    linarith
  have hexp_one : 1 - (A / B) / (k : ℝ) ≤ Real.exp (-((A / B) / (k : ℝ))) := by
    linarith [Real.add_one_le_exp (-((A / B) / (k : ℝ)))]
  have hexp_pow : (1 - (A / B) / (k : ℝ)) ^ k ≤ Real.exp (-(A / B)) := by
    calc
      (1 - (A / B) / (k : ℝ)) ^ k
          ≤ (Real.exp (-((A / B) / (k : ℝ)))) ^ k := pow_le_pow_left₀ hρ_nn hexp_one k
      _ = Real.exp ((k : ℝ) * (-((A / B) / (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(A / B)) := by
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        congr 1
        field_simp [hk_ne]
  have hcmp := mul_le_mul_of_nonneg_right (by linarith :
    1 - Real.exp (-(A / B)) ≤ 1 - (1 - (A / B) / (k : ℝ)) ^ k) (capturedGain_nonneg Z₀ T C g O)
  linarith

/-- Equivalent squared-residual form of the near-oracle bound after `k` accepted blocks. -/
theorem mixed_near_oracle_residual_k :
    ‖minresResidual (enrichedSpace Z₀ T C (S k)) g‖ ^ 2 ≤
      ‖minresResidual (enrichedSpace Z₀ T C O) g‖ ^ 2 +
        Real.exp (-(A / B)) * capturedGain Z₀ T C g O +
        ∑ j ∈ Finset.range k,
          (1 - (A / B) / (k : ℝ)) ^ (k - 1 - j) * stepErrorBound (S j) (Ξ j) := by
  have hk_bound := mixed_near_oracle_k Z₀ T C g hk hA hB hAB hlow hup S q_sel G_tilde Ξ
    hS0 hS_step hq_not_mem hmax herr O hO
  have hSk_def := capturedGain_def Z₀ T C g (S k)
  have hO_def := capturedGain_def Z₀ T C g O
  linarith

end NearOracleSequence

end MixedNearOracle

/-! ### Adaptive refinement certification gate and non-vacuity witness -/

section AlgorithmGateAndWitness

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Per-candidate certification gate soundness: a candidate passing the certified positive-gain
and stability audit guarantees strictly positive true Schur gain and strict squared-residual
decrease upon enlargement. -/
theorem algorithm_candidate_gate_sound [CompleteSpace Y] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (T : X →L[ℝ] Y) (C : E →L[ℝ] X) (g : Y)
    {G_tilde Ξ A_C : ℝ}
    (herr : |schurGain (innovationOp Z T C) (minresResidual Z g) - G_tilde| ≤ Ξ)
    (hgate_gain : 0 < G_tilde - Ξ) (hgate_stab : 0 < A_C)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp Z T C).toLinearMap)ᗮ,
      A_C * ‖z‖ ^ 2 ≤ ⟪z, schurGram (innovationOp Z T C) z⟫_ℝ) :
    let _ : (Z ⊔ LinearMap.range (T.comp C).toLinearMap).HasOrthogonalProjection :=
      hasOrthogonalProjection_sup_range_comp Z T C
    G_tilde - Ξ ≤ schurGain (innovationOp Z T C) (minresResidual Z g) ∧
      schurGain (innovationOp Z T C) (minresResidual Z g) ≤
        ‖schurResidual (innovationOp Z T C) (minresResidual Z g)‖ ^ 2 / A_C ∧
      ‖minresResidual (Z ⊔ LinearMap.range (T.comp C).toLinearMap) g‖ ^ 2 ≤
        ‖minresResidual Z g‖ ^ 2 - (G_tilde - Ξ) ∧
      ‖minresResidual (Z ⊔ LinearMap.range (T.comp C).toLinearMap) g‖ ^ 2 <
        ‖minresResidual Z g‖ ^ 2 := by
  have _ : (Z ⊔ LinearMap.range (T.comp C).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_sup_range_comp Z T C
  have htrue_ge : G_tilde - Ξ ≤ schurGain (innovationOp Z T C) (minresResidual Z g) := by
    linarith [(abs_sub_le_iff.1 herr).2]
  have hup := schurGain_le_div_of_lower_bound (innovationOp Z T C) (minresResidual Z g)
    hgate_stab hlow
  have hdrop := schurGain_eq_residual_drop Z T C g
  exact ⟨htrue_ge, hup, by linarith, by linarith⟩

/-- Optional prospective certification gate soundness: when a computed candidate block `C_hat`
approximates an ideal block `C` with quotient stability bound `√A_C`, perturbation bound
`‖Q_hat - Q‖ ≤ ε_C < √A_C`, certified contraction ratio `prospectiveCertRatio A_C ε_C γ < 1`,
and passes the base positive-gain audit, `C_hat` retains a positive quotient stability lower bound
`√A_C - ε_C > 0` and guarantees both the prospective residual contraction bound and strict
residual decrease upon enlargement. -/
theorem algorithm_prospective_gate_sound [CompleteSpace Y] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (T : X →L[ℝ] Y)
    (C C_hat : E →L[ℝ] X) (g : Y)
    {G_tilde Ξ A_C ε_C : ℝ}
    (herr : |schurGain (innovationOp Z T C_hat) (minresResidual Z g) - G_tilde| ≤ Ξ)
    (hgate_gain : 0 < G_tilde - Ξ)
    (hA : 0 < A_C)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp Z T C).toLinearMap)ᗮ,
      Real.sqrt A_C * ‖z‖ ≤ ‖innovationOp Z T C z‖)
    (hpert : ‖innovationOp Z T C_hat - innovationOp Z T C‖ ≤ ε_C)
    (hprosp_eps : ε_C < Real.sqrt A_C)
    (hr : minresResidual Z g ≠ 0)
    (hprosp_rho : prospectiveCertRatio A_C ε_C
      (schurGain (innovationOp Z T C) (minresResidual Z g) /
        ‖minresResidual Z g‖ ^ 2) < 1) :
    let _ : (Z ⊔ LinearMap.range (T.comp C_hat).toLinearMap).HasOrthogonalProjection :=
      hasOrthogonalProjection_sup_range_comp Z T C_hat
    0 < Real.sqrt A_C - ε_C ∧
      (∀ z ∈ (LinearMap.ker (innovationOp Z T C).toLinearMap)ᗮ,
        (Real.sqrt A_C - ε_C) * ‖z‖ ≤ ‖innovationOp Z T C_hat z‖) ∧
      ‖minresResidual (Z ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ /
          ‖minresResidual Z g‖ ≤
        prospectiveCertRatio A_C ε_C
          (schurGain (innovationOp Z T C) (minresResidual Z g) /
            ‖minresResidual Z g‖ ^ 2) ∧
      ‖minresResidual (Z ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ <
        ‖minresResidual Z g‖ ∧
      0 < schurGain (innovationOp Z T C_hat) (minresResidual Z g) ∧
      ‖minresResidual (Z ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ ^ 2 ≤
        ‖minresResidual Z g‖ ^ 2 - (G_tilde - Ξ) := by
  have _ : (Z ⊔ LinearMap.range (T.comp C_hat).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_sup_range_comp Z T C_hat
  have hstab := prospective_stability_transfer
    (innovationOp Z T C) (innovationOp Z T C_hat) hlow hpert
  have hcert := prospective_enrichment_certificate Z T C C_hat g hA hlow hpert hr
  have hstrict := prospective_strict_improvement Z T C C_hat g hA hlow hpert hr hprosp_rho
  have hdrop := schurGain_eq_residual_drop Z T C_hat g
  have htrue_ge : G_tilde - Ξ ≤ schurGain (innovationOp Z T C_hat) (minresResidual Z g) := by
    linarith [(abs_sub_le_iff.1 herr).2]
  exact ⟨sub_pos.mpr hprosp_eps, hstab, hcert, hstrict, by linarith, by linarith⟩

/-- Per-step adaptive loop soundness: passing the coverage floor and bulk selection test
guarantees a strict contraction of the squared residual norm by at least `1 - θ * α₀`. -/
theorem algorithm_step_contraction_sound {ι : Type*} {E : ι → Type*}
    [∀ q, NormedAddCommGroup (E q)] [∀ q, InnerProductSpace ℝ (E q)]
    [∀ q, FiniteDimensional ℝ (E q)]
    (Z W : Submodule ℝ Y) [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hW : W ≤ Zᗮ) (T : X →L[ℝ] Y) (C : ∀ q : ι, E q →L[ℝ] X) (B_m : Finset ι) (g : Y)
    {G_pool_lo G_sel_lo α₀ θ : ℝ}
    (hα₀ : 0 < α₀) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hr_ne : minresResidual Z g ≠ 0)
    (hG_pool_lo : G_pool_lo ≤ poolGain Z W g)
    (hcov_floor : α₀ ≤ coverageFraction G_pool_lo (minresResidual Z g))
    (hG_sel_lo : G_sel_lo ≤
      ‖minresResidual Z g‖ ^ 2 - ‖minresResidual (enrichedSpace Z T C B_m) g‖ ^ 2)
    (hbulk : θ * G_pool_lo ≤ G_sel_lo) :
    0 ≤ 1 - θ * α₀ ∧ 1 - θ * α₀ < 1 ∧
      ‖minresResidual (enrichedSpace Z T C B_m) g‖ ^ 2 ≤
        (1 - θ * α₀) * ‖minresResidual Z g‖ ^ 2 ∧
      ‖minresResidual (enrichedSpace Z T C B_m) g‖ ^ 2 < ‖minresResidual Z g‖ ^ 2 := by
  have hr2_pos : 0 < ‖minresResidual Z g‖ ^ 2 := pow_pos (norm_pos_iff.2 hr_ne) 2
  have hα_cov : α₀ * ‖minresResidual Z g‖ ^ 2 ≤ G_pool_lo := by
    rwa [coverageFraction_def, le_div_iff₀ hr2_pos] at hcov_floor
  rcases bulk_coverage_contraction_certified hW g hα₀ hθ hθ1 hG_pool_lo hα_cov hG_sel_lo hbulk
      hr_ne with ⟨h0, h1, hcontr⟩
  exact ⟨h0, h1, hcontr, by nlinarith⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: a non-trivial one-dimensional incumbent
subspace `Z₀`, nonzero residual `r₀`, and orthogonal candidate block `C` jointly satisfy the
quotient Riesz bounds `A = B = 1 > 0`, strict positive Schur gain `G_C = 1`, pool coverage
`α = 1`, retention `θ = 1/2`, and strict contraction factor `1/2 < 1`. -/
theorem nonvacuity_bulk_and_near_oracle :
    ∃ (Z₀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : Z₀.HasOrthogonalProjection) (_ : W.HasOrthogonalProjection)
      (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2)),
      Z₀ ≠ ⊥ ∧ Z₀ ≠ ⊤ ∧ W ≤ Z₀ᗮ ∧ minresResidual Z₀ g ≠ 0 ∧
      (∀ z ∈ (LinearMap.ker (innovationOp Z₀ T C).toLinearMap)ᗮ,
        (1 : ℝ) * ‖z‖ ^ 2 ≤ ⟪z, schurGram (innovationOp Z₀ T C) z⟫_ℝ ∧
        ⟪z, schurGram (innovationOp Z₀ T C) z⟫_ℝ ≤ (1 : ℝ) * ‖z‖ ^ 2) ∧
      0 < schurGain (innovationOp Z₀ T C) (minresResidual Z₀ g) ∧
      poolGain Z₀ W g = ‖minresResidual Z₀ g‖ ^ 2 ∧
      let _ : (Z₀ ⊔ LinearMap.range (T.comp C).toLinearMap).HasOrthogonalProjection :=
        hasOrthogonalProjection_sup_range_comp Z₀ T C
      ‖minresResidual (Z₀ ⊔ LinearMap.range (T.comp C).toLinearMap) g‖ ^ 2 ≤
        (1 - (1 / 2 : ℝ) * 1) * ‖minresResidual Z₀ g‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ : EuclideanSpace ℝ (Fin 2) := b 0
  let e₁ : EuclideanSpace ℝ (Fin 2) := b 1
  let Z₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  let T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₁
  let g : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 0
  have he₁_norm : ‖e₁‖ = 1 := b.orthonormal.1 1
  have horth01 : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he₁_mem_orth : e₁ ∈ Z₀ᗮ := by
    intro u hu
    rcases Submodule.mem_span_singleton.1 hu with ⟨t, rfl⟩
    rw [inner_smul_left, horth01, mul_zero]
  have hW_le : W ≤ Z₀ᗮ := by
    intro u hu
    rcases Submodule.mem_span_singleton.1 hu with ⟨t, rfl⟩
    exact Z₀ᗮ.smul_mem t he₁_mem_orth
  have hZ₀_ne_bot : Z₀ ≠ ⊥ := by
    intro hbot
    have h0 : e₀ = 0 := (Submodule.mem_bot ℝ).1
      (hbot ▸ Submodule.subset_span (Set.mem_singleton e₀))
    rw [h0, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have hZ₀_ne_top : Z₀ ≠ ⊤ := by
    intro htop
    have h0 : ⟪e₁, e₁⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 he₁_mem_orth e₁ (htop ▸ Submodule.mem_top)
    rw [real_inner_self_eq_norm_sq, he₁_norm] at h0
    norm_num at h0
  have hproj_g : Z₀.starProjection g = e₀ := by
    refine starProjection_eq_of_mem_of_sub_mem_orthogonal Z₀
      (Submodule.subset_span (Set.mem_singleton e₀)) ?_
    simpa [g] using he₁_mem_orth
  have hr₀ : minresResidual Z₀ g = e₁ := by
    rw [minresResidual_def, hproj_g]
    simp [g]
  have hr₀_ne : minresResidual Z₀ g ≠ 0 := by
    rw [hr₀]
    intro h0
    rw [h0, norm_zero] at he₁_norm
    norm_num at he₁_norm
  have hQ_apply : ∀ t : ℝ, innovationOp Z₀ T C t = t • e₁ := by
    intro t
    rw [innovationOp_apply]
    exact Submodule.starProjection_eq_self_iff.2 (Z₀ᗮ.smul_mem t he₁_mem_orth)
  have hD_self : ∀ t : ℝ, ⟪t, schurGram (innovationOp Z₀ T C) t⟫_ℝ = ‖t‖ ^ 2 := by
    intro t
    rw [inner_schurGram_self, hQ_apply, norm_smul, he₁_norm, mul_one]
  have hpool : poolGain Z₀ W g = ‖minresResidual Z₀ g‖ ^ 2 := by
    rw [poolGain_def, hr₀, Submodule.starProjection_eq_self_iff.2
      (Submodule.subset_span (Set.mem_singleton e₁))]
  have hrange : LinearMap.range (T.comp C).toLinearMap = W := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨t, rfl⟩
    · intro hy
      rcases Submodule.mem_span_singleton.1 hy with ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  have _ : (Z₀ ⊔ LinearMap.range (T.comp C).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_sup_range_comp Z₀ T C
  have hg_mem : g ∈ Z₀ ⊔ LinearMap.range (T.comp C).toLinearMap := by
    rw [hrange]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have hr_next : minresResidual (Z₀ ⊔ LinearMap.range (T.comp C).toLinearMap) g = 0 := by
    rw [minresResidual_def, Submodule.starProjection_eq_self_iff.2 hg_mem, sub_self]
  have hgain : schurGain (innovationOp Z₀ T C) (minresResidual Z₀ g) = 1 := by
    rw [← schurGain_eq_residual_drop Z₀ T C g, hr₀, hr_next, he₁_norm, norm_zero]
    norm_num
  refine ⟨Z₀, W, inferInstance, inferInstance, T, C, g, hZ₀_ne_bot, hZ₀_ne_top, hW_le, hr₀_ne,
    fun z _ => by rw [one_mul, hD_self]; exact ⟨le_rfl, le_rfl⟩,
    by rw [hgain]; norm_num, hpool,
    by dsimp only; rw [hr_next, hr₀, norm_zero, he₁_norm]; norm_num⟩

/-- Concrete non-degenerate witness for `finite_run_dimension_work_certificate` on
`X = Y = EuclideanSpace ℝ (Fin 4)` with `N = 2`, `V 0 = span {e₀}`, `E 0 = EuclideanSpace ℝ (Fin 2)`
having nontrivial kernel overlap `ker Q₀ ≠ ⊥` (quotient dimension drops from `2` to `1`),
`E 1 = ℝ` adding `e₂`, strict nesting `V 0 < V 1 < V 2 ≠ ⊤`, `finrank V 2 = 3 = 1 + (1 + 1)`,
and accumulated work `work 2 = 2 + 3 = 5`. -/
theorem nonvacuity_finite_run_dimension_work :
    ∃ (E : ℕ → Type) (_ : ∀ m, NormedAddCommGroup (E m))
      (_ : ∀ m, InnerProductSpace ℝ (E m)) (_ : ∀ m, FiniteDimensional ℝ (E m))
      (V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 4))) (_ : FiniteDimensional ℝ (V 0))
      (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (_ : ∀ m, ((V m).map T.toLinearMap).HasOrthogonalProjection)
      (C : ∀ m, E m →L[ℝ] EuclideanSpace ℝ (Fin 4)) (work κ : ℕ → ℝ),
      V 0 ≠ ⊥ ∧ V 0 ≠ ⊤ ∧ V 0 < V 1 ∧ V 1 < V 2 ∧ V 2 ≠ ⊤ ∧
      LinearMap.ker (innovationOp ((V 0).map T.toLinearMap) T (C 0)).toLinearMap ≠ ⊥ ∧
      Module.finrank ℝ (E 0) = 2 ∧
      (∀ m < 2, V (m + 1) = V m ⊔
        ((LinearMap.ker (innovationOp ((V m).map T.toLinearMap) T (C m)).toLinearMap)ᗮ).map
          (C m).toLinearMap) ∧
      work 0 = 0 ∧ (∀ m < 2, work (m + 1) = work m + κ m) ∧
      (∀ m, κ m = if m = 0 then 2 else 3) ∧
      Module.finrank ℝ (V 0) = 1 ∧
      Module.finrank ℝ (E 0 ⧸ LinearMap.ker
        (innovationOp ((V 0).map T.toLinearMap) T (C 0)).toLinearMap) = 1 ∧
      Module.finrank ℝ (E 1 ⧸ LinearMap.ker
        (innovationOp ((V 1).map T.toLinearMap) T (C 1)).toLinearMap) = 1 ∧
      Module.finrank ℝ (V 2) = 3 ∧ work 2 = 5 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let e₀ := b 0
  let e₁ := b 1
  let e₂ := b 2
  let e₃ := b 3
  let E : ℕ → Type := fun | 0 => EuclideanSpace ℝ (Fin 2) | _ + 1 => ℝ
  let instNorm : ∀ m, NormedAddCommGroup (E m) := fun | 0 => inferInstance | _ + 1 => inferInstance
  let instInner : ∀ m, InnerProductSpace ℝ (E m) := fun
    | 0 => inferInstance | _ + 1 => inferInstance
  let instFin : ∀ m, FiniteDimensional ℝ (E m) := fun
    | 0 => inferInstance | _ + 1 => inferInstance
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ {e₀}
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := V₀ ⊔ Submodule.span ℝ {e₁}
  let V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := V₁ ⊔ Submodule.span ℝ {e₂}
  let V : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := fun | 0 => V₀ | 1 => V₁ | _ + 2 => V₂
  let T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))
  have instProj : ∀ m, ((V m).map T.toLinearMap).HasOrthogonalProjection := fun _ => inferInstance
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let C₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    π₀.smulRight e₀ + π₁.smulRight e₁
  let C₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₂
  let C : ∀ m, E m →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun | 0 => C₀ | _ + 1 => C₁
  let κ : ℕ → ℝ := fun m => if m = 0 then 2 else 3
  let work : ℕ → ℝ := fun | 0 => 0 | 1 => 2 | _ + 2 => 5
  have hnorm : ∀ i : Fin 4, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hne : ∀ i : Fin 4, b i ≠ 0 := fun i hi => by
    have h1 := hnorm i; rw [hi, norm_zero] at h1; norm_num at h1
  have horth : ∀ i j : Fin 4, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := fun i j hij => b.orthonormal.2 hij
  have orth_singleton : ∀ {i j : Fin 4}, i ≠ j → b j ∈ (Submodule.span ℝ {b i})ᗮ := by
    intro i j hij u hu
    rcases Submodule.mem_span_singleton.1 hu with ⟨t, rfl⟩
    rw [inner_smul_left, horth i j hij, mul_zero]
  have orth_sup : ∀ {W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} {x},
      x ∈ W₁ᗮ → x ∈ W₂ᗮ → x ∈ (W₁ ⊔ W₂)ᗮ := by
    intro W₁ W₂ x h₁ h₂ u hu
    rcases Submodule.mem_sup.1 hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [inner_add_left, (Submodule.mem_orthogonal _ _).1 h₁ _ hu₁,
      (Submodule.mem_orthogonal _ _).1 h₂ _ hu₂, add_zero]
  have he₁_orth0 : e₁ ∈ (V 0)ᗮ := orth_singleton (by decide)
  have he₂_orth1 : e₂ ∈ (V 1)ᗮ :=
    orth_sup (orth_singleton (by decide)) (orth_singleton (by decide))
  have he₃_orth2 : e₃ ∈ (V 2)ᗮ :=
    orth_sup (orth_sup (orth_singleton (by decide)) (orth_singleton (by decide)))
      (orth_singleton (by decide))
  have not_mem_of_orth : ∀ {W : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} {i : Fin 4},
      b i ∈ Wᗮ → b i ∉ W := fun {W i} hi_orth hi_mem => by
    have h0 : ⟪b i, b i⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hi_orth _ hi_mem
    rw [real_inner_self_eq_norm_sq, hnorm i] at h0; norm_num at h0
  have he₁_nmem0 : e₁ ∉ V 0 := not_mem_of_orth he₁_orth0
  have he₂_nmem1 : e₂ ∉ V 1 := not_mem_of_orth he₂_orth1
  have he₃_nmem2 : e₃ ∉ V 2 := not_mem_of_orth he₃_orth2
  have hV0_ne_bot : V 0 ≠ ⊥ := fun h =>
    hne 0 ((Submodule.mem_bot ℝ).1 (h ▸ Submodule.subset_span (Set.mem_singleton e₀)))
  have hV0_ne_top : V 0 ≠ ⊤ := fun h => he₁_nmem0 (h ▸ Submodule.mem_top)
  have hV2_ne_top : V 2 ≠ ⊤ := fun h => he₃_nmem2 (h ▸ Submodule.mem_top)
  have hC₀_apply : ∀ v : EuclideanSpace ℝ (Fin 2), C₀ v = v 0 • e₀ + v 1 • e₁ := fun _ => rfl
  have hZ₀_eq : (V 0).map T.toLinearMap = V 0 := Submodule.map_id (V 0)
  have hQ₀_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      innovationOp ((V 0).map T.toLinearMap) T C₀ v = v 1 • e₁ := by
    intro v
    rw [innovationOp_apply, ← minresResidual_eq_orthogonal_starProjection, minresResidual_def]
    have hT_C : T (C₀ v) = v 0 • e₀ + v 1 • e₁ := by simpa [T] using hC₀_apply v
    have hproj : ((V 0).map T.toLinearMap).starProjection (T (C₀ v)) = v 0 • e₀ := by
      refine starProjection_eq_of_mem_of_sub_mem_orthogonal _ ?_ ?_
      · rw [hZ₀_eq]; exact (V 0).smul_mem (v 0) (Submodule.subset_span (Set.mem_singleton e₀))
      · rw [hZ₀_eq, hT_C, add_sub_cancel_left]; exact (V 0)ᗮ.smul_mem (v 1) he₁_orth0
    rw [hproj, hT_C, add_sub_cancel_left]
  have hker0_iff : ∀ v : EuclideanSpace ℝ (Fin 2),
      v ∈ LinearMap.ker (innovationOp ((V 0).map T.toLinearMap) T C₀).toLinearMap ↔ v 1 = 0 := by
    intro v; rw [LinearMap.mem_ker]
    change innovationOp ((V 0).map T.toLinearMap) T C₀ v = 0 ↔ v 1 = 0
    rw [hQ₀_apply v, smul_eq_zero]; exact ⟨fun h => h.resolve_right (hne 1), Or.inl⟩
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℝ))
  have hu₀_mem :
      u₀ ∈ LinearMap.ker (innovationOp ((V 0).map T.toLinearMap) T C₀).toLinearMap :=
    (hker0_iff u₀).2 (by simp [u₀])
  have hker0_ne_bot :
      LinearMap.ker (innovationOp ((V 0).map T.toLinearMap) T (C 0)).toLinearMap ≠ ⊥ := by
    intro hbot
    have h0 : u₀ = 0 := (Submodule.mem_bot ℝ).1 (hbot ▸ hu₀_mem)
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
    simp [u₀] at h1
  have hinner2 : ∀ x y : EuclideanSpace ℝ (Fin 2), ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hmap0 :
      ((LinearMap.ker (innovationOp ((V 0).map T.toLinearMap) T C₀).toLinearMap)ᗮ).map
          C₀.toLinearMap = Submodule.span ℝ {e₁} := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      have hv0 : v 0 = 0 := by
        have h0 : ⟪u₀, v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hv _ hu₀_mem
        rw [hinner2] at h0; simpa [u₀] using h0
      change C₀ v ∈ Submodule.span ℝ {e₁}
      rw [hC₀_apply v, hv0, zero_smul, zero_add]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₁))
    · intro y hy; rcases Submodule.mem_span_singleton.1 hy with ⟨c, rfl⟩
      refine ⟨c • u₁, ?_, ?_⟩
      · intro w hw
        rw [inner_smul_right, real_inner_comm, hinner2]
        simp [u₁, (hker0_iff w).1 hw]
      · change C₀ (c • u₁) = c • e₁
        rw [map_smul, hC₀_apply u₁]; simp [u₁]
  have hQ₁_apply : ∀ c : ℝ, innovationOp ((V 1).map T.toLinearMap) T C₁ c = c • e₂ := fun c => by
    rw [innovationOp_apply, show T (C₁ c) = c • e₂ by simp [T, C₁]]
    refine Submodule.starProjection_eq_self_iff.2 ?_
    rw [show (V 1).map T.toLinearMap = V 1 from Submodule.map_id (V 1)]
    exact (V 1)ᗮ.smul_mem c he₂_orth1
  have hker1_bot : LinearMap.ker (innovationOp ((V 1).map T.toLinearMap) T C₁).toLinearMap = ⊥ :=
    eq_bot_iff.2 fun c hc => by
      rw [LinearMap.mem_ker] at hc
      change innovationOp ((V 1).map T.toLinearMap) T C₁ c = 0 at hc
      rw [hQ₁_apply c, smul_eq_zero] at hc; exact hc.resolve_right (hne 2)
  have hmap1 :
      ((LinearMap.ker (innovationOp ((V 1).map T.toLinearMap) T C₁).toLinearMap)ᗮ).map
          C₁.toLinearMap = Submodule.span ℝ {e₂} := by
    rw [hker1_bot, Submodule.bot_orthogonal_eq_top, Submodule.map_top]
    ext y; constructor
    · rintro ⟨c, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
    · intro hy; rcases Submodule.mem_span_singleton.1 hy with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  have hV_step : ∀ m < 2, V (m + 1) = V m ⊔
      ((LinearMap.ker (innovationOp ((V m).map T.toLinearMap) T (C m)).toLinearMap)ᗮ).map
        (C m).toLinearMap := fun m hm => by
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · change V₁ = V₀ ⊔ ((LinearMap.ker (innovationOp ((V 0).map T.toLinearMap) T
          C₀).toLinearMap)ᗮ).map C₀.toLinearMap
      rw [hmap0]
    · change V₂ = V₁ ⊔ ((LinearMap.ker (innovationOp ((V 1).map T.toLinearMap) T
          C₁).toLinearMap)ᗮ).map C₁.toLinearMap
      rw [hmap1]
  have hwork0 : work 0 = 0 := rfl
  have hwork : ∀ m < 2, work (m + 1) = work m + κ m := fun m hm => by
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> norm_num [work, κ]
  have hcert := finite_run_dimension_work_certificate V T C work κ 2 hV_step hwork0 hwork
  have hV0_dim : Module.finrank ℝ (V 0) = 1 := finrank_span_singleton (hne 0)
  have hquot0 : Module.finrank ℝ (E 0 ⧸ LinearMap.ker
      (innovationOp ((V 0).map T.toLinearMap) T (C 0)).toLinearMap) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) ⧸ LinearMap.ker
      (innovationOp ((V 0).map T.toLinearMap) T C₀).toLinearMap) = 1
    rw [← finrank_map_ker_orthogonal_eq_quotient (V 0) T C₀, hmap0]
    exact finrank_span_singleton (hne 1)
  have hquot1 : Module.finrank ℝ (E 1 ⧸ LinearMap.ker
      (innovationOp ((V 1).map T.toLinearMap) T (C 1)).toLinearMap) = 1 := by
    change Module.finrank ℝ (ℝ ⧸ LinearMap.ker
      (innovationOp ((V 1).map T.toLinearMap) T C₁).toLinearMap) = 1
    rw [← finrank_map_ker_orthogonal_eq_quotient (V 1) T C₁, hmap1]
    exact finrank_span_singleton (hne 2)
  have hV2_dim : Module.finrank ℝ (V 2) = 3 := by
    have hdim := hcert.2.2.1
    rw [Finset.sum_range_succ, Finset.sum_range_one, hV0_dim, hquot0, hquot1] at hdim; omega
  have hwork2 : work 2 = 5 := by
    rw [hcert.2.2.2, Finset.sum_range_succ, Finset.sum_range_one]; norm_num [κ]
  have hV0_lt_V1 : V 0 < V 1 := lt_of_le_of_ne (hcert.1 0 (by decide)) fun heq =>
    he₁_nmem0 (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton e₁)))
  have hV1_lt_V2 : V 1 < V 2 := lt_of_le_of_ne (hcert.1 1 (by decide)) fun heq =>
    he₂_nmem1 (heq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton e₂)))
  refine ⟨E, instNorm, instInner, instFin, V, inferInstance, T, instProj, C, work, κ,
    hV0_ne_bot, hV0_ne_top, hV0_lt_V1, hV1_lt_V2, hV2_ne_top, hker0_ne_bot,
    finrank_euclideanSpace_fin, hV_step, hwork0, hwork, fun _ => rfl, hV0_dim,
    hquot0, hquot1, hV2_dim, hwork2⟩

end AlgorithmGateAndWitness

end Papers.arxiv_2608_11764
