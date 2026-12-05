module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Herrera, John Driscoll, Sigal Gottlieb,
   Zachary J. Grant, Tej Sai Kakumanu, and Andrew Christlieb, "Performance Evaluation of Stabilized
   Corrections for Mixed Precision Runge--Kutta Methods", arXiv:2607.10967,
   https://arxiv.org/abs/2607.10967. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   models, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.MixedPrecisionDIRK
public import Papers.arxiv_2607_10967.PrecisionAndSchemes

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Mixed-Precision DIRK Error Bounds and Explicit Corrections

Formalization of Sections 2.0–2.2 of Herrera, Driscoll, Gottlieb, Grant,
Kakumanu, and Christlieb (`arXiv:2607.10967`), instantiated on `sdirk2Tableau`, `sdirk3Tableau`,
and `sdirk4Tableau`:

1. **IVP & Fréchet-derivative Lipschitz bridge (`eq:ivp`)**: `lipschitzWith_of_hasFDerivAt_norm_le`,
   `lipschitz_of_hasFDerivAt_norm_le`, `norm_sub_fderiv_apply_le`,
   `ivp_existsUnique_of_hasFDerivAt_norm_le`, and `IsContractiveBoundedDeriv`.
2. **Mixed-precision DIRK error & dominance (`eq:mp`, `eq:mp-stage`, `eq:mp-update`)**: global
   `O(ε * dt)` bounds (`sdirk2/3/4Tableau_mpDirk_global_error_le`), `sdirk2` exact flow convergence
   (`sdirk2Tableau_rkStep_iterate_sub_flowOfLipschitz_le`), and perturbation dominance
   (`perturbation_dominates_scheme_error_of_le`, `exists_dt_perturbation_dominates_scheme_error`,
   `mpDirk_total_error_dominated_by_perturbation`,
   `sdirk2Tableau_mpDirk_error_dominated_of_pairing`).
3. **Explicit corrections (`eq:exp-fp`)**: `O(ε * dt^p)` mitigation on SDIRK2/3/4, single-stage
   convergence (`α * dt * L < 1`), and dissipative divergence (`α * dt * L ≥ 1`) for `sdirk2Diag`,
   `sdirk3Diag`, `sdirk4Diag`.

## Main declarations

- **Tableau norms & IVP bridge**: `Papers.arxiv_2607_10967.sdirk2Tableau_rowSumNorm`,
  `Papers.arxiv_2607_10967.sdirk3Tableau_rowSumNorm`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_rowSumNorm`,
  `Papers.arxiv_2607_10967.sdirk4Diag_lt`,
  `Papers.arxiv_2607_10967.lipschitzWith_of_hasFDerivAt_norm_le`,
  `Papers.arxiv_2607_10967.lipschitz_of_hasFDerivAt_norm_le`,
  `Papers.arxiv_2607_10967.norm_sub_fderiv_apply_le`,
  `Papers.arxiv_2607_10967.ivp_existsUnique_of_hasFDerivAt_norm_le`,
  `Papers.arxiv_2607_10967.IsContractiveBoundedDeriv`.
- **Mixed-precision error & explicit corrections**:
  `Papers.arxiv_2607_10967.norm_mpDirkStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt`,
  `Papers.arxiv_2607_10967.sdirk2Tableau_mpDirk_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk3Tableau_mpDirk_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_mpDirk_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk2Tableau_rkStep_iterate_sub_flowOfLipschitz_le`,
  `Papers.arxiv_2607_10967.mpDirk_total_error_dominated_by_perturbation`,
  `Papers.arxiv_2607_10967.sdirk2Tableau_mpDirk_error_dominated_of_pairing`,
  `Papers.arxiv_2607_10967.sdirk2Tableau_explicitCorr_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk3Tableau_explicitCorr_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_explicitCorr_global_error_le`,
  `Papers.arxiv_2607_10967.tendsto_explicitCorrIter_of_hasFDerivAt`,
  `Papers.arxiv_2607_10967.sdirk2Diag_explicitCorr_diverges_witness`,
  `Papers.arxiv_2607_10967.sdirk3Diag_explicitCorr_diverges_witness`,
  `Papers.arxiv_2607_10967.sdirk4Diag_explicitCorr_diverges_witness`.

## Source correspondence

- `conference_101719.tex`, Section 2 (`\label{sec:methods}`,
  lines 82–173): `\label{eq:ivp}` (lines 84–90), Section 2.1 (`\label{eq:mp}`, lines 94–143),
  and Section 2.2
  (`\label{eq:exp-fp}`, lines 145–173).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10967

open scoped NNReal Topology

/-! ### Study SDIRK Tableau Norms and Bounds -/

section StudyTableauNorms
/-- `sdirk2Tableau` is diagonally implicit. -/
theorem sdirk2Tableau_isDiagonallyImplicit : sdirk2Tableau.IsDiagonallyImplicit :=
  sdirk2Tableau_isSDIRK.isDiagonallyImplicit
/-- `sdirk3Tableau` is diagonally implicit. -/
theorem sdirk3Tableau_isDiagonallyImplicit : sdirk3Tableau.IsDiagonallyImplicit :=
  sdirk3Tableau_isSDIRK.isDiagonallyImplicit
/-- `sdirk4Tableau` is diagonally implicit. -/
theorem sdirk4Tableau_isDiagonallyImplicit : sdirk4Tableau.IsDiagonallyImplicit :=
  sdirk4Tableau_isSDIRK.isDiagonallyImplicit
@[simp, grind =] lemma sdirk2Tableau_rowSumNorm : sdirk2Tableau.rowSumNorm = sdirk2Diag := by
  rw [sdirk2Tableau_def, sdirk2Diag_def, implicitMidpointTableau_rowSumNorm]
@[simp, grind =] lemma sdirk2Tableau_weightNorm : sdirk2Tableau.weightNorm = 1 := by
  rw [sdirk2Tableau_def, implicitMidpointTableau_weightNorm]
private lemma rowSumNorm_le_of_forall {s : ℕ} {T : ButcherTableau s} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin s, ∑ j : Fin s, |T.matrix i j| ≤ M) : T.rowSumNorm ≤ M := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix i j‖₊) ≤ ⟨M, hM⟩ :=
    Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (by
      rw [NNReal.coe_sum]; exact h i)
  exact NNReal.coe_le_coe.mpr hsup
@[simp, grind =] lemma sdirk3Tableau_rowSumNorm :
    sdirk3Tableau.rowSumNorm = 3 * sdirk3Diag - 1 := by
  have hgt := sdirk3Diag_bounds.1; have hdpos := sdirk3Diag_pos
  have h0 : ∑ j : Fin 2, |sdirk3Tableau.matrix 0 j| ≤ 3 * sdirk3Diag - 1 := by
    simp only [Fin.sum_univ_two, sdirk3Tableau_matrix_zero_zero, sdirk3Tableau_matrix_zero_one,
      abs_zero, add_zero, abs_of_pos hdpos]; linarith
  have h1 : ∑ j : Fin 2, |sdirk3Tableau.matrix 1 j| ≤ 3 * sdirk3Diag - 1 := by
    simp only [Fin.sum_univ_two, sdirk3Tableau_matrix_one_zero, sdirk3Tableau_matrix_one_one,
      abs_of_neg (by linarith : 1 - 2 * sdirk3Diag < 0), abs_of_pos hdpos]; linarith
  refine le_antisymm (rowSumNorm_le_of_forall (by linarith) fun i ↦ by
    fin_cases i <;> [exact h0; exact h1]) ?_
  have hrow := sdirk3Tableau.sum_abs_matrix_le_rowSumNorm 1
  simp only [Fin.sum_univ_two, sdirk3Tableau_matrix_one_zero, sdirk3Tableau_matrix_one_one,
    abs_of_neg (by linarith : 1 - 2 * sdirk3Diag < 0), abs_of_pos hdpos] at hrow; linarith
@[simp, grind =] lemma sdirk3Tableau_weightNorm : sdirk3Tableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_two]; simp only [sdirk3Tableau_weights_apply]
  norm_num
@[simp, grind =] lemma sdirk4Tableau_rowSumNorm :
    sdirk4Tableau.rowSumNorm = (5 + 7 * sdirk4Alpha) / 2 := by
  have ha1 : 1 < sdirk4Alpha := sdirk4Alpha_eq_crouzeixSdirk4Alpha ▸ one_lt_crouzeixSdirk4Alpha
  have hr0 : ∑ j : Fin 3, |sdirk4Tableau.matrix 0 j| ≤ (5 + 7 * sdirk4Alpha) / 2 := by
    simp only [Fin.sum_univ_three, sdirk4Tableau_matrix_zero_zero, sdirk4Tableau_matrix_zero_one,
      sdirk4Tableau_matrix_zero_two, abs_zero, add_zero, sdirk4Diag_eq_half_one_add_alpha,
      abs_of_pos (by linarith : 0 < (1 + sdirk4Alpha) / 2)]; linarith
  have hr1 : ∑ j : Fin 3, |sdirk4Tableau.matrix 1 j| ≤ (5 + 7 * sdirk4Alpha) / 2 := by
    simp only [Fin.sum_univ_three, sdirk4Tableau_matrix_one_zero, sdirk4Tableau_matrix_one_one,
      sdirk4Tableau_matrix_one_two, abs_zero, add_zero, sdirk4Diag_eq_half_one_add_alpha,
      abs_of_neg (by linarith : -sdirk4Alpha / 2 < 0),
      abs_of_pos (by linarith : 0 < (1 + sdirk4Alpha) / 2)]; linarith
  have hr2 : ∑ j : Fin 3, |sdirk4Tableau.matrix 2 j| ≤ (5 + 7 * sdirk4Alpha) / 2 := by
    simp only [Fin.sum_univ_three, sdirk4Tableau_matrix_two_zero, sdirk4Tableau_matrix_two_one,
      sdirk4Tableau_matrix_two_two, sdirk4Diag_eq_half_one_add_alpha,
      abs_of_pos (by linarith : 0 < 1 + sdirk4Alpha),
      abs_of_neg (by linarith : -(1 + 2 * sdirk4Alpha) < 0),
      abs_of_pos (by linarith : 0 < (1 + sdirk4Alpha) / 2)]; linarith
  refine le_antisymm (rowSumNorm_le_of_forall (by linarith) fun i ↦ by
    fin_cases i <;> [exact hr0; exact hr1; exact hr2]) ?_
  have hrow := sdirk4Tableau.sum_abs_matrix_le_rowSumNorm 2
  simp only [Fin.sum_univ_three, sdirk4Tableau_matrix_two_zero, sdirk4Tableau_matrix_two_one,
    sdirk4Tableau_matrix_two_two, sdirk4Diag_eq_half_one_add_alpha,
    abs_of_pos (by linarith : 0 < 1 + sdirk4Alpha),
    abs_of_neg (by linarith : -(1 + 2 * sdirk4Alpha) < 0),
    abs_of_pos (by linarith : 0 < (1 + sdirk4Alpha) / 2)] at hrow; linarith
@[simp, grind =] lemma sdirk4Tableau_weightNorm : sdirk4Tableau.weightNorm = 1 := by
  have hpos : ∀ i : Fin 3, 0 < sdirk4Tableau.weights i := fun i ↦ by
    rw [sdirk4Tableau_def]; exact crouzeixSdirk4Tableau_weights_pos i
  rw [ButcherTableau.weightNorm_def]
  exact (Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hpos i)).trans
    sdirk4Tableau_isOrderFour.isOrderOne
/-- Rational upper bound `sdirk4Diag < 13 / 12`. -/
theorem sdirk4Diag_lt : sdirk4Diag < 13 / 12 := by
  have halt : sdirk4Alpha < 7 / 6 := sdirk4Alpha_eq_crouzeixSdirk4Alpha ▸ crouzeixSdirk4Alpha_lt
  rw [sdirk4Diag_eq_half_one_add_alpha]; linarith

end StudyTableauNorms

/-! ### Section 2 (`eq:ivp`): Fréchet-Derivative Lipschitz Bridge & Contractive RHS -/

section IVPAndLipschitzBridge
section DerivLipschitz
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {L : ℝ}
/-- Fréchet-derivative to `LipschitzWith` bridge via `convex_univ`. -/
theorem lipschitzWith_of_hasFDerivAt_norm_le (hL : 0 ≤ L)
    (hf : ∀ y : E, HasFDerivAt f (f' y) y) (hbound : ∀ y : E, ‖f' y‖ ≤ L) :
    LipschitzWith ⟨L, hL⟩ f :=
  lipschitzOnWith_univ.mp <| convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun y _ ↦ (hf y).hasFDerivWithinAt) (fun y _ ↦ by exact_mod_cast hbound y)
/-- Global Lipschitz bound `‖f u - f v‖ ≤ L * ‖u - v‖` from uniform derivative bound
`‖f' y‖ ≤ L`. -/
theorem lipschitz_of_hasFDerivAt_norm_le (hL : 0 ≤ L) (hf : ∀ y : E, HasFDerivAt f (f' y) y)
    (hbound : ∀ y : E, ‖f' y‖ ≤ L) (u v : E) : ‖f u - f v‖ ≤ L * ‖u - v‖ :=
  (lipschitzWith_of_hasFDerivAt_norm_le hL hf hbound).norm_sub_le u v
/-- Remainder Lipschitz estimate `‖(f u - f v) - J (u - v)‖ ≤ L_rem * ‖u - v‖` from
`‖f' y - J‖ ≤ L_rem`. -/
theorem norm_sub_fderiv_apply_le {J : E →L[ℝ] F} {L_rem : ℝ}
    (hf : ∀ y : E, HasFDerivAt f (f' y) y) (hbound : ∀ y : E, ‖f' y - J‖ ≤ L_rem) (u v : E) :
    ‖(f u - f v) - J (u - v)‖ ≤ L_rem * ‖u - v‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ ↦ (hf y).hasFDerivWithinAt) (fun y _ ↦ hbound y) (Set.mem_univ v) (Set.mem_univ u)
end DerivLipschitz
/-- Well-posedness (`∃!`) of `y' = f(y), y(0) = y₀` (`eq:ivp`) on a real Banach space `E`. -/
theorem ivp_existsUnique_of_hasFDerivAt_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {f' : E → E →L[ℝ] E} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ y : E, HasFDerivAt f (f' y) y) (hbound : ∀ y : E, ‖f' y‖ ≤ L)
    (y₀ : E) : ∃! γ : ℝ → E, γ 0 = y₀ ∧ ∀ t : ℝ, HasDerivAt γ (f (γ t)) t := by
  let hv := lipschitzWith_of_hasFDerivAt_norm_le hL hf hbound
  refine ⟨fun t ↦ TauCeti.flowOfLipschitz f hv t y₀,
    ⟨Flow.map_zero_apply (TauCeti.flowOfLipschitz f hv) y₀,
      fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hv y₀ t⟩, ?_⟩
  rintro η ⟨h0, hη⟩; ext t; rw [TauCeti.eq_flowOfLipschitz hv hη t, h0]
/-- Contractive (dissipative) and bounded-derivative ODE right-hand side predicate (`eq:ivp`). -/
def IsContractiveBoundedDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → H) (f' : H → H →L[ℝ] H) (L : ℝ) : Prop :=
  (∀ u v : H, inner ℝ (f u - f v) (u - v) ≤ 0) ∧
    0 < L ∧ (∀ y : H, HasFDerivAt f (f' y) y) ∧ (∀ y : H, ‖f' y‖ ≤ L)
lemma isContractiveBoundedDeriv_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → H) (f' : H → H →L[ℝ] H) (L : ℝ) :
    IsContractiveBoundedDeriv f f' L = ((∀ u v : H, inner ℝ (f u - f v) (u - v) ≤ 0) ∧
      0 < L ∧ (∀ y : H, HasFDerivAt f (f' y) y) ∧ (∀ y : H, ‖f' y‖ ≤ L)) := rfl
@[simp, grind =] lemma isContractiveBoundedDeriv_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → H} {f' : H → H →L[ℝ] H} {L : ℝ} :
    IsContractiveBoundedDeriv f f' L ↔
      (∀ u v : H, inner ℝ (f u - f v) (u - v) ≤ 0) ∧
        0 < L ∧ (∀ y : H, HasFDerivAt f (f' y) y) ∧ (∀ y : H, ‖f' y‖ ≤ L) := Iff.rfl
namespace IsContractiveBoundedDeriv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → H} {f' : H → H →L[ℝ] H} {L : ℝ}
/-- Lipschitz continuity implied by `IsContractiveBoundedDeriv`. -/
theorem lipschitz (h : IsContractiveBoundedDeriv f f' L) (u v : H) : ‖f u - f v‖ ≤ L * ‖u - v‖ :=
  lipschitz_of_hasFDerivAt_norm_le h.2.1.le h.2.2.1 h.2.2.2 u v
/-- At every point `y₀ : H`, `f' y₀` is a dissipative bounded linear operator. -/
theorem fderiv_dissipative (h : IsContractiveBoundedDeriv f f' L) (y₀ u : H) :
    inner ℝ (f' y₀ u) u ≤ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
  have hf₀ : HasFDerivAt f (f' y₀) (y₀ + (0 : ℝ) • u) := by simpa using h.2.2.1 y₀
  have hsl : Filter.Tendsto (slope (fun t : ℝ ↦ f (y₀ + t • u)) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (f' y₀ u)) := (hasDerivAt_iff_tendsto_slope.mp (hf₀.comp_hasDerivAt 0 hline)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  refine le_of_tendsto ((Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp
    hsl) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hslope : slope (fun s : ℝ ↦ f (y₀ + s • u)) 0 t = t⁻¹ • (f (y₀ + t • u) - f y₀) := by
    simp [slope_def_module]
  dsimp only [Function.comp_def, id_eq]; rw [hslope, real_inner_smul_left]
  have hd := h.1 (y₀ + t • u) y₀; rw [add_sub_cancel_left, real_inner_smul_right] at hd
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht))
    (nonpos_of_mul_nonpos_right hd ht)
/-- Forward-time ODE flow contraction `‖γ₁ t - γ₂ t‖ ≤ ‖γ₁ 0 - γ₂ 0‖` (`0 ≤ t`). -/
theorem flow_norm_sub_le (h : IsContractiveBoundedDeriv f f' L) {γ₁ γ₂ : ℝ → H}
    (hγ₁ : ∀ s : ℝ, HasDerivAt γ₁ (f (γ₁ s)) s) (hγ₂ : ∀ s : ℝ, HasDerivAt γ₂ (f (γ₂ s)) s)
    {t : ℝ} (ht : 0 ≤ t) : ‖γ₁ t - γ₂ t‖ ≤ ‖γ₁ 0 - γ₂ 0‖ := by
  let g : ℝ → ℝ := fun s ↦ ‖γ₁ s - γ₂ s‖ ^ 2
  have hg : ∀ s : ℝ, HasDerivAt g (2 * inner ℝ (f (γ₁ s) - f (γ₂ s)) (γ₁ s - γ₂ s)) s :=
    fun s ↦ by simpa [g, real_inner_comm] using ((hγ₁ s).sub (hγ₂ s)).norm_sq
  have hle : g t ≤ g 0 := image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ g 0)
    (B' := fun _ ↦ (0 : ℝ)) (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg s).hasDerivWithinAt) le_rfl continuousOn_const
    (fun s _ ↦ (hasDerivAt_const s (g 0)).hasDerivWithinAt)
    (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two (h.1 (γ₁ s) (γ₂ s))) ⟨ht, le_rfl⟩
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

end IsContractiveBoundedDeriv
/-- Linear scaling `y ↦ (-c) • y` with `0 ≤ c ≤ L` and `0 < L` satisfies
`IsContractiveBoundedDeriv`. -/
theorem isContractiveBoundedDeriv_negSmul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c L : ℝ} (hL : 0 < L) (hc0 : 0 ≤ c) (hcL : c ≤ L) :
    IsContractiveBoundedDeriv (fun y : H ↦ (-c) • y)
      (fun _ ↦ (-c) • ContinuousLinearMap.id ℝ H) L := by
  refine ⟨fun u v ↦ ?_, hL, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc0) (sq_nonneg _)
  · exact (((-c) • ContinuousLinearMap.id ℝ H).hasFDerivAt).congr_fderiv rfl
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_right hc0 ContinuousLinearMap.norm_id_le).trans hcL
/-- Nonlinear non-vacuity witness: `y ↦ -2 y - sin y` on `ℝ` satisfies
`IsContractiveBoundedDeriv` with `L = 3`. -/
theorem isContractiveBoundedDeriv_realNegSin :
    IsContractiveBoundedDeriv (fun y : ℝ ↦ -2 * y - Real.sin y)
      (fun y : ℝ ↦ (-2 - Real.cos y) • ContinuousLinearMap.id ℝ ℝ) 3 := by
  refine ⟨fun u v ↦ ?_, by norm_num, fun y ↦ ?_, fun y ↦ ?_⟩
  · simp only [RCLike.inner_apply, conj_trivial]
    have hsin : |Real.sin u - Real.sin v| ≤ |u - v| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul u v
    have hmul : |(Real.sin u - Real.sin v) * (u - v)| ≤ (u - v) ^ 2 := by
      rw [abs_mul, ← sq_abs]; exact (mul_le_mul_of_nonneg_right hsin (abs_nonneg _)).trans_eq
        (sq _).symm
    have hlow := neg_abs_le ((Real.sin u - Real.sin v) * (u - v))
    have hdiff : (u - v) * (-2 * u - Real.sin u - (-2 * v - Real.sin v)) =
        -2 * (u - v) ^ 2 - (Real.sin u - Real.sin v) * (u - v) := by ring
    rw [hdiff]; linarith [sq_nonneg (u - v)]
  · exact (((hasDerivAt_id y).const_mul (-2) |>.sub
      (Real.hasDerivAt_sin y)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [smul_eq_mul, mul_comm])
  · rw [norm_smul, Real.norm_eq_abs]; have h2 : |(-2 : ℝ)| = 2 := by norm_num
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      ((abs_sub (-2 : ℝ) (Real.cos y)).trans (by linarith [Real.abs_cos_le_one y, h2]))
/-- Separation witness: the expansive identity map `id` on a nontrivial Hilbert space does not
satisfy `IsContractiveBoundedDeriv`. -/
theorem not_isContractiveBoundedDeriv_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] (L : ℝ) :
    ¬ IsContractiveBoundedDeriv (id : H → H) (fun _ ↦ ContinuousLinearMap.id ℝ H) L := by
  intro h; obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hd := h.1 u 0; simp only [id_eq, sub_zero, real_inner_self_eq_norm_sq] at hd
  exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))))

end IVPAndLipschitzBridge

/-! ### Section 2.1 (`eq:mp`): Mixed-Precision DIRK Error & Dominance Threshold -/

section MixedPrecisionErrorAndDominance

section MPError
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f fPert : E → E} {f' : E → E →L[ℝ] E} {L Lp θ θp ε dt T_end : ℝ} {n : ℕ}
  (hL : 0 ≤ L) (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y) (hf_bound : ∀ y : E, ‖f' y‖ ≤ L)
  (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
  (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
  (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hdt_pos : 0 < dt) (hnT : (n : ℝ) * dt ≤ T_end)
include hpert hε hdt_pos hnT
/-- Global `O(ε * dt)` error bound for uncorrected mixed-precision DIRK (`eq:mp`). -/
theorem norm_mpDirkStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsDiagonallyImplicit) (hdt : |dt| * T.rowSumNorm * L ≤ θ)
    (hdtp : ∀ i : Fin s, |dt * T.matrix i i| * Lp ≤ θp) (y₀ : E) :
    ‖(T.mpDirkStep (h := dt) f hfPert hLp hθp hdtp)^[n] y₀ -
        (T.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL hθ
          hdt)^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L *
        gronwallEnvelope (T.weightNorm * L / (1 - θ)) T_end) * ε * dt :=
  T.norm_mpDirkStep_iterate_sub_rkStep_iterate_le hT
    (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL hfPert hLp hpert hε hθ hdt
    hθp hdtp hdt_pos hnT y₀
/-- Global `O(ε * dt)` error bound for uncorrected mixed-precision SDIRK2. -/
theorem sdirk2Tableau_mpDirk_global_error_le (hdt : |dt| * sdirk2Diag * L ≤ θ)
    (hdtp : |dt * sdirk2Diag| * Lp ≤ θp) (y₀ : E) :
    ‖(sdirk2Tableau.mpDirkStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk2Tableau_matrix_apply] using hdtp))^[n] y₀ -
        (sdirk2Tableau.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
          hθ (by simpa [sdirk2Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * sdirk2Diag * L * gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt := by
  simpa [sdirk2Tableau_weightNorm, sdirk2Tableau_rowSumNorm] using
    norm_mpDirkStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt hL hf_deriv hf_bound hfPert hLp
      hpert hε hθ hθp hdt_pos hnT sdirk2Tableau_isDiagonallyImplicit
      (by simpa [sdirk2Tableau_rowSumNorm] using hdt)
      (fun i ↦ by simpa [sdirk2Tableau_matrix_apply] using hdtp) y₀
/-- Global `O(ε * dt)` error bound for uncorrected mixed-precision SDIRK3. -/
theorem sdirk3Tableau_mpDirk_global_error_le (hdt : |dt| * (3 * sdirk3Diag - 1) * L ≤ θ)
    (hdtp : |dt * sdirk3Diag| * Lp ≤ θp) (y₀ : E) :
    ‖(sdirk3Tableau.mpDirkStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk3Tableau_diag] using hdtp))^[n] y₀ -
        (sdirk3Tableau.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
          hθ (by simpa [sdirk3Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * (3 * sdirk3Diag - 1) * L * gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt := by
  simpa [sdirk3Tableau_weightNorm, sdirk3Tableau_rowSumNorm] using
    norm_mpDirkStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt hL hf_deriv hf_bound hfPert hLp
      hpert hε hθ hθp hdt_pos hnT sdirk3Tableau_isDiagonallyImplicit
      (by simpa [sdirk3Tableau_rowSumNorm] using hdt)
      (fun i ↦ by simpa [sdirk3Tableau_diag] using hdtp) y₀
/-- Global `O(ε * dt)` error bound for uncorrected mixed-precision SDIRK4. -/
theorem sdirk4Tableau_mpDirk_global_error_le (hdt : |dt| * ((5 + 7 * sdirk4Alpha) / 2) * L ≤ θ)
    (hdtp : |dt * sdirk4Diag| * Lp ≤ θp) (y₀ : E) :
    ‖(sdirk4Tableau.mpDirkStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp))^[n] y₀ -
        (sdirk4Tableau.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
          hθ (by simpa [sdirk4Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) * L *
        gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt := by
  simpa [sdirk4Tableau_weightNorm, sdirk4Tableau_rowSumNorm] using
    norm_mpDirkStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt hL hf_deriv hf_bound hfPert hLp
      hpert hε hθ hθp hdt_pos hnT sdirk4Tableau_isDiagonallyImplicit
      (by simpa [sdirk4Tableau_rowSumNorm] using hdt)
      (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp) y₀

end MPError
/-- Explicit threshold for perturbation dominance: `C_rk * dt ^ p ≤ C_mp * ε * dt`. -/
theorem perturbation_dominates_scheme_error_of_le {C_rk C_mp ε dt : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (hCrk : 0 ≤ C_rk) (hdt_pos : 0 < dt) (hdt_one : dt ≤ 1)
    (hdom : C_rk * dt ≤ C_mp * ε) : C_rk * dt ^ p ≤ C_mp * ε * dt := by
  have hpow : dt ^ (p - 1) ≤ dt :=
    (pow_le_pow_of_le_one hdt_pos.le hdt_one (by omega)).trans_eq (pow_one dt)
  calc C_rk * dt ^ p = C_rk * dt ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
    _ = C_rk * dt ^ (p - 1) * dt := by rw [pow_succ]; ring
    _ ≤ C_mp * ε * dt :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hpow hCrk).trans hdom) hdt_pos.le
/-- Existence of a small-step threshold `dt₀ > 0` below which the perturbation error `C_mp * ε * dt`
dominates the scheme truncation error `C_rk * dt ^ p`. -/
theorem exists_dt_perturbation_dominates_scheme_error {C_rk C_mp ε : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (hCrk : 0 ≤ C_rk) (hCmp : 0 < C_mp) (hε : 0 < ε) :
    ∃ dt₀ : ℝ, 0 < dt₀ ∧ ∀ dt ∈ Set.Ioc 0 dt₀,
      C_rk * dt ^ p ≤ C_mp * ε * dt ∧ C_rk * dt ^ p + C_mp * ε * dt ≤ 2 * (C_mp * ε * dt) := by
  refine ⟨min 1 (C_mp * ε / (C_rk + 1)), lt_min zero_lt_one (by positivity), fun dt hdt ↦ ?_⟩
  have h1 : (C_rk + 1) * dt ≤ C_mp * ε :=
    (le_div_iff₀' (by positivity)).mp (hdt.2.trans (min_le_right _ _))
  have h1' : C_rk * dt + dt ≤ C_mp * ε := by
    linarith [show (C_rk + 1) * dt = C_rk * dt + dt by ring]
  have hdom : C_rk * dt ≤ C_mp * ε := by linarith [hdt.1]
  have hle := perturbation_dominates_scheme_error_of_le hp hCrk hdt.1
    (hdt.2.trans (min_le_left _ _)) hdom
  exact ⟨hle, by linarith⟩
/-- Global `O(dt^2)` convergence of `sdirk2Tableau.rkStep` to `TauCeti.flowOfLipschitz` on
`[0, T_end]` for any `C^3` Banach-space vector field `f` with `‖f' y‖ ≤ L`, whenever
`h₀ * sdirk2Diag * L ≤ θ < 1`. -/
theorem sdirk2Tableau_rkStep_iterate_sub_flowOfLipschitz_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {f' : E → E →L[ℝ] E} {L : ℝ}
    (hL : 0 ≤ L) (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y)
    (hf_bound : ∀ y : E, ‖f' y‖ ≤ L) (hf_cd : ContDiff ℝ 3 f)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (h₀ T_end : ℝ)
    (hh₀ : h₀ * sdirk2Diag * L ≤ θ) (y₀ : E) :
    ∃ C_rk ≥ 0, ∀ {dt : ℝ}, dt ∈ Set.Ioc 0 h₀ →
      ∀ (hdt : |dt| * sdirk2Diag * L ≤ θ) {n : ℕ}, (n : ℝ) * dt ≤ T_end →
        let hv := lipschitzWith_of_hasFDerivAt_norm_le hL hf_deriv hf_bound
        let hf_lip := lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound
        ‖(sdirk2Tableau.rkStep (h := dt) hf_lip hL hθ
            (by simpa [sdirk2Tableau_rowSumNorm] using hdt))^[n] y₀ -
          TauCeti.flowOfLipschitz f hv (n * dt) y₀‖ ≤ C_rk * dt ^ 2 := by
  classical
  let hv := lipschitzWith_of_hasFDerivAt_norm_le hL hf_deriv hf_bound
  let hf_lip := lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound
  have hflow_cd : ContDiff ℝ 3 (Function.uncurry (TauCeti.flowOfLipschitz f hv)) :=
    TauCeti.contDiff_flowOfLipschitz 2 f hv (by exact_mod_cast hf_cd)
  have horb_cd : ContDiff ℝ 3 (fun s ↦ TauCeti.flowOfLipschitz f hv s y₀) :=
    hflow_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T_end)).exists_bound_of_continuousOn
    (horb_cd.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T_end)).exists_bound_of_continuousOn
    (horb_cd.continuous_iteratedDeriv 3 (by norm_num)).continuousOn
  let M₂' : ℝ := max M₂ 0; let M₃' : ℝ := max M₃ 0; let Λ : ℝ := L / (1 - θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hΛ : 0 ≤ Λ := div_nonneg hL h1θ.le
  let C_loc : ℝ := L * M₂' / (8 * (1 - θ)) + M₃' / 24
  have hC_loc : 0 ≤ C_loc := by
    have hM₂' : 0 ≤ M₂' := le_max_right _ _
    have hM₃' : 0 ≤ M₃' := le_max_right _ _
    dsimp only [C_loc]; positivity
  refine ⟨C_loc * gronwallEnvelope Λ (max T_end 0),
    mul_nonneg hC_loc (gronwallEnvelope_nonneg hΛ (le_max_right _ _)), ?_⟩
  intro dt hdt_mem hdt n hnT
  have hT_nn : 0 ≤ T_end := (mul_nonneg (Nat.cast_nonneg n) hdt_mem.1.le).trans hnT
  let Φ : ℝ → E → E := fun τ w ↦
    if hτ : |τ| * sdirk2Tableau.rowSumNorm * L ≤ θ then
      sdirk2Tableau.rkStep (h := τ) hf_lip hL hθ hτ w
    else w
  have hΦ_lip : HasLipschitzIncrement Φ h₀ Λ := by
    intro τ hτ_mem u v
    have hτ_contr : |τ| * sdirk2Tableau.rowSumNorm * L ≤ θ := by
      rw [abs_of_pos hτ_mem.1, sdirk2Tableau_rowSumNorm]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hτ_mem.2 sdirk2Diag_pos.le) hL).trans hh₀
    have hinc : ∀ w : E, oneStepIncrement Φ τ w =
        sdirk2Tableau.rkIncrement (h := τ) hf_lip hL hθ hτ_contr w := fun w ↦ by
      rw [oneStepIncrement_of_ne_zero _ hτ_mem.1.ne']
      simp only [Φ, dite_eq_left hτ_contr]
      rw [ButcherTableau.rkStep_eq_add_smul_rkIncrement, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hτ_mem.1.ne', one_smul]
    rw [hinc u, hinc v]
    simpa [Λ, sdirk2Tableau_weightNorm] using
      sdirk2Tableau.norm_rkIncrement_sub_le hf_lip hL hθ hτ_contr u v
  have hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T_end - τ),
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz f hv) τ
        (TauCeti.flowOfLipschitz f hv t y₀)‖ ≤ C_loc * τ ^ (2 + 1) := by
    intro τ hτ_mem t ht
    have hτ_contr : |τ| * sdirk2Tableau.rowSumNorm * L ≤ θ := by
      rw [abs_of_pos hτ_mem.1, sdirk2Tableau_rowSumNorm]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hτ_mem.2 sdirk2Diag_pos.le) hL).trans hh₀
    have hτ_half : τ / 2 * L ≤ θ := by
      have h := hτ_contr
      rw [abs_of_pos hτ_mem.1, sdirk2Tableau_rowSumNorm, sdirk2Diag_def] at h
      linarith
    let z : ℝ → E := fun s ↦
      TauCeti.flowOfLipschitz f hv s (TauCeti.flowOfLipschitz f hv t y₀)
    have hz_eq : z = fun s ↦ TauCeti.flowOfLipschitz f hv (s + t) y₀ := by
      ext s; dsimp only [z]; rw [Flow.map_add]
    have hz_cd : ContDiff ℝ 3 z := by
      rw [hz_eq]; exact horb_cd.comp (contDiff_id.add contDiff_const)
    have hz_ode : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt z (f (z s)) (Set.Icc 0 τ) s := fun s _ ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hv (TauCeti.flowOfLipschitz f hv t y₀) s).hasDerivWithinAt
    have hiter_eq : ∀ (k : ℕ), (k : WithTop ℕ∞) ≤ 3 → ∀ s ∈ Set.Icc 0 τ,
        iteratedDerivWithin k z (Set.Icc 0 τ) s =
          iteratedDeriv k (fun u ↦ TauCeti.flowOfLipschitz f hv u y₀) (s + t) :=
      fun k hk s hs ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ_mem.1)
          (hz_cd.contDiffAt.of_le hk) hs, hz_eq]
        exact congrFun
          (iteratedDeriv_comp_add_const k (fun u ↦ TauCeti.flowOfLipschitz f hv u y₀) t) s
    have hz0 : z 0 = TauCeti.flowOfLipschitz f hv t y₀ := by
      dsimp only [z]; rw [Flow.map_zero_apply]
    have hmid := norm_implicitMidpoint_stages_local_error_le (M₂ := M₂') (M₃ := M₃')
      hτ_mem.1 hL hf_lip hτ_half hθ.2 hz_cd.contDiffOn hz_ode
      (fun s hs ↦ by
        rw [hiter_eq 2 (by norm_num) s hs]
        exact (hM₂ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩).trans
          (le_max_left M₂ 0))
      (fun s hs ↦ by
        rw [hiter_eq 3 (by norm_num) s hs]
        exact (hM₃ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩).trans
          (le_max_left M₃ 0))
    have hstep_eq : Φ τ (z 0) =
        z 0 + τ • f (implicitMidpointTableau.stages hf_lip hL hθ
          (by rw [abs_of_pos hτ_mem.1, implicitMidpointTableau_rowSumNorm]; linarith) (z 0) 0) := by
      simp only [Φ, dite_eq_left hτ_contr, ButcherTableau.rkStep_apply, Fin.sum_univ_one,
        sdirk2Tableau_weights_apply, one_smul]
      rfl
    rw [localTruncationDefect_apply]
    nth_rw 1 [← hz0]
    rw [hstep_eq]
    exact hmid.2
  have hgron := norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope hv y₀ y₀
    hΦ_lip hΛ hC_loc hloc hdt_mem hnT
  have hdt_contr : |dt| * sdirk2Tableau.rowSumNorm * L ≤ θ := by
    simpa [sdirk2Tableau_rowSumNorm] using hdt
  have hΦ_eq : Φ dt = sdirk2Tableau.rkStep (h := dt) hf_lip hL hθ hdt_contr := by
    ext w; simp only [Φ, dite_eq_left hdt_contr]
  rw [hΦ_eq, sub_self, norm_zero, mul_zero, zero_add] at hgron
  have henv : gronwallEnvelope Λ (n * dt) ≤ gronwallEnvelope Λ (max T_end 0) := by
    rw [max_eq_left hT_nn]
    rcases hΛ.eq_or_lt with hΛ0 | hΛ_pos
    · simp [← hΛ0, hnT]
    · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hΛ)) 1) hΛ
  exact hgron.trans (by
    rw [mul_assoc, mul_comm (dt ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left henv hC_loc) (sq_nonneg dt))

/-- Total global error dominance regime (`eq:mp`) for `sdirk2Tableau`: for a `C^3` Banach-space
vector field `f` with `0 < L`, `‖f' y‖ ≤ L`, `Lp`-Lipschitz perturbation `fPert` with
`‖fPert y - f y‖ ≤ ε` (`0 < ε`), and `0 < T_end`, there exist `C_rk ≥ 0`, `C_mp > 0`, and a
threshold `dt₀ > 0` such that for every `dt ∈ (0, dt₀]` and every `n : ℕ` with `n * dt ≤ T_end`,
the total error between `sdirk2Tableau.mpDirkStep` and `TauCeti.flowOfLipschitz` satisfies
`‖y_mp - y_ex‖ ≤ C_rk * dt ^ 2 + C_mp * ε * dt ≤ 2 * (C_mp * ε * dt)`. -/
theorem mpDirk_total_error_dominated_by_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f fPert : E → E} {f' : E → E →L[ℝ] E} {L Lp ε T_end : ℝ}
    (hL : 0 < L) (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y)
    (hf_bound : ∀ y : E, ‖f' y‖ ≤ L) (hf_cd : ContDiff ℝ 3 f)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (hε : 0 < ε) (hT : 0 < T_end) (y₀ : E) :
    ∃ C_rk ≥ 0, ∃ C_mp > 0, ∃ dt₀ > 0,
      ∃ hdtp : (∀ dt ∈ Set.Ioc 0 dt₀, |dt * sdirk2Diag| * Lp ≤ (1 / 2 : ℝ)),
      ∀ {dt : ℝ} (hdt_mem : dt ∈ Set.Ioc 0 dt₀) {n : ℕ}, (n : ℝ) * dt ≤ T_end →
        let hv := lipschitzWith_of_hasFDerivAt_norm_le hL.le hf_deriv hf_bound
        let θp_Ico : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
        let y_mp := (sdirk2Tableau.mpDirkStep (h := dt) f hfPert hLp θp_Ico
          (fun i ↦ by simpa [sdirk2Tableau_matrix_apply] using hdtp dt hdt_mem))^[n] y₀
        let y_ex := TauCeti.flowOfLipschitz f hv (n * dt) y₀
        ‖y_mp - y_ex‖ ≤ C_rk * dt ^ 2 + C_mp * ε * dt ∧
          C_rk * dt ^ 2 ≤ C_mp * ε * dt ∧
          ‖y_mp - y_ex‖ ≤ 2 * (C_mp * ε * dt) := by
  have hθ_Ico : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let h₀ : ℝ := (1 / 2 : ℝ) / (sdirk2Diag * L)
  have hh₀_pos : 0 < h₀ := div_pos (by norm_num) (mul_pos sdirk2Diag_pos hL)
  have hh₀ : h₀ * sdirk2Diag * L ≤ (1 / 2 : ℝ) := by
    have hden : sdirk2Diag * L ≠ 0 := (mul_pos sdirk2Diag_pos hL).ne'
    dsimp only [h₀]; rw [mul_assoc, div_mul_cancel₀ _ hden]
  obtain ⟨C_rk, hCrk, hconv⟩ := sdirk2Tableau_rkStep_iterate_sub_flowOfLipschitz_le
    hL.le hf_deriv hf_bound hf_cd hθ_Ico h₀ T_end hh₀ y₀
  let C_mp : ℝ := (1 - (1 / 2 : ℝ))⁻¹ * sdirk2Diag * L *
    gronwallEnvelope (L / (1 - (1 / 2 : ℝ))) T_end
  have hEnv_pos : 0 < gronwallEnvelope (L / (1 - (1 / 2 : ℝ))) T_end :=
    hT.trans_le (le_gronwallEnvelope (div_nonneg hL.le (by norm_num)) T_end)
  have hCmp : 0 < C_mp := by
    have hd := sdirk2Diag_pos
    dsimp only [C_mp]; positivity
  obtain ⟨dt₁, hdt₁, hdom⟩ := exists_dt_perturbation_dominates_scheme_error
    (p := 2) (by norm_num) hCrk hCmp hε
  let h₀p : ℝ := (1 / 2 : ℝ) / (sdirk2Diag * (Lp + 1))
  have hh₀p_pos : 0 < h₀p := div_pos (by norm_num) (mul_pos sdirk2Diag_pos (by linarith))
  let dt₀ : ℝ := min (min h₀ h₀p) dt₁
  have hdt₀_pos : 0 < dt₀ := lt_min (lt_min hh₀_pos hh₀p_pos) hdt₁
  have hdtp_all : ∀ dt ∈ Set.Ioc 0 dt₀, |dt * sdirk2Diag| * Lp ≤ (1 / 2 : ℝ) := by
    intro dt hdt_mem
    have hdt_le : dt ≤ h₀p := hdt_mem.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_of_pos (mul_pos hdt_mem.1 sdirk2Diag_pos)]
    have hmul : dt * sdirk2Diag * Lp ≤ h₀p * sdirk2Diag * (Lp + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdt_le sdirk2Diag_pos.le)
        (by linarith) hLp (mul_nonneg hh₀p_pos.le sdirk2Diag_pos.le)
    have hden : sdirk2Diag * (Lp + 1) ≠ 0 := (mul_pos sdirk2Diag_pos (by linarith)).ne'
    exact hmul.trans_eq (by dsimp only [h₀p]; rw [mul_assoc, div_mul_cancel₀ _ hden])
  refine ⟨C_rk, hCrk, C_mp, hCmp, dt₀, hdt₀_pos, hdtp_all, fun {dt} hdt_mem {n} hnT ↦ ?_⟩
  have hdt_h0 : dt ∈ Set.Ioc 0 h₀ :=
    ⟨hdt_mem.1, hdt_mem.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hdt_dt1 : dt ∈ Set.Ioc 0 dt₁ := ⟨hdt_mem.1, hdt_mem.2.trans (min_le_right _ _)⟩
  have hdt_contr : |dt| * sdirk2Diag * L ≤ (1 / 2 : ℝ) := by
    rw [abs_of_pos hdt_mem.1]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdt_h0.2 sdirk2Diag_pos.le) hL.le).trans hh₀
  have hmp_bd := sdirk2Tableau_mpDirk_global_error_le hL.le hf_deriv hf_bound hfPert hLp hpert
    hε.le hθ_Ico hθ_Ico hdt_mem.1 hnT hdt_contr (hdtp_all dt hdt_mem) y₀
  have hrk_bd := hconv hdt_h0 hdt_contr hnT
  have hdom_dt := hdom dt hdt_dt1
  have htri := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hmp_bd hrk_bd)
  refine ⟨htri.trans_eq (add_comm _ _), hdom_dt.1, (htri.trans_eq (add_comm _ _)).trans hdom_dt.2⟩

/-- Instantiation of mixed-precision SDIRK2 error dominance for any IEEE-standard precision
pairing `P` (`P.IsIEEEStandard`, such as `pairDoubleHalf` or `pairQuadHalf`) with perturbation
bounded by `P.reducedMachineEps`. -/
theorem sdirk2Tableau_mpDirk_error_dominated_of_pairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : PrecisionPairing} (hP : P.IsIEEEStandard)
    {f fPert : E → E} {f' : E → E →L[ℝ] E} {L Lp T_end : ℝ}
    (hL : 0 < L) (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y)
    (hf_bound : ∀ y : E, ‖f' y‖ ≤ L) (hf_cd : ContDiff ℝ 3 f)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ P.reducedMachineEps) (hT : 0 < T_end) (y₀ : E) :
    P.fullMachineEps ≤ P.reducedMachineEps ∧ P.reducedMachineEps ≤ fp16MachineEps ∧
      ∃ C_rk ≥ 0, ∃ C_mp > 0, ∃ dt₀ > 0,
        ∃ hdtp : (∀ dt ∈ Set.Ioc 0 dt₀, |dt * sdirk2Diag| * Lp ≤ (1 / 2 : ℝ)),
        ∀ {dt : ℝ} (hdt_mem : dt ∈ Set.Ioc 0 dt₀) {n : ℕ}, (n : ℝ) * dt ≤ T_end →
          let hv := lipschitzWith_of_hasFDerivAt_norm_le hL.le hf_deriv hf_bound
          let θp_Ico : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          let y_mp := (sdirk2Tableau.mpDirkStep (h := dt) f hfPert hLp θp_Ico
            (fun i ↦ by simpa [sdirk2Tableau_matrix_apply] using hdtp dt hdt_mem))^[n] y₀
          let y_ex := TauCeti.flowOfLipschitz f hv (n * dt) y₀
          ‖y_mp - y_ex‖ ≤ C_rk * dt ^ 2 + C_mp * P.reducedMachineEps * dt ∧
            ‖y_mp - y_ex‖ ≤ 2 * (C_mp * P.reducedMachineEps * dt) := by
  have h11 : fp16Precision ≤ P.reducedSignificandBits := by
    rw [PrecisionPairing.reducedSignificandBits_def, fp16Precision_def]
    exact eleven_le_precisionSignificandBits_of_mem hP.2.1
  have hle_fp16 : P.reducedMachineEps ≤ fp16MachineEps := by
    rw [PrecisionPairing.reducedMachineEps_def, fp16MachineEps_def]
    exact machineEps_strictAnti.antitone h11
  obtain ⟨C_rk, hCrk, C_mp, hCmp, dt₀, hdt₀, hdtp, hdom⟩ :=
    mpDirk_total_error_dominated_by_perturbation hL hf_deriv hf_bound hf_cd hfPert hLp hpert
      P.reducedMachineEps_pos hT y₀
  exact ⟨hP.fullMachineEps_le_reducedMachineEps, hle_fp16, C_rk, hCrk, C_mp, hCmp, dt₀, hdt₀,
    hdtp, fun {dt} hdt_mem {n} hnT ↦ ⟨(hdom hdt_mem hnT).1, (hdom hdt_mem hnT).2.2⟩⟩

end MixedPrecisionErrorAndDominance

/-! ### Section 2.2 (`eq:exp-fp`): Explicit Corrections and Stability Barrier -/

section ExplicitCorrectionsSection

section ExplicitMultiStage
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f fPert : E → E} {f' : E → E →L[ℝ] E} {L Lp θ θp ε dt T_end : ℝ} {n : ℕ}
  (hL : 0 ≤ L) (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y) (hf_bound : ∀ y : E, ‖f' y‖ ≤ L)
  (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
  (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
  (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hdt_pos : 0 < dt) (hnT : (n : ℝ) * dt ≤ T_end)
include hpert hε hdt_pos hnT
/-- Global `O(ε * dt ^ (k + 1))` error mitigation for `k`-times explicitly corrected DIRK. -/
theorem norm_mpDirkExplicitCorrStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt {s : ℕ}
    {T : ButcherTableau s} (hT : T.IsDiagonallyImplicit) {k : ℕ}
    (hdt : |dt| * T.rowSumNorm * L ≤ θ)
    (hdtp : ∀ i : Fin s, |dt * T.matrix i i| * Lp ≤ θp) (y₀ : E) :
    ‖(T.mpDirkExplicitCorrStep (h := dt) f hfPert hLp hθp hdtp k)^[n] y₀ -
        (T.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL hθ
          hdt)^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (T.rowSumNorm * L) ^ k *
        (1 + (1 - θ)⁻¹ * θ) ^ (s - 1) *
        gronwallEnvelope (T.weightNorm * L / (1 - θ)) T_end) * ε * dt ^ (k + 1) :=
  T.norm_mpDirkExplicitCorrStep_iterate_sub_rkStep_iterate_le hT
    (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL hfPert hLp hpert hε hθ hdt
    hθp hdtp hdt_pos hnT y₀
/-- Global `O(ε * dt^2)` error mitigation for SDIRK2 with `1` explicit correction. -/
theorem sdirk2Tableau_explicitCorr_global_error_le (hdt : |dt| * sdirk2Diag * L ≤ θ)
    (hdtp : |dt * sdirk2Diag| * Lp ≤ θp) (y₀ : E) :
    ‖(sdirk2Tableau.mpDirkExplicitCorrStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk2Tableau_matrix_apply] using hdtp)
          (explicitCorrectionCount 2))^[n] y₀ -
        (sdirk2Tableau.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
          hθ (by simpa [sdirk2Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * sdirk2Diag ^ 2 * L ^ 2 * gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt ^ 2 := by
  have hbd := norm_mpDirkExplicitCorrStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt
    (k := explicitCorrectionCount 2) hL hf_deriv hf_bound hfPert hLp hpert hε hθ hθp hdt_pos hnT
    sdirk2Tableau_isDiagonallyImplicit (by simpa [sdirk2Tableau_rowSumNorm] using hdt)
    (fun i ↦ by simpa [sdirk2Tableau_matrix_apply] using hdtp) y₀
  rw [explicitCorrectionCount_two] at hbd; refine hbd.trans_eq ?_
  rw [sdirk2Tableau_weightNorm, sdirk2Tableau_rowSumNorm]
  simp only [Nat.sub_self, pow_zero, mul_one, one_mul, pow_one]; ring
/-- Global `O(ε * dt^3)` error mitigation for SDIRK3 with `2` explicit corrections. -/
theorem sdirk3Tableau_explicitCorr_global_error_le (hdt : |dt| * (3 * sdirk3Diag - 1) * L ≤ θ)
    (hdtp : |dt * sdirk3Diag| * Lp ≤ θp) (y₀ : E) :
    ‖(sdirk3Tableau.mpDirkExplicitCorrStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk3Tableau_diag] using hdtp)
          (explicitCorrectionCount 3))^[n] y₀ -
        (sdirk3Tableau.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
          hθ (by simpa [sdirk3Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * (3 * sdirk3Diag - 1) ^ 3 * L ^ 3 * (1 + (1 - θ)⁻¹ * θ) *
        gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt ^ 3 := by
  have hbd := norm_mpDirkExplicitCorrStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt
    (k := explicitCorrectionCount 3) hL hf_deriv hf_bound hfPert hLp hpert hε hθ hθp hdt_pos hnT
    sdirk3Tableau_isDiagonallyImplicit (by simpa [sdirk3Tableau_rowSumNorm] using hdt)
    (fun i ↦ by simpa [sdirk3Tableau_diag] using hdtp) y₀
  rw [explicitCorrectionCount_three] at hbd; refine hbd.trans_eq ?_
  rw [sdirk3Tableau_weightNorm, sdirk3Tableau_rowSumNorm]
  simp only [Nat.reduceSub, pow_one, one_mul]; ring
/-- Global `O(ε * dt^4)` error mitigation for SDIRK4 with `3` explicit corrections. -/
theorem sdirk4Tableau_explicitCorr_global_error_le
    (hdt : |dt| * ((5 + 7 * sdirk4Alpha) / 2) * L ≤ θ)
    (hdtp : |dt * sdirk4Diag| * Lp ≤ θp) (y₀ : E) :
    ‖(sdirk4Tableau.mpDirkExplicitCorrStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp)
          (explicitCorrectionCount 4))^[n] y₀ -
        (sdirk4Tableau.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
          hθ (by simpa [sdirk4Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) ^ 4 * L ^ 4 * (1 + (1 - θ)⁻¹ * θ) ^ 2 *
        gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt ^ 4 := by
  have hbd := norm_mpDirkExplicitCorrStep_iterate_sub_rkStep_iterate_le_of_hasFDerivAt
    (k := explicitCorrectionCount 4) hL hf_deriv hf_bound hfPert hLp hpert hε hθ hθp hdt_pos hnT
    sdirk4Tableau_isDiagonallyImplicit (by simpa [sdirk4Tableau_rowSumNorm] using hdt)
    (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp) y₀
  rw [explicitCorrectionCount_four] at hbd; refine hbd.trans_eq ?_
  rw [sdirk4Tableau_weightNorm, sdirk4Tableau_rowSumNorm]
  simp only [Nat.reduceSub, one_mul]; ring

end ExplicitMultiStage
/-- Quantitative geometric convergence rate `(α * dt * L) ^ k` of explicit fixed-point
corrections (`eq:exp-fp`). -/
theorem norm_explicitCorrIter_sub_le_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {f' : E → E →L[ℝ] E} {L α dt : ℝ} (hL : 0 ≤ L)
    (hα : 0 ≤ α) (hdt : 0 ≤ dt) (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y)
    (hf_bound : ∀ y : E, ‖f' y‖ ≤ L) {yExp y₀ yStar : E}
    (hyStar : yStar = yExp + (α * dt) • f yStar) (k : ℕ) :
    ‖ButcherTableau.explicitCorrIter f dt α yExp y₀ k - yStar‖ ≤
      (α * dt * L) ^ k * ‖y₀ - yStar‖ :=
  ButcherTableau.norm_explicitCorrIter_sub_le
    (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
    (by rw [abs_of_nonneg (mul_nonneg hα hdt)]) hyStar k
/-- Single-stage explicit fixed-point convergence (`eq:exp-fp`) when `α * dt * L < 1`. -/
theorem tendsto_explicitCorrIter_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {f' : E → E →L[ℝ] E} {L α dt : ℝ}
    (hL : 0 ≤ L) (hα : 0 ≤ α) (hdt : 0 ≤ dt) (hlt : α * dt * L < 1)
    (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y) (hf_bound : ∀ y : E, ‖f' y‖ ≤ L)
    (yExp y₀ : E) :
    ∃! yStar : E, yStar = yExp + (α * dt) • f yStar ∧
      Filter.Tendsto (fun k ↦ ButcherTableau.explicitCorrIter f dt α yExp y₀ k)
        Filter.atTop (nhds yStar) := by
  have hf := lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound
  have hq : |dt * α| * L ≤ α * dt * L := by
    rw [mul_comm dt α, abs_of_nonneg (mul_nonneg hα hdt)]
  have hc := ButcherTableau.contractingWith_explicitCorrStep hf hL hlt hq yExp
  let yStar := hc.fixedPoint (ButcherTableau.explicitCorrStep f dt α yExp)
  have hyStar : yStar = yExp + (α * dt) • f yStar := by
    have hfp := hc.fixedPoint_isFixedPt
    change ButcherTableau.explicitCorrStep f dt α yExp yStar = yStar at hfp
    rw [ButcherTableau.explicitCorrStep_apply] at hfp; exact hfp.symm
  refine ⟨yStar, ⟨hyStar, ButcherTableau.tendsto_explicitCorrIter hf hL
    (by rw [abs_of_nonneg (mul_nonneg hα hdt)]) hlt hyStar⟩, fun z ⟨hz, _⟩ ↦
    hc.fixedPoint_unique (by simpa [Function.IsFixedPt] using hz.symm)⟩
/-- Dissipative explicit-correction stability barrier when `1 ≤ α * dt * L` (`0 < L`). -/
theorem not_tendsto_explicitCorrIter_of_contractive_ge_one {α dt L y₀ : ℝ}
    (hL : 0 < L) (hge : 1 ≤ α * dt * L) (hy₀ : y₀ ≠ 0) :
    IsContractiveBoundedDeriv (fun y : ℝ ↦ -L * y)
      (fun _ ↦ (-L) • ContinuousLinearMap.id ℝ ℝ) L ∧
      ¬ ∃ z : ℝ, Filter.Tendsto
        (fun k ↦ ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -L * y) dt α 0 y₀ k)
        Filter.atTop (nhds z) := by
  refine ⟨isContractiveBoundedDeriv_negSmul hL hL.le le_rfl, ?_⟩
  rcases hge.eq_or_lt with hcrit | hgt
  · exact ButcherTableau.not_tendsto_explicitCorrIter_of_eq_one hcrit.symm hy₀
  · exact ButcherTableau.not_tendsto_explicitCorrIter_of_one_lt hgt hy₀
private lemma explicitCorr_diverges_helper {α dt L : ℝ} (hgt : 1 < α * dt * L) :
    (∀ dt' L' y₀ : ℝ, 0 < L' → 1 ≤ α * dt' * L' → y₀ ≠ 0 →
      IsContractiveBoundedDeriv (fun y : ℝ ↦ -L' * y)
        (fun _ ↦ (-L') • ContinuousLinearMap.id ℝ ℝ) L' ∧
      ¬ ∃ z : ℝ, Filter.Tendsto
        (fun k ↦ ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -L' * y) dt' α 0 y₀ k)
        Filter.atTop (nhds z)) ∧
    Filter.Tendsto (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -L * y) dt α 0 1 k‖)
      Filter.atTop Filter.atTop :=
  ⟨fun _ _ _ hL' hge hy₀ ↦ not_tendsto_explicitCorrIter_of_contractive_ge_one hL' hge hy₀,
    ButcherTableau.tendsto_norm_explicitCorrIter_atTop_of_one_lt hgt one_ne_zero⟩
/-- Explicit-correction instability witness for `sdirk2Diag` (`1 / 2`) at `dt = 10⁻²`
(`L = 200` critical oscillation `(-1)^k` and `L = 250` blow-up). -/
theorem sdirk2Diag_explicitCorr_diverges_witness :
    (∀ dt L y₀ : ℝ, 0 < L → 1 ≤ sdirk2Diag * dt * L → y₀ ≠ 0 →
      IsContractiveBoundedDeriv (fun y : ℝ ↦ -L * y)
        (fun _ ↦ (-L) • ContinuousLinearMap.id ℝ ℝ) L ∧
      ¬ ∃ z : ℝ, Filter.Tendsto
        (fun k ↦ ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -L * y) dt sdirk2Diag 0 y₀ k)
        Filter.atTop (nhds z)) ∧
    ((10 : ℝ) ^ (-2 : ℤ) ∈ studyTimeSteps ∧
      (∀ k : ℕ, ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -200 * y)
          ((10 : ℝ) ^ (-2 : ℤ)) sdirk2Diag 0 1 k = (-1 : ℝ) ^ k) ∧
      Filter.Tendsto (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -250 * y)
          ((10 : ℝ) ^ (-2 : ℤ)) sdirk2Diag 0 1 k‖) Filter.atTop Filter.atTop) := by
  have h := explicitCorr_diverges_helper (α := sdirk2Diag) (dt := (10 : ℝ) ^ (-2 : ℤ)) (L := 250)
    (by rw [sdirk2Diag_def]; norm_num)
  exact ⟨h.1, by simp, fun k ↦ by
    simpa using ButcherTableau.explicitCorrIter_oscillation_eq_one
      (show sdirk2Diag * (10 : ℝ) ^ (-2 : ℤ) * 200 = 1 by rw [sdirk2Diag_def]; norm_num) 1 k, h.2⟩
/-- Explicit-correction instability witness for `sdirk3Diag` at `dt = 10⁻²` and `L = 200`. -/
theorem sdirk3Diag_explicitCorr_diverges_witness :
    (∀ dt L y₀ : ℝ, 0 < L → 1 ≤ sdirk3Diag * dt * L → y₀ ≠ 0 →
      IsContractiveBoundedDeriv (fun y : ℝ ↦ -L * y)
        (fun _ ↦ (-L) • ContinuousLinearMap.id ℝ ℝ) L ∧
      ¬ ∃ z : ℝ, Filter.Tendsto
        (fun k ↦ ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -L * y) dt sdirk3Diag 0 y₀ k)
        Filter.atTop (nhds z)) ∧
    ((10 : ℝ) ^ (-2 : ℤ) ∈ studyTimeSteps ∧
      Filter.Tendsto (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -200 * y)
          ((10 : ℝ) ^ (-2 : ℤ)) sdirk3Diag 0 1 k‖) Filter.atTop Filter.atTop) := by
  have h := explicitCorr_diverges_helper (α := sdirk3Diag) (dt := (10 : ℝ) ^ (-2 : ℤ)) (L := 200)
    (by have := sdirk3Diag_bounds.1; norm_num; linarith)
  exact ⟨h.1, by simp, h.2⟩
/-- Explicit-correction instability witness for `sdirk4Diag` at `dt = 10⁻²` and `L = 100`. -/
theorem sdirk4Diag_explicitCorr_diverges_witness :
    (∀ dt L y₀ : ℝ, 0 < L → 1 ≤ sdirk4Diag * dt * L → y₀ ≠ 0 →
      IsContractiveBoundedDeriv (fun y : ℝ ↦ -L * y)
        (fun _ ↦ (-L) • ContinuousLinearMap.id ℝ ℝ) L ∧
      ¬ ∃ z : ℝ, Filter.Tendsto
        (fun k ↦ ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -L * y) dt sdirk4Diag 0 y₀ k)
        Filter.atTop (nhds z)) ∧
    ((10 : ℝ) ^ (-2 : ℤ) ∈ studyTimeSteps ∧
      Filter.Tendsto (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y : ℝ ↦ -100 * y)
          ((10 : ℝ) ^ (-2 : ℤ)) sdirk4Diag 0 1 k‖) Filter.atTop Filter.atTop) := by
  have h := explicitCorr_diverges_helper (α := sdirk4Diag) (dt := (10 : ℝ) ^ (-2 : ℤ)) (L := 100)
    (by have := one_lt_sdirk4Diag; norm_num; linarith)
  exact ⟨h.1, by simp, h.2⟩

end ExplicitCorrectionsSection

end Papers.arxiv_2607_10967
