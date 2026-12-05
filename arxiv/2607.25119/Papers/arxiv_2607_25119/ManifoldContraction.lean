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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2607_25119.Defs

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Score-Correction Accuracy, Predictor Residual Growth, and Manifold Contraction

Local accuracy preservation, one-step numerical manifold residual bounds, and gradient-based
manifold contraction on real normed and Hilbert spaces for `arXiv:2607.25119v1` under standard Lean
axioms. This module establishes:

1. **Order-of-accuracy preservation**: fixed-point and neighborhood Lipschitz properties of single
   and `K`-fold iterated forward-Euler score steps, showing that any stabilization operator fixing
   the admissible manifold `M` and satisfying a neighborhood Lipschitz bound preserves the baseline
   integrator's order of accuracy `O(h^p)`.
2. **One-step numerical distance bound**: for any numerical predictor `G_h` consistent of order `q`
   on `M` with an `M`-invariant exact flow `Φ_h` and `L_h`-Lipschitz on an enclosing set `U` of
   `Metric.cthickening ε M`, states within distance `ε` of `M` map to distance at most
   `L_h * ε + C * h ^ q`.
3. **Gradient stabilization contraction**: under a nonnegative energy functional `E` vanishing
   precisely on `M` with vanishing gradient on `M`, quadratic distance sandwich bounds with
   constants `c_minus, c_plus > 0` on `energyBasin E E_max`, step size `0 < η ≤ 1 / L` for an
   `L`-smooth gradient (globally via `TauCeti.HasLipschitzGrad` or locally on an enclosing convex
   domain `D`), and the Polyak–Łojasiewicz inequality `2 * μ * E v ≤ ‖∇ E v‖ ^ 2` on the basin,
   `K` gradient-descent steps contract energy by `(1 - μ * η) ^ K` and contract manifold distance
   by `contractionFactor c_minus c_plus μ η K`.

## Main declarations

* `Papers.arxiv_2607_25119.scoreStep_eq_self_of_eq_zero`,
  `Papers.arxiv_2607_25119.iterate_scoreStep_eq_self_of_mem`,
  `Papers.arxiv_2607_25119.lipschitzOnWith_scoreStep`,
  `Papers.arxiv_2607_25119.lipschitzOnWith_iterate_scoreStep`,
  `Papers.arxiv_2607_25119.score_correction_preserves_accuracy_on`,
  `Papers.arxiv_2607_25119.score_correction_preserves_accuracy`,
  `Papers.arxiv_2607_25119.iterate_scoreStep_preserves_accuracy`:
  fixed-manifold and Lipschitz stability of score corrections and preservation of `O(h^p)` order
  of accuracy.
* `Papers.arxiv_2607_25119.constraintResidual_numericalStep_le`,
  `Papers.arxiv_2607_25119.constraintResidual_provisionalState_le`:
  one-step constraint-residual growth bound `L_h * ε + C * h ^ q` for flow-consistent predictors.
* `Papers.arxiv_2607_25119.apply_le_add_inner_add_div_norm_sq_on_convex`,
  `Papers.arxiv_2607_25119.energy_gradDescentStep_le`,
  `Papers.arxiv_2607_25119.mem_energyBasin_gradStabilizer`,
  `Papers.arxiv_2607_25119.energy_gradStabilizer_le`,
  `Papers.arxiv_2607_25119.score_stabilization_contracts_to_manifold`,
  `Papers.arxiv_2607_25119.constraintResidual_gradStabilizer_le`,
  `Papers.arxiv_2607_25119.score_stabilization_contracts_on_convex`:
  sublevel-basin invariance, geometric energy decay, and manifold distance contraction under global
  and convex-domain `L`-smoothness.

## Source correspondence

Read against `main.tex` (`arXiv:2607.25119v1`):

* `\label{sec:math_analysis}` and Appendix A (score-correction order-of-accuracy lemma):
  `scoreStep_eq_self_of_eq_zero`, `iterate_scoreStep_eq_self_of_mem`,
  `lipschitzOnWith_scoreStep`, `lipschitzOnWith_iterate_scoreStep`,
  `score_correction_preserves_accuracy_on`, `score_correction_preserves_accuracy`,
  `iterate_scoreStep_preserves_accuracy`.
* `\label{sec:math_analysis}` and Appendix A (one-step numerical distance lemma):
  `constraintResidual_numericalStep_le`, `constraintResidual_provisionalState_le`.
* `\label{sec:math_analysis}` and Appendix A (score-based manifold contraction lemma):
  `apply_le_add_inner_add_div_norm_sq_on_convex`, `gradDescentStep_eq_self_of_grad_eq_zero`,
  `gradStabilizer_eq_self_of_mem`, `energy_gradDescentStep_le`, `mem_energyBasin_gradStabilizer`,
  `energy_gradStabilizer_le`, `score_stabilization_contracts_to_manifold`,
  `constraintResidual_gradStabilizer_le`, `score_stabilization_contracts_on_convex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_25119

open Filter Metric Set Topology
open scoped Gradient NNReal RealInnerProductSpace

/-! ### Score-correction fixed points, Lipschitz stability, and order-of-accuracy preservation -/

section AccuracyPreservation

section ModuleFixedPoints

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A forward-Euler score step fixes any state `u` at which the score field vanishes. -/
theorem scoreStep_eq_self_of_eq_zero {s : X → X} (η : ℝ) {u : X} (hu : s u = 0) :
    scoreStep s η u = u := by
  rw [scoreStep_apply, hu, smul_zero, add_zero]

/-- If the score field `s` vanishes identically on `M`, every `K`-fold iterate of `scoreStep s η`
fixes every point of `M`. -/
theorem iterate_scoreStep_eq_self_of_mem {M : Set X} {s : X → X} (η : ℝ) (K : ℕ)
    (hs : ∀ u ∈ M, s u = 0) {u : X} (hu : u ∈ M) :
    (scoreStep s η)^[K] u = u := by
  induction K with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, scoreStep_eq_self_of_eq_zero η (hs u hu)]

end ModuleFixedPoints

section SeminormedAccuracy

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Pointwise accuracy preservation on a neighborhood `U`: if `R` fixes `M`, is `L_R`-Lipschitz on
`U`, and both the exact state `u_exact ∈ M` and provisional update `u_hat` belong to `U` with
`‖u_hat - u_exact‖ ≤ C * h ^ p`, then `‖R u_hat - u_exact‖ ≤ L_R * C * h ^ p`. -/
theorem score_correction_preserves_accuracy_on {M U : Set X} {R : X → X} {L_R : ℝ≥0}
    {u_hat u_exact : X} {C h : ℝ} {p : ℕ}
    (hu_mem : u_exact ∈ M) (hu_U : u_exact ∈ U) (hhat_U : u_hat ∈ U)
    (hlip : LipschitzOnWith L_R R U) (hfix : ∀ u ∈ M, R u = u)
    (herr : ‖u_hat - u_exact‖ ≤ C * h ^ p) :
    ‖R u_hat - u_exact‖ ≤ (L_R : ℝ) * C * h ^ p := by
  have hR_exact : R u_exact = u_exact := hfix u_exact hu_mem
  have hdist : ‖R u_hat - R u_exact‖ ≤ (L_R : ℝ) * ‖u_hat - u_exact‖ := by
    simpa only [dist_eq_norm] using
      (lipschitzOnWith_iff_dist_le_mul.mp hlip) u_hat hhat_U u_exact hu_U
  calc
    ‖R u_hat - u_exact‖ = ‖R u_hat - R u_exact‖ := by rw [hR_exact]
    _ ≤ (L_R : ℝ) * ‖u_hat - u_exact‖ := hdist
    _ ≤ (L_R : ℝ) * (C * h ^ p) := mul_le_mul_of_nonneg_left herr L_R.coe_nonneg
    _ = (L_R : ℝ) * C * h ^ p := by ring

/-- Small-step order-of-accuracy preservation: if `R` fixes `M` and is `L_R`-Lipschitz on a
neighborhood `U` of `M` (`M ⊆ interior U`), then for `u_exact ∈ M`, `0 ≤ C`, and `1 ≤ p`, there
exists `h₀ > 0` such that for every step size `0 < h ≤ h₀` and provisional state `u_hat` satisfying
`‖u_hat - u_exact‖ ≤ C * h ^ p`, the stabilized state satisfies
`‖R u_hat - u_exact‖ ≤ L_R * C * h ^ p`. -/
theorem score_correction_preserves_accuracy {M U : Set X} {R : X → X} {L_R : ℝ≥0}
    {u_exact : X} {C : ℝ} {p : ℕ}
    (hu_mem : u_exact ∈ M) (hMU : M ⊆ interior U)
    (hlip : LipschitzOnWith L_R R U) (hfix : ∀ u ∈ M, R u = u) (hC : 0 ≤ C) (hp : 1 ≤ p) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ u_hat : X,
      ‖u_hat - u_exact‖ ≤ C * h ^ p → ‖R u_hat - u_exact‖ ≤ (L_R : ℝ) * C * h ^ p := by
  have hu_nhds : U ∈ 𝓝 u_exact := mem_interior_iff_mem_nhds.mp (hMU hu_mem)
  have hu_U : u_exact ∈ U := mem_of_mem_nhds hu_nhds
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hC1_pos : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let h₀ : ℝ := min 1 (δ / (2 * (C + 1)))
  refine ⟨h₀, lt_min zero_lt_one (div_pos hδ_pos (mul_pos zero_lt_two hC1_pos)),
    fun h hh u_hat herr ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_le_one : h ≤ 1 := hh.2.trans (min_le_left _ _)
  have hh_le_frac : h ≤ δ / (2 * (C + 1)) := hh.2.trans (min_le_right _ _)
  have hpow_le : h ^ p ≤ h := by
    simpa only [pow_one] using pow_le_pow_of_le_one hh_pos.le hh_le_one hp
  have hChp_lt : C * h ^ p < δ := by
    have h1 : C * h ^ p ≤ C * h := mul_le_mul_of_nonneg_left hpow_le hC
    have h2 : C * h + h ≤ (C + 1) * (δ / (2 * (C + 1))) := by
      calc
        C * h + h = (C + 1) * h := by ring
        _ ≤ (C + 1) * (δ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hh_le_frac hC1_pos.le
    have h3 : (C + 1) * (δ / (2 * (C + 1))) = δ / 2 := by field_simp [hC1_pos.ne']
    linarith
  have hhat_U : u_hat ∈ U := hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  exact score_correction_preserves_accuracy_on hu_mem hu_U hhat_U hlip hfix herr

variable [NormedSpace ℝ X]

/-- If the score field `s` is `L_s`-Lipschitz on `U`, then `scoreStep s η` is
`(1 + ‖η‖₊ * L_s)`-Lipschitz on `U`. -/
theorem lipschitzOnWith_scoreStep {U : Set X} {s : X → X} {L_s : ℝ≥0} (η : ℝ)
    (hlip : LipschitzOnWith L_s s U) :
    LipschitzOnWith (1 + ‖η‖₊ * L_s) (scoreStep s η) U := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hs_xy : ‖s x - s y‖ ≤ (L_s : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hlip) x hx y hy
  rw [dist_eq_norm, dist_eq_norm, scoreStep_apply, scoreStep_apply,
    show x + η • s x - (y + η • s y) = (x - y) + η • (s x - s y) by module]
  calc
    ‖(x - y) + η • (s x - s y)‖ ≤ ‖x - y‖ + ‖η • (s x - s y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + ‖η‖ * ‖s x - s y‖ := by rw [norm_smul]
    _ ≤ ‖x - y‖ + ‖η‖ * ((L_s : ℝ) * ‖x - y‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs_xy (norm_nonneg η)) _
    _ = ((1 + ‖η‖₊ * L_s : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

/-- If `s` is `L_s`-Lipschitz on `U` and `scoreStep s η` maps `U` into itself, then the `K`-step
composition `(scoreStep s η)^[K]` is `(1 + ‖η‖₊ * L_s) ^ K`-Lipschitz on `U`. -/
theorem lipschitzOnWith_iterate_scoreStep {U : Set X} {s : X → X} {L_s : ℝ≥0} (η : ℝ) (K : ℕ)
    (hlip : LipschitzOnWith L_s s U) (hmaps : Set.MapsTo (scoreStep s η) U U) :
    LipschitzOnWith ((1 + ‖η‖₊ * L_s) ^ K) (scoreStep s η)^[K] U := by
  have hstep : LipschitzOnWith (1 + ‖η‖₊ * L_s) (scoreStep s η) U :=
    lipschitzOnWith_scoreStep η hlip
  induction K with
  | zero =>
    rw [pow_zero, lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp
  | succ k ih =>
    rw [Function.iterate_succ', pow_succ']
    exact hstep.comp ih (hmaps.iterate k)

/-- Order-of-accuracy preservation specialized directly to a `K`-step score correction
`R = (scoreStep s η)^[K]` where `s` vanishes on `M`, is `L_s`-Lipschitz on a `scoreStep s η`-
invariant neighborhood `U` of `M`, and the baseline step has error `C * h ^ p` (`p ≥ 1`). -/
theorem iterate_scoreStep_preserves_accuracy {M U : Set X} {s : X → X} {L_s : ℝ≥0}
    (η : ℝ) (K : ℕ) {u_exact : X} {C : ℝ} {p : ℕ}
    (hu_mem : u_exact ∈ M) (hMU : M ⊆ interior U)
    (hs_zero : ∀ u ∈ M, s u = 0) (hlip : LipschitzOnWith L_s s U)
    (hmaps : Set.MapsTo (scoreStep s η) U U) (hC : 0 ≤ C) (hp : 1 ≤ p) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ u_hat : X,
      ‖u_hat - u_exact‖ ≤ C * h ^ p →
        ‖(scoreStep s η)^[K] u_hat - u_exact‖ ≤
          (((1 + ‖η‖₊ * L_s) ^ K : ℝ≥0) : ℝ) * C * h ^ p :=
  score_correction_preserves_accuracy hu_mem hMU
    (lipschitzOnWith_iterate_scoreStep η K hlip hmaps)
    (fun _ hu ↦ iterate_scoreStep_eq_self_of_mem η K hs_zero hu) hC hp

end SeminormedAccuracy

end AccuracyPreservation

/-! ### One-step distance bound under a flow-consistent numerical predictor -/

section NumericalStepResidual

variable {X : Type*} [SeminormedAddCommGroup X]

/-- One-step manifold distance bound: if `M` is nonempty, `G_h` approximates an `M`-invariant flow
`Φ_h` to accuracy `C * h ^ q` on `M`, and `G_h` is `L_h`-Lipschitz on a set `U` containing the
closed `ε`-thickening of `M`, then every state `x` with `constraintResidual M x ≤ ε` satisfies
`constraintResidual M (G_h x) ≤ L_h * ε + C * h ^ q`. -/
theorem constraintResidual_numericalStep_le {M U : Set X} (hM : M.Nonempty)
    {G_h Φ_h : X → X} {L_h : ℝ≥0} {C h ε : ℝ} {q : ℕ}
    (hcons : ∀ u ∈ M, ‖G_h u - Φ_h u‖ ≤ C * h ^ q) (hlip : LipschitzOnWith L_h G_h U)
    (hinv : Set.MapsTo Φ_h M M) (hnhd : Metric.cthickening ε M ⊆ U)
    {x : X} (hx : constraintResidual M x ≤ ε) :
    constraintResidual M (G_h x) ≤ (L_h : ℝ) * ε + C * h ^ q := by
  have hε_nonneg : 0 ≤ ε := (constraintResidual_nonneg M x).trans hx
  have hx_U : x ∈ U := hnhd ((mem_cthickening_iff_constraintResidual_le hM hε_nonneg).mpr hx)
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  have hL1_pos : 0 < (L_h : ℝ) + 1 := add_pos_of_nonneg_of_pos L_h.coe_nonneg zero_lt_one
  let δ : ℝ := τ / ((L_h : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hτ hL1_pos
  have hlt : Metric.infDist x M < constraintResidual M x + δ := by
    rw [← constraintResidual_apply]
    exact lt_add_of_pos_right _ hδ_pos
  obtain ⟨u, huM, hdist_xu⟩ := (Metric.infDist_lt_iff hM).mp hlt
  have hu_U : u ∈ U := hnhd (Metric.self_subset_cthickening _ huM)
  have hinf_le : constraintResidual M (G_h x) ≤ ‖G_h x - Φ_h u‖ := by
    rw [constraintResidual_apply, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (hinv huM)
  have hlip_xu : ‖G_h x - G_h u‖ ≤ (L_h : ℝ) * ‖x - u‖ := by
    simpa only [dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.mp hlip) x hx_U u hu_U
  have hxu_le : ‖x - u‖ ≤ ε + δ := by
    rw [← dist_eq_norm]
    exact hdist_xu.le.trans (add_le_add_left hx δ)
  have hLδ_le : (L_h : ℝ) * δ ≤ τ := by
    have hle : (L_h : ℝ) * δ ≤ ((L_h : ℝ) + 1) * δ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ_pos.le
    have heq : ((L_h : ℝ) + 1) * δ = τ := mul_div_cancel₀ τ hL1_pos.ne'
    linarith
  calc
    constraintResidual M (G_h x) ≤ ‖G_h x - Φ_h u‖ := hinf_le
    _ ≤ ‖G_h x - G_h u‖ + ‖G_h u - Φ_h u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (L_h : ℝ) * ‖x - u‖ + C * h ^ q := add_le_add hlip_xu (hcons u huM)
    _ ≤ (L_h : ℝ) * (ε + δ) + C * h ^ q :=
      add_le_add_left (mul_le_mul_of_nonneg_left hxu_le L_h.coe_nonneg) _
    _ = ((L_h : ℝ) * ε + C * h ^ q) + (L_h : ℝ) * δ := by ring
    _ ≤ ((L_h : ℝ) * ε + C * h ^ q) + τ := add_le_add_right hLδ_le _

/-- Provisional-state distance bound at step `j` of a two-stage scheme when the `j`-th stabilized
iterate satisfies `constraintResidual M (twoStageIter G_h R u₀ j) ≤ ε`. -/
theorem constraintResidual_provisionalState_le {M U : Set X} (hM : M.Nonempty)
    {G_h Φ_h : X → X} (R : X → X) {L_h : ℝ≥0} {C h ε : ℝ} {q : ℕ}
    (hcons : ∀ u ∈ M, ‖G_h u - Φ_h u‖ ≤ C * h ^ q) (hlip : LipschitzOnWith L_h G_h U)
    (hinv : Set.MapsTo Φ_h M M) (hnhd : Metric.cthickening ε M ⊆ U)
    {u₀ : X} {j : ℕ} (hj : constraintResidual M (twoStageIter G_h R u₀ j) ≤ ε) :
    constraintResidual M (provisionalState G_h R u₀ j) ≤ (L_h : ℝ) * ε + C * h ^ q := by
  rw [provisionalState_apply]
  exact constraintResidual_numericalStep_le hM hcons hlip hinv hnhd hj

end NumericalStepResidual

/-! ### Gradient-based score stabilization and contraction toward the manifold -/

section GradientContraction

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Quadratic upper bound (`Descent Lemma`) on a convex set `D`: if `E` has Riesz gradient `g` at
every point of `D` and `g` is `L`-Lipschitz on `D`, then for all `x, y ∈ D`,
`E y ≤ E x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_div_norm_sq_on_convex {D : Set X} {E : X → ℝ} {g : X → X}
    {L : ℝ≥0} (hD_conv : Convex ℝ D) (hdiff : ∀ x ∈ D, HasGradientAt E (g x) x)
    (hlip : LipschitzOnWith L g D) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    E y ≤ E x + ⟪g x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ E (AffineMap.lineMap (k := ℝ) x y t)
  let B : ℝ → ℝ := fun t ↦ E x + t * ⟪g x, y - x⟫ + (L : ℝ) * ‖y - x‖ ^ 2 * (t * t / 2)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (k := ℝ) x y t ∈ D :=
    fun t ht ↦ hD_conv.lineMap_mem hx hy ht
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ t := fun t ht ↦ by
    have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := X) (E := ℝ) t
      (hdiff _ (hmem t ht)).hasFDerivAt AffineMap.hasDerivAt_lineMap
    rwa [InnerProductSpace.toDual_apply_apply] at hd
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g x, y - x⟫ + (L : ℝ) * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪g x, y - x⟫
    rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul ((L : ℝ) * ‖y - x‖ ^ 2)
    rw [show (L : ℝ) * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) =
      (L : ℝ) * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (E x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫ ≤
        ⟪g x, y - x⟫ + (L : ℝ) * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (g (AffineMap.lineMap (k := ℝ) x y t) - g x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip_t : ‖g (AffineMap.lineMap (k := ℝ) x y t) - g x‖ ≤
        (L : ℝ) * ‖AffineMap.lineMap (k := ℝ) x y t - x‖ := by
      simpa only [dist_eq_norm] using
        (lipschitzOnWith_iff_dist_le_mul.mp hlip) _ (hmem t (Ico_subset_Icc_self ht)) x hx
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip_t
    nlinarith [mul_le_mul_of_nonneg_right hlip_t (norm_nonneg (y - x))]
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = E y := by simp [φ]
  have hB1 : B 1 = E x + ⟪g x, y - x⟫ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [hφ1, hB1] at hle

/-- A Riesz-gradient descent step fixes any state `u` where `∇ E u = 0`. -/
theorem gradDescentStep_eq_self_of_grad_eq_zero {E : X → ℝ} (η : ℝ) {u : X} (hu : ∇ E u = 0) :
    gradDescentStep E η u = u := by
  rw [gradDescentStep_apply, hu, smul_zero, sub_zero]

/-- If `∇ E` vanishes identically on `M`, then `gradStabilizer E η K` fixes every `u ∈ M`. -/
theorem gradStabilizer_eq_self_of_mem {M : Set X} {E : X → ℝ} (η : ℝ) (K : ℕ)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) {u : X} (hu : u ∈ M) :
    gradStabilizer E η K u = u := by
  induction K with
  | zero => exact gradStabilizer_zero E η u
  | succ k ih =>
    rw [gradStabilizer_succ_apply, ih, gradDescentStep_eq_self_of_grad_eq_zero η (hgrad_zero u hu)]

private lemma gradDescentStep_quad_decrease {E : X → ℝ} {L η : ℝ} {v : X}
    (hquad : E (gradDescentStep E η v) ≤
      E v + ⟪∇ E v, gradDescentStep E η v - v⟫ + L / 2 * ‖gradDescentStep E η v - v‖ ^ 2)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L) :
    E (gradDescentStep E η v) ≤ E v - (η / 2) * ‖∇ E v‖ ^ 2 := by
  have hL_pos : 0 < L := one_div_pos.mp (hη_pos.trans_le hη_le)
  have hLη : L * η ≤ 1 := (le_div_iff₀' hL_pos).mp hη_le
  have hdisp : gradDescentStep E η v - v = -(η • ∇ E v) := by
    rw [gradDescentStep_apply, sub_sub_cancel_left]
  have hinner : ⟪∇ E v, gradDescentStep E η v - v⟫ = -η * ‖∇ E v‖ ^ 2 := by
    rw [hdisp, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_sq : ‖gradDescentStep E η v - v‖ ^ 2 = η ^ 2 * ‖∇ E v‖ ^ 2 := by
    rw [hdisp, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
  rw [hinner, hnorm_sq] at hquad
  have hcoeff : η / 2 * ‖∇ E v‖ ^ 2 ≤ η * (1 - L * η / 2) * ‖∇ E v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hη_pos.le, hLη]) (sq_nonneg _)
  linarith

private lemma mem_basin_and_energy_iter_of_step {E : X → ℝ} {E_max μ η : ℝ}
    (hE_nonneg : ∀ v : X, 0 ≤ E v)
    (hstep_dec : ∀ v ∈ energyBasin E E_max,
      E (gradDescentStep E η v) ≤ E v - (η / 2) * ‖∇ E v‖ ^ 2)
    (hη_pos : 0 < η) (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    (K : ℕ) {u : X} (hu : u ∈ energyBasin E E_max) :
    gradStabilizer E η K u ∈ energyBasin E E_max ∧
      E (gradStabilizer E η K u) ≤ E u ∧
      E (gradStabilizer E η K u) ≤ (1 - μ * η) ^ K * E u := by
  have hone_pl : ∀ v ∈ energyBasin E E_max, E (gradDescentStep E η v) ≤ (1 - μ * η) * E v := by
    intro v hv
    linarith [hstep_dec v hv, mul_le_mul_of_nonneg_left (hpl v hv) (half_pos hη_pos).le]
  have hmono_iter : ∀ k : ℕ, gradStabilizer E η k u ∈ energyBasin E E_max ∧
      E (gradStabilizer E η k u) ≤ E u := by
    intro k
    induction k with
    | zero => rw [gradStabilizer_zero]; exact ⟨hu, le_rfl⟩
    | succ m ih =>
      rw [gradStabilizer_succ_apply]
      have hdec := hstep_dec _ ih.1
      have hnonneg : 0 ≤ (η / 2) * ‖∇ E (gradStabilizer E η m u)‖ ^ 2 :=
        mul_nonneg (half_pos hη_pos).le (sq_nonneg _)
      have hle_u : E (gradDescentStep E η (gradStabilizer E η m u)) ≤ E u := by linarith [ih.2]
      exact ⟨mem_energyBasin_iff.mpr (hle_u.trans (mem_energyBasin_iff.mp hu)), hle_u⟩
  refine ⟨(hmono_iter K).1, (hmono_iter K).2, ?_⟩
  by_cases hEu0 : E u = 0
  · have hEK_eq : E (gradStabilizer E η K u) = 0 :=
      le_antisymm ((hmono_iter K).2.trans hEu0.le) (hE_nonneg (gradStabilizer E η K u))
    rw [hEK_eq, hEu0, mul_zero]
  · have hEu_pos : 0 < E u := lt_of_le_of_ne (hE_nonneg u) (Ne.symm hEu0)
    have hμη_nonneg : 0 ≤ 1 - μ * η :=
      nonneg_of_mul_nonneg_left ((hE_nonneg (gradDescentStep E η u)).trans (hone_pl u hu)) hEu_pos
    induction K with
    | zero => simp
    | succ m ih =>
      rw [gradStabilizer_succ_apply, pow_succ']
      calc
        E (gradDescentStep E η (gradStabilizer E η m u)) ≤
            (1 - μ * η) * E (gradStabilizer E η m u) := hone_pl _ (hmono_iter m).1
        _ ≤ (1 - μ * η) * ((1 - μ * η) ^ m * E u) := mul_le_mul_of_nonneg_left ih hμη_nonneg
        _ = (1 - μ * η) * (1 - μ * η) ^ m * E u := by ring

private lemma contraction_of_step_descent {M : Set X} {E : X → ℝ}
    {E_max c_minus c_plus μ η : ℝ} (K : ℕ)
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hstep_dec : ∀ v ∈ energyBasin E E_max,
      E (gradDescentStep E η v) ≤ E v - (η / 2) * ‖∇ E v‖ ^ 2)
    (hη_pos : 0 < η) (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {u : X} (hu : u ∈ energyBasin E E_max) :
    gradStabilizer E η K u ∈ energyBasin E E_max ∧
      E (gradStabilizer E η K u) ≤ (1 - μ * η) ^ K * E u ∧
      constraintResidual M (gradStabilizer E η K u) ≤
        contractionFactor c_minus c_plus μ η K * constraintResidual M u := by
  by_cases huM : u ∈ M
  · rw [gradStabilizer_eq_self_of_mem η K hgrad_zero huM, (hE_zero u).mpr huM,
      constraintResidual_eq_zero_of_mem huM, mul_zero, mul_zero]
    exact ⟨hu, le_rfl, le_rfl⟩
  · obtain ⟨hbasin_K, _, hE_K⟩ :=
      mem_basin_and_energy_iter_of_step hE_nonneg hstep_dec hη_pos hpl K hu
    have hEu_pos : 0 < E u := lt_of_le_of_ne (hE_nonneg u) (Ne.symm (mt (hE_zero u).mp huM))
    have hμη_nonneg : 0 ≤ 1 - μ * η := by
      have h1 : 0 ≤ (1 - μ * η) * E u := by
        linarith [hE_nonneg (gradDescentStep E η u), hstep_dec u hu,
          mul_le_mul_of_nonneg_left (hpl u hu) (half_pos hη_pos).le]
      exact nonneg_of_mul_nonneg_left h1 hEu_pos
    have hpow_nonneg : 0 ≤ (1 - μ * η) ^ K := pow_nonneg hμη_nonneg K
    have hres_sq : constraintResidual M (gradStabilizer E η K u) ^ 2 ≤
        (c_plus / c_minus) * ((1 - μ * η) ^ K * constraintResidual M u ^ 2) := by
      have hlow_K := (le_div_iff₀' hc_minus).mpr (hlower _ hbasin_K)
      have hup_K := hE_K.trans (mul_le_mul_of_nonneg_left (hupper u hu) hpow_nonneg)
      calc
        constraintResidual M (gradStabilizer E η K u) ^ 2 ≤
            E (gradStabilizer E η K u) / c_minus := hlow_K
        _ ≤ ((1 - μ * η) ^ K * (c_plus * constraintResidual M u ^ 2)) / c_minus :=
          div_le_div_of_nonneg_right hup_K hc_minus.le
        _ = (c_plus / c_minus) * ((1 - μ * η) ^ K * constraintResidual M u ^ 2) := by ring
    have hsqrt := Real.sqrt_le_sqrt hres_sq
    rw [Real.sqrt_sq (constraintResidual_nonneg M _),
      Real.sqrt_mul (div_pos hc_plus hc_minus).le,
      Real.sqrt_mul hpow_nonneg, Real.sqrt_sq (constraintResidual_nonneg M u)] at hsqrt
    have hsqrt_pow : Real.sqrt ((1 - μ * η) ^ K) = (1 - μ * η) ^ ((K : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - μ * η) K,
        ← Real.rpow_mul hμη_nonneg (K : ℝ) (1 / 2 : ℝ)]
      ring_nf
    rw [hsqrt_pow, ← mul_assoc, ← contractionFactor_def] at hsqrt
    exact ⟨hbasin_K, hE_K, hsqrt⟩

/-- One-step energy decrease, sublevel-basin invariance, and PL factor `(1 - μ * η)` for
`gradDescentStep E η` under global `L`-smoothness and `0 < η ≤ 1 / L`. -/
theorem energy_gradDescentStep_le {E : X → ℝ} {E_max L μ η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {u : X} (hu : u ∈ energyBasin E E_max) :
    E (gradDescentStep E η u) ≤ E u - (η / 2) * ‖∇ E u‖ ^ 2 ∧
      gradDescentStep E η u ∈ energyBasin E E_max ∧
      E (gradDescentStep E η u) ≤ (1 - μ * η) * E u := by
  have hdec : E (gradDescentStep E η u) ≤ E u - (η / 2) * ‖∇ E u‖ ^ 2 :=
    gradDescentStep_quad_decrease
      (hsmooth.apply_le_add_inner_add_div_norm_sq u (gradDescentStep E η u)) hη_pos hη_le
  have hnonneg : 0 ≤ (η / 2) * ‖∇ E u‖ ^ 2 := mul_nonneg (half_pos hη_pos).le (sq_nonneg _)
  have hbasin : gradDescentStep E η u ∈ energyBasin E E_max :=
    mem_energyBasin_iff.mpr ((by linarith : E (gradDescentStep E η u) ≤ E u).trans
      (mem_energyBasin_iff.mp hu))
  exact ⟨hdec, hbasin, by linarith [mul_le_mul_of_nonneg_left (hpl u hu) (half_pos hη_pos).le]⟩

/-- Under global `L`-smoothness and `0 < η ≤ 1 / L`, `gradStabilizer E η K` leaves every energy
sublevel basin `energyBasin E E_max` invariant. -/
theorem mem_energyBasin_gradStabilizer {E : X → ℝ} {E_max L η : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (K : ℕ) {u : X} (hu : u ∈ energyBasin E E_max) :
    gradStabilizer E η K u ∈ energyBasin E E_max := by
  induction K with
  | zero => simpa using hu
  | succ k ih =>
    let v : X := gradStabilizer E η k u
    rw [gradStabilizer_succ_apply]
    have hdec := gradDescentStep_quad_decrease
      (hsmooth.apply_le_add_inner_add_div_norm_sq v (gradDescentStep E η v)) hη_pos hη_le
    have hnonneg : 0 ≤ (η / 2) * ‖∇ E v‖ ^ 2 := mul_nonneg (half_pos hη_pos).le (sq_nonneg _)
    exact mem_energyBasin_iff.mpr ((by linarith : E (gradDescentStep E η v) ≤ E v).trans
      (mem_energyBasin_iff.mp ih))

/-- Geometric energy contraction `E (gradStabilizer E η K u) ≤ (1 - μ * η) ^ K * E u` on
`energyBasin E E_max` for a nonnegative `L`-smooth energy satisfying the PL inequality on the
sublevel basin with step size `0 < η ≤ 1 / L`. -/
theorem energy_gradStabilizer_le {E : X → ℝ} {E_max L μ η : ℝ}
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    (K : ℕ) {u : X} (hu : u ∈ energyBasin E E_max) :
    E (gradStabilizer E η K u) ≤ (1 - μ * η) ^ K * E u :=
  (mem_basin_and_energy_iter_of_step hE_nonneg
    (fun v _ ↦ gradDescentStep_quad_decrease
      (hsmooth.apply_le_add_inner_add_div_norm_sq v (gradDescentStep E η v)) hη_pos hη_le)
    hη_pos hpl K hu).2.2

/-- Score-based gradient stabilization contracts toward the admissible manifold `M`: if `E ≥ 0`
vanishes precisely on `M` with `∇ E = 0` on `M`, satisfies quadratic distance bounds with
constants `c_minus, c_plus > 0` and the PL inequality with constant `μ` on `energyBasin E E_max`,
and has globally `L`-Lipschitz gradient with `0 < η ≤ 1 / L`, then for every
`u ∈ energyBasin E E_max`, `gradStabilizer E η K u` stays in `energyBasin E E_max`, contracts
energy by `(1 - μ * η) ^ K`, and contracts manifold distance by
`contractionFactor c_minus c_plus μ η K`. -/
theorem score_stabilization_contracts_to_manifold
    {M : Set X} {E : X → ℝ} {E_max c_minus c_plus L μ η : ℝ} {K : ℕ}
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {u : X} (hu : u ∈ energyBasin E E_max) :
    gradStabilizer E η K u ∈ energyBasin E E_max ∧
      E (gradStabilizer E η K u) ≤ (1 - μ * η) ^ K * E u ∧
      constraintResidual M (gradStabilizer E η K u) ≤
        contractionFactor c_minus c_plus μ η K * constraintResidual M u :=
  contraction_of_step_descent K hE_nonneg hE_zero hgrad_zero hc_minus hc_plus hlower hupper
    (fun v _ ↦ gradDescentStep_quad_decrease
      (hsmooth.apply_le_add_inner_add_div_norm_sq v (gradDescentStep E η v)) hη_pos hη_le)
    hη_pos hpl hu

/-- Manifold distance contraction bound
`constraintResidual M (gradStabilizer E η K u) ≤ contractionFactor c_minus c_plus μ η K *
constraintResidual M u` for `u ∈ energyBasin E E_max`. -/
theorem constraintResidual_gradStabilizer_le
    {M : Set X} {E : X → ℝ} {E_max c_minus c_plus L μ η : ℝ} {K : ℕ}
    (hE_nonneg : ∀ v : X, 0 ≤ E v) (hE_zero : ∀ v : X, E v = 0 ↔ v ∈ M)
    (hgrad_zero : ∀ v ∈ M, ∇ E v = 0) (hc_minus : 0 < c_minus) (hc_plus : 0 < c_plus)
    (hlower : ∀ v ∈ energyBasin E E_max, c_minus * constraintResidual M v ^ 2 ≤ E v)
    (hupper : ∀ v ∈ energyBasin E E_max, E v ≤ c_plus * constraintResidual M v ^ 2)
    (hsmooth : TauCeti.HasLipschitzGrad L E (∇ E)) (hη_pos : 0 < η) (hη_le : η ≤ 1 / L)
    (hpl : ∀ v ∈ energyBasin E E_max, 2 * μ * E v ≤ ‖∇ E v‖ ^ 2)
    {u : X} (hu : u ∈ energyBasin E E_max) :
    constraintResidual M (gradStabilizer E η K u) ≤
      contractionFactor c_minus c_plus μ η K * constraintResidual M u :=
  (score_stabilization_contracts_to_manifold hE_nonneg hE_zero hgrad_zero hc_minus hc_plus
    hlower hupper hsmooth hη_pos hη_le hpl hu).2.2

/-- Convex-domain variant of gradient manifold contraction: when `energyBasin E E_max` lies inside
a convex domain `D` on which `E` is differentiable with `L`-Lipschitz gradient `∇ E` and a single
step `gradDescentStep E η` maps `energyBasin E E_max` into `D`, `gradStabilizer E η K` preserves
`energyBasin E E_max`, contracts energy by `(1 - μ * η) ^ K`, and contracts manifold distance by
`contractionFactor c_minus c_plus μ η K`. -/
theorem score_stabilization_contracts_on_convex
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
    {u : X} (hu : u ∈ energyBasin E E_max) :
    gradStabilizer E η K u ∈ energyBasin E E_max ∧
      E (gradStabilizer E η K u) ≤ (1 - μ * η) ^ K * E u ∧
      constraintResidual M (gradStabilizer E η K u) ≤
        contractionFactor c_minus c_plus μ η K * constraintResidual M u :=
  contraction_of_step_descent K hE_nonneg hE_zero hgrad_zero hc_minus hc_plus hlower hupper
    (fun _ hv ↦ gradDescentStep_quad_decrease
      (apply_le_add_inner_add_div_norm_sq_on_convex hD_conv hdiff hlip_grad
        (hbasin_sub hv) (hstep_D hv)) hη_pos hη_le)
    hη_pos hpl hu

end GradientContraction

end Papers.arxiv_2607_25119
