module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan, "On feasibility problems
   with spectral constraints", arXiv:2607.09254, https://arxiv.org/abs/2607.09254. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09254.AlternatingProjections
public import PaperLib.Optimization.MonotoneOperator.DouglasRachford

/-!
# Douglas–Rachford Splitting and ADMM for Feasibility with Spectral Constraints

This module formalizes Appendix B of Shravan Mohan, *"On feasibility
problems with spectral constraints"* (`arXiv:2607.09254`), under standard Lean axioms:

1. **Douglas–Rachford (DR) splitting (equation (15))**: the reflection operator `reflectOp`,
   averaged reflection operator `drStepOp`, unrolling identity `drStepOp_eq`, iterated DR
   sequences `drZ`, `drY`, `drX`, fixed-point characterization `mem_fixedPoints_drStepOp_iff`,
   shadow feasibility `projC_mem_inter_of_mem_fixedPoints_drStepOp`, and Fejér monotonicity
   (`dr_fejer_monotone_sq`, `dr_norm_sub_fixedPoint_antitone`, `dr_residual_antitone`) for
   Hilbert metric projections onto nonempty closed convex sets.
2. **ADMM (equation (16)), penalty invariance, and equivalence to dual DR**: the consensus
   ADMM iteration (`admmStep`, `admmState`, `admmX`, `admmY`, `admmU`), indicator proximal
   invariance with respect to the penalty parameter `ρ > 0` (`prox_indicator_eq_hilbertProjection`,
   `admm_penalty_invariance`), exact equivalence with DR applied to the swapped/dual pair
   `(projC, projK)` (`admm_eq_dual_dr_of_init`, `admm_eq_dual_dr_succ`), and reduction of both
   DR and ADMM to alternating projections (`apA`, `apX`) when the dual offset vanishes
   (`dr_reduces_to_ap_of_offset_zero`, `admm_reduces_to_ap_of_dual_offset_zero`).
3. **Nontrivial `2 × 2` matrix witness**: `dr_admm_nontrivial_fin_two_witness` instantiating the
   DR and ADMM iterations on two intersecting affine/linear subspaces of `Matrix (Fin 2) (Fin 2) ℝ`
   with strict Fejér contraction, convergence to `K ∩ C`, and exact ADMM-to-dual-DR equivalence.

## Source correspondence

Anchored to `paper.tex`:

- Appendix B, Subsection B.1, and equation (15): `reflectOp`, `drStepOp`,
  `drStepOp_eq`, `drZ`, `drY`, `drX`, `drZ_succ_eq`, `drZ_succ_sub_drZ_eq`,
  `mem_fixedPoints_drStepOp_iff`, `projC_mem_inter_of_mem_fixedPoints_drStepOp`,
  `mem_fixedPoints_drStepOp_of_mem_inter`, `lipschitzWith_one_reflectOp_hilbertProjection`,
  `lipschitzWith_one_drStepOp_hilbertProjection`, `dr_fejer_monotone_sq`,
  `dr_norm_sub_fixedPoint_antitone`, `dr_residual_antitone`.
- Appendix B, Subsection B.2, and equation (16): `admmStep`, `admmState`, `admmX`,
  `admmY`, `admmU`, `prox_indicator_eq_hilbertProjection`, `admm_penalty_invariance`,
  `admm_eq_dual_dr_of_init`, `admm_eq_dual_dr_succ`, `dr_reduces_to_ap_of_offset_zero`,
  `admm_reduces_to_ap_of_dual_offset_zero`, `dr_admm_nontrivial_fin_two_witness`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Topology InnerProductSpace NNReal

namespace Papers.arxiv_2607_09254

section DouglasRachfordAlgebra

/-- Reflection operator `R_P(x) = 2 P(x) - x` associated with a map `P : E → E`. -/
@[nolint defsWithUnderscore]
def reflectOp {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) (x : E) : E :=
  (2 : ℝ) • P x - x

/-- Definitional unfolding of `reflectOp`. -/
theorem reflectOp_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) :
    reflectOp P = fun x ↦ (2 : ℝ) • P x - x := by
  rfl

/-- Application rule for `reflectOp`. -/
@[simp, grind =]
theorem reflectOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) (x : E) :
    reflectOp P x = (2 : ℝ) • P x - x := by
  rfl

/-- On an additive commutative group, `reflectOp P` coincides with `MonotoneOperator.reflectedOp P`.
-/
theorem reflectOp_eq_reflectedOp {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) :
    reflectOp P = MonotoneOperator.reflectedOp P := by
  rfl

/-- A point `x` is fixed by `reflectOp P` if and only if it is fixed by `P`. -/
theorem reflectOp_eq_self_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (P : E → E) (x : E) :
    reflectOp P x = x ↔ P x = x := by
  rw [reflectOp_apply]
  refine ⟨fun h ↦ smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) ?_,
    fun h ↦ by rw [h, two_smul, add_sub_cancel_right]⟩
  dsimp only
  rw [sub_eq_iff_eq_add.mp h, ← two_smul ℝ x]

/-- Every point of `S` is fixed by `reflectOp P` when `P` is a nearest-point projector onto `S`. -/
theorem reflectOp_eq_self_of_isNearestPointProj {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {S : Set E} {P : E → E} (hP : IsNearestPointProj S P) {x : E} (hx : x ∈ S) :
    reflectOp P x = x :=
  (reflectOp_eq_self_iff P x).mpr (hP.eq_self hx)

/-- Averaged reflection operator `T = (1 / 2) (I + R_K ∘ R_C)` for Douglas–Rachford splitting. -/
@[nolint defsWithUnderscore]
noncomputable def drStepOp {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E)
    (z : E) : E :=
  (1 / 2 : ℝ) • (z + reflectOp projK (reflectOp projC z))

/-- Definitional unfolding of `drStepOp`. -/
theorem drStepOp_def {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) :
    drStepOp projK projC =
      fun z ↦ (1 / 2 : ℝ) • (z + reflectOp projK (reflectOp projC z)) := by
  rfl

/-- Application rule for `drStepOp`. -/
@[simp, grind =]
theorem drStepOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (z : E) :
    drStepOp projK projC z = (1 / 2 : ℝ) • (z + reflectOp projK (reflectOp projC z)) := by
  rfl

/-- Projector-only unrolling identity `T(z) = z + P_K(2 P_C(z) - z) - P_C(z)` for `drStepOp`. -/
theorem drStepOp_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (z : E) :
    drStepOp projK projC z = z + projK ((2 : ℝ) • projC z - z) - projC z := by
  rw [drStepOp_apply, reflectOp_apply, reflectOp_apply]
  module

/-- Auxiliary iterate `Z_k` of the Douglas–Rachford splitting iteration equation (15) starting
at `Z₀`. -/
@[nolint defsWithUnderscore]
noncomputable def drZ {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E) :
    ℕ → E
  | 0 => Z₀
  | k + 1 => drStepOp projK projC (drZ projK projC Z₀ k)

/-- Initial condition `Z_0 = Z₀` for `drZ`. -/
@[simp, grind =]
theorem drZ_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E) :
    drZ projK projC Z₀ 0 = Z₀ := by
  rfl

/-- Step recurrence `Z_{k+1} = T(Z_k)` for `drZ`. -/
@[simp, grind =]
theorem drZ_succ {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E)
    (k : ℕ) :
    drZ projK projC Z₀ (k + 1) = drStepOp projK projC (drZ projK projC Z₀ k) := by
  rfl

/-- Spectral shadow iterate `Y_k = P_C(Z_k)` of Douglas–Rachford splitting equation (15). -/
@[nolint defsWithUnderscore]
noncomputable def drY {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E)
    (k : ℕ) : E :=
  projC (drZ projK projC Z₀ k)

/-- Definitional relation `Y_k = P_C(Z_k)` for `drY`. -/
@[simp, grind =]
theorem drY_def {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E)
    (k : ℕ) :
    drY projK projC Z₀ k = projC (drZ projK projC Z₀ k) := by
  rfl

/-- Structural reflected projection `X_k = P_K(2 Y_k - Z_k)` of Douglas–Rachford splitting
equation (15). -/
@[nolint defsWithUnderscore]
noncomputable def drX {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E)
    (k : ℕ) : E :=
  projK ((2 : ℝ) • drY projK projC Z₀ k - drZ projK projC Z₀ k)

/-- Definitional relation `X_k = P_K(2 Y_k - Z_k)` for `drX`. -/
@[simp, grind =]
theorem drX_def {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E)
    (k : ℕ) :
    drX projK projC Z₀ k = projK ((2 : ℝ) • drY projK projC Z₀ k - drZ projK projC Z₀ k) := by
  rfl

/-- Unrolled update `Z_{k+1} = Z_k + (X_k - Y_k)` from equation (15). -/
theorem drZ_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E) (Z₀ : E)
    (k : ℕ) :
    drZ projK projC Z₀ (k + 1) =
      drZ projK projC Z₀ k + (drX projK projC Z₀ k - drY projK projC Z₀ k) := by
  rw [drZ_succ, drStepOp_eq, drX_def, drY_def]
  abel

/-- Residual identity `Z_{k+1} - Z_k = X_k - Y_k` for Douglas–Rachford splitting. -/
theorem drZ_succ_sub_drZ_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (projK projC : E → E)
    (Z₀ : E) (k : ℕ) :
    drZ projK projC Z₀ (k + 1) - drZ projK projC Z₀ k =
      drX projK projC Z₀ k - drY projK projC Z₀ k := by
  rw [drZ_succ_eq]
  abel

/-- Every shadow iterate `Y_k` belongs to `C` when `projC` maps into `C`. -/
theorem drY_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} (projK : E → E)
    {projC : E → E} (hC : ∀ z, projC z ∈ C) (Z₀ : E) (k : ℕ) :
    drY projK projC Z₀ k ∈ C :=
  hC _

/-- Every structural iterate `X_k` belongs to `K` when `projK` maps into `K`. -/
theorem drX_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) (Z₀ : E) (k : ℕ) :
    drX projK projC Z₀ k ∈ K :=
  hK _

/-- Fixed-point characterization of `drStepOp`: `z ∈ Fix(T)` if and only if
`P_K(2 P_C(z) - z) = P_C(z)`. -/
theorem mem_fixedPoints_drStepOp_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (projK projC : E → E) (z : E) :
    z ∈ Function.fixedPoints (drStepOp projK projC) ↔
      projK ((2 : ℝ) • projC z - z) = projC z := by
  rw [Function.mem_fixedPoints_iff, drStepOp_eq, add_sub_assoc, add_eq_left, sub_eq_zero]

/-- The shadow `P_C(z)` of any fixed point `z` of `drStepOp projK projC` belongs to `K ∩ C`
whenever `projK` and `projC` are nearest-point projectors onto `K` and `C`. -/
theorem projC_mem_inter_of_mem_fixedPoints_drStepOp {E : Type*} [PseudoMetricSpace E]
    [AddCommGroup E] [Module ℝ E] {K C : Set E} {projK projC : E → E}
    (hK : IsNearestPointProj K projK) (hC : IsNearestPointProj C projC) {z : E}
    (hz : z ∈ Function.fixedPoints (drStepOp projK projC)) :
    projC z ∈ K ∩ C := by
  have hfix := (mem_fixedPoints_drStepOp_iff projK projC z).mp hz
  exact ⟨hfix ▸ hK.mem _, hC.mem z⟩

/-- Every common point `xStar ∈ K ∩ C` is a fixed point of `drStepOp projK projC` in a metric
space when `projK` and `projC` are nearest-point projectors. -/
theorem mem_fixedPoints_drStepOp_of_mem_inter {E : Type*} [MetricSpace E] [AddCommGroup E]
    [Module ℝ E] {K C : Set E} {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) {xStar : E} (hx : xStar ∈ K ∩ C) :
    xStar ∈ Function.fixedPoints (drStepOp projK projC) := by
  rw [mem_fixedPoints_drStepOp_iff, hC.eq_self hx.2, two_smul, add_sub_cancel_right,
    hK.eq_self hx.1]

/-- Starting at a fixed point `zStar` of `drStepOp`, the auxiliary sequence `drZ` is stationary. -/
theorem drZ_eq_of_mem_fixedPoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    {projK projC : E → E} {zStar : E} (hzStar : zStar ∈ Function.fixedPoints (drStepOp projK projC))
    (k : ℕ) :
    drZ projK projC zStar k = zStar := by
  induction k with
  | zero => rfl
  | succ k ih => rw [drZ_succ, ih, Function.mem_fixedPoints_iff.mp hzStar]

end DouglasRachfordAlgebra

section DouglasRachfordHilbert

/-- The reflection operator `reflectOp (GameTheory.hilbertProjection K ...)` across any nonempty
complete convex subset `K` of a real inner product space is `1`-Lipschitz. -/
theorem lipschitzWith_one_reflectOp_hilbertProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) :
    LipschitzWith 1 (reflectOp (GameTheory.hilbertProjection K hne hcomp hconv)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set P := GameTheory.hilbertProjection K hne hcomp hconv
  have hfirm : ‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y) :=
    GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hcomp hconv x y
  have hdiff : reflectOp P x - reflectOp P y = (2 : ℝ) • (P x - P y) - (x - y) := by
    rw [reflectOp_apply, reflectOp_apply, smul_sub]
    abel
  have hsq : ‖reflectOp P x - reflectOp P y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_ofNat, real_inner_smul_left,
      real_inner_comm]
    nlinarith
  nlinarith [norm_nonneg (reflectOp P x - reflectOp P y), norm_nonneg (x - y)]

/-- The Douglas–Rachford operator `drStepOp` formed from Hilbert projections onto nonempty
complete convex sets `K, C` is `1`-Lipschitz. -/
theorem lipschitzWith_one_drStepOp_hilbertProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K C : Set E) (hneK : K.Nonempty) (hcompK : IsComplete K)
    (hconvK : Convex ℝ K) (hneC : C.Nonempty) (hcompC : IsComplete C) (hconvC : Convex ℝ C) :
    LipschitzWith 1 (drStepOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
      (GameTheory.hilbertProjection C hneC hcompC hconvC)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set RK := reflectOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
  set RC := reflectOp (GameTheory.hilbertProjection C hneC hcompC hconvC)
  have hRK : ‖RK (RC x) - RK (RC y)‖ ≤ ‖RC x - RC y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_reflectOp_hilbertProjection K hneK hcompK hconvK).dist_le_mul (RC x) (RC y)
  have hRC : ‖RC x - RC y‖ ≤ ‖x - y‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_reflectOp_hilbertProjection C hneC hcompC hconvC).dist_le_mul x y
  have hsplit : drStepOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
      (GameTheory.hilbertProjection C hneC hcompC hconvC) x -
      drStepOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
        (GameTheory.hilbertProjection C hneC hcompC hconvC) y =
      (1 / 2 : ℝ) • ((x - y) + (RK (RC x) - RK (RC y))) := by
    rw [drStepOp_apply, drStepOp_apply]
    module
  rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖(x - y) + (RK (RC x) - RK (RC y))‖
      ≤ (1 / 2 : ℝ) * (‖x - y‖ + ‖RK (RC x) - RK (RC y)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (‖x - y‖ + ‖x - y‖) := by linarith
    _ = ‖x - y‖ := by ring

private lemma drStepOp_fejer_step_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K C : Set E) (hneK : K.Nonempty) (hcompK : IsComplete K) (hconvK : Convex ℝ K)
    (hneC : C.Nonempty) (hcompC : IsComplete C) (hconvC : Convex ℝ C) {z zStar : E}
    (hzStar : zStar ∈ Function.fixedPoints
      (drStepOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
        (GameTheory.hilbertProjection C hneC hcompC hconvC))) :
    ‖drStepOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
        (GameTheory.hilbertProjection C hneC hcompC hconvC) z - zStar‖ ^ 2 +
      ‖z - drStepOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
        (GameTheory.hilbertProjection C hneC hcompC hconvC) z‖ ^ 2 ≤
      ‖z - zStar‖ ^ 2 := by
  set T := drStepOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
    (GameTheory.hilbertProjection C hneC hcompC hconvC)
  set RK := reflectOp (GameTheory.hilbertProjection K hneK hcompK hconvK)
  set RC := reflectOp (GameTheory.hilbertProjection C hneC hcompC hconvC)
  have hTzStar : T zStar = zStar := Function.mem_fixedPoints_iff.mp hzStar
  have hRzStar : RK (RC zStar) = zStar := by
    have h2 : (2 : ℝ) • T zStar = zStar + RK (RC zStar) := by
      change (2 : ℝ) • ((1 / 2 : ℝ) • (zStar + RK (RC zStar))) = zStar + RK (RC zStar)
      module
    rw [hTzStar, two_smul] at h2
    exact add_left_cancel h2.symm
  have hR_lip : ‖RK (RC z) - RK (RC zStar)‖ ≤ ‖z - zStar‖ := by
    have h1 : ‖RK (RC z) - RK (RC zStar)‖ ≤ ‖RC z - RC zStar‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        (lipschitzWith_one_reflectOp_hilbertProjection K hneK hcompK hconvK).dist_le_mul
          (RC z) (RC zStar)
    have h2 : ‖RC z - RC zStar‖ ≤ ‖z - zStar‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        (lipschitzWith_one_reflectOp_hilbertProjection C hneC hcompC hconvC).dist_le_mul z zStar
    exact h1.trans h2
  set u : E := z - zStar
  set v : E := RK (RC z) - RK (RC zStar)
  have hTz : T z - zStar = (1 / 2 : ℝ) • (u + v) := by
    have h1 : T z - T zStar = (1 / 2 : ℝ) • (u + v) := by
      change (1 / 2 : ℝ) • (z + RK (RC z)) - (1 / 2 : ℝ) • (zStar + RK (RC zStar)) =
        (1 / 2 : ℝ) • ((z - zStar) + (RK (RC z) - RK (RC zStar)))
      module
    rwa [hTzStar] at h1
  have hres : z - T z = (1 / 2 : ℝ) • (u - v) := by
    change z - (1 / 2 : ℝ) • (z + RK (RC z)) =
      (1 / 2 : ℝ) • ((z - zStar) - (RK (RC z) - RK (RC zStar)))
    rw [hRzStar]
    module
  have hv_sq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hR_lip 2
  rw [hTz, hres, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
  clear_value u v
  rw [norm_add_sq_real, norm_sub_sq_real]
  nlinarith

/-- **Fejér monotonicity identity for Douglas–Rachford splitting**: for Hilbert projections onto
nonempty closed convex sets `K, C` in a complete real inner product space and any fixed point
`zStar` of `drStepOp`, `‖Z_{k+1} - zStar‖² + ‖X_k - Y_k‖² ≤ ‖Z_k - zStar‖²`. -/
theorem dr_fejer_monotone_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K C : Set E) (hneK : K.Nonempty) (hclosedK : IsClosed K)
    (hconvK : Convex ℝ K) (hneC : C.Nonempty) (hclosedC : IsClosed C) (hconvC : Convex ℝ C)
    (Z₀ : E) {zStar : E}
    (hzStar : zStar ∈ Function.fixedPoints
      (drStepOp (GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK)
        (GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC)))
    (k : ℕ) :
    let projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK
    let projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC
    ‖drZ projK projC Z₀ (k + 1) - zStar‖ ^ 2 +
        ‖drX projK projC Z₀ k - drY projK projC Z₀ k‖ ^ 2 ≤
      ‖drZ projK projC Z₀ k - zStar‖ ^ 2 := by
  dsimp only
  set projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK
  set projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC
  have hstep := drStepOp_fejer_step_sq K C hneK hclosedK.isComplete hconvK
    hneC hclosedC.isComplete hconvC hzStar (z := drZ projK projC Z₀ k)
  change ‖drZ projK projC Z₀ (k + 1) - zStar‖ ^ 2 +
      ‖drZ projK projC Z₀ k - drZ projK projC Z₀ (k + 1)‖ ^ 2 ≤
    ‖drZ projK projC Z₀ k - zStar‖ ^ 2 at hstep
  have hres : drZ projK projC Z₀ k - drZ projK projC Z₀ (k + 1) =
      -(drX projK projC Z₀ k - drY projK projC Z₀ k) := by
    rw [← drZ_succ_sub_drZ_eq]
    abel
  rw [hres, norm_neg] at hstep
  exact hstep

/-- Distance from `Z_k` to any fixed point `zStar` of `drStepOp` is antitone in `k`. -/
theorem dr_norm_sub_fixedPoint_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K C : Set E) (hneK : K.Nonempty) (hclosedK : IsClosed K)
    (hconvK : Convex ℝ K) (hneC : C.Nonempty) (hclosedC : IsClosed C) (hconvC : Convex ℝ C)
    (Z₀ : E) {zStar : E}
    (hzStar : zStar ∈ Function.fixedPoints
      (drStepOp (GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK)
        (GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC))) :
    let projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK
    let projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC
    Antitone (fun k ↦ ‖drZ projK projC Z₀ k - zStar‖) := by
  dsimp only
  set projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK
  set projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hsq := dr_fejer_monotone_sq K C hneK hclosedK hconvK hneC hclosedC hconvC Z₀ hzStar k
  dsimp only at hsq
  have hle : ‖drZ projK projC Z₀ (k + 1) - zStar‖ ^ 2 ≤ ‖drZ projK projC Z₀ k - zStar‖ ^ 2 := by
    nlinarith [sq_nonneg ‖drX projK projC Z₀ k - drY projK projC Z₀ k‖]
  nlinarith [norm_nonneg (drZ projK projC Z₀ (k + 1) - zStar),
    norm_nonneg (drZ projK projC Z₀ k - zStar)]

/-- The primal-shadow residual `‖X_k - Y_k‖` of Douglas–Rachford splitting is antitone in `k`. -/
theorem dr_residual_antitone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K C : Set E) (hneK : K.Nonempty) (hclosedK : IsClosed K)
    (hconvK : Convex ℝ K) (hneC : C.Nonempty) (hclosedC : IsClosed C) (hconvC : Convex ℝ C)
    (Z₀ : E) :
    let projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK
    let projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC
    Antitone (fun k ↦ ‖drX projK projC Z₀ k - drY projK projC Z₀ k‖) := by
  dsimp only
  set projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete hconvK
  set projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete hconvC
  set T := drStepOp projK projC
  set RK := reflectOp projK
  set RC := reflectOp projC
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [← drZ_succ_sub_drZ_eq, ← drZ_succ_sub_drZ_eq, drZ_succ, drZ_succ]
  set z := drZ projK projC Z₀ k
  have hRK : ‖RK (RC (T z)) - RK (RC z)‖ ≤ ‖RC (T z) - RC z‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_reflectOp_hilbertProjection K hneK hclosedK.isComplete hconvK).dist_le_mul
        (RC (T z)) (RC z)
  have hRC : ‖RC (T z) - RC z‖ ≤ ‖T z - z‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_reflectOp_hilbertProjection C hneC hclosedC.isComplete hconvC).dist_le_mul
        (T z) z
  have hsplit : T (T z) - T z = (1 / 2 : ℝ) • ((T z - z) + (RK (RC (T z)) - RK (RC z))) := by
    change (1 / 2 : ℝ) • (T z + RK (RC (T z))) - (1 / 2 : ℝ) • (z + RK (RC z)) =
      (1 / 2 : ℝ) • ((T z - z) + (RK (RC (T z)) - RK (RC z)))
    module
  rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖(T z - z) + (RK (RC (T z)) - RK (RC z))‖
      ≤ (1 / 2 : ℝ) * (‖T z - z‖ + ‖RK (RC (T z)) - RK (RC z)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (‖T z - z‖ + ‖T z - z‖) := by linarith [hRK.trans hRC]
    _ = ‖T z - z‖ := by ring

end DouglasRachfordHilbert

section ADMMAndEquivalence

/-- Single ADMM update equation (16) mapping `(X_k, Y_k, U_k)` to `(X_{k+1}, Y_{k+1}, U_{k+1})`:
`X_{k+1} = P_C(Y_k - U_k)`, `Y_{k+1} = P_K(X_{k+1} + U_k)`,
`U_{k+1} = U_k + X_{k+1} - Y_{k+1}`. -/
@[nolint defsWithUnderscore]
def admmStep {E : Type*} [AddCommGroup E] (projK projC : E → E) (s : E × E × E) :
    E × E × E :=
  let X' := projC (s.2.1 - s.2.2)
  let Y' := projK (X' + s.2.2)
  let U' := s.2.2 + X' - Y'
  (X', Y', U')

/-- Definitional unfolding of `admmStep`. -/
theorem admmStep_def {E : Type*} [AddCommGroup E] (projK projC : E → E) :
    admmStep projK projC = fun s ↦
      let X' := projC (s.2.1 - s.2.2)
      let Y' := projK (X' + s.2.2)
      (X', Y', s.2.2 + X' - Y') := by
  rfl

/-- Application rule for `admmStep`. -/
@[simp, grind =]
theorem admmStep_apply {E : Type*} [AddCommGroup E] (projK projC : E → E) (X Y U : E) :
    admmStep projK projC (X, Y, U) =
      (projC (Y - U), projK (projC (Y - U) + U),
        U + projC (Y - U) - projK (projC (Y - U) + U)) := by
  rfl

/-- Trajectory `(X_k, Y_k, U_k)` of consensus ADMM equation (16) starting at `(X₀, Y₀, U₀)`. -/
@[nolint defsWithUnderscore]
def admmState {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) :
    ℕ → E × E × E
  | 0 => (X₀, Y₀, U₀)
  | k + 1 => admmStep projK projC (admmState projK projC X₀ Y₀ U₀ k)

/-- First primal iterate `X_k` of ADMM equation (16). -/
@[nolint defsWithUnderscore]
def admmX {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) (k : ℕ) : E :=
  (admmState projK projC X₀ Y₀ U₀ k).1

/-- Second primal iterate `Y_k` of ADMM equation (16). -/
@[nolint defsWithUnderscore]
def admmY {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) (k : ℕ) : E :=
  (admmState projK projC X₀ Y₀ U₀ k).2.1

/-- Scaled dual iterate `U_k` of ADMM equation (16). -/
@[nolint defsWithUnderscore]
def admmU {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) (k : ℕ) : E :=
  (admmState projK projC X₀ Y₀ U₀ k).2.2

/-- Initial value `X_0 = X₀` for `admmX`. -/
@[simp, grind =]
theorem admmX_zero {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) :
    admmX projK projC X₀ Y₀ U₀ 0 = X₀ := by
  rfl

/-- Initial value `Y_0 = Y₀` for `admmY`. -/
@[simp, grind =]
theorem admmY_zero {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) :
    admmY projK projC X₀ Y₀ U₀ 0 = Y₀ := by
  rfl

/-- Initial value `U_0 = U₀` for `admmU`. -/
@[simp, grind =]
theorem admmU_zero {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) :
    admmU projK projC X₀ Y₀ U₀ 0 = U₀ := by
  rfl

/-- Update rule `X_{k+1} = P_C(Y_k - U_k)` for `admmX`. -/
@[simp, grind =]
theorem admmX_succ {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) (k : ℕ) :
    admmX projK projC X₀ Y₀ U₀ (k + 1) =
      projC (admmY projK projC X₀ Y₀ U₀ k - admmU projK projC X₀ Y₀ U₀ k) := by
  rfl

/-- Update rule `Y_{k+1} = P_K(X_{k+1} + U_k)` for `admmY`. -/
@[simp, grind =]
theorem admmY_succ {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) (k : ℕ) :
    admmY projK projC X₀ Y₀ U₀ (k + 1) =
      projK (admmX projK projC X₀ Y₀ U₀ (k + 1) + admmU projK projC X₀ Y₀ U₀ k) := by
  rfl

/-- Update rule `U_{k+1} = U_k + X_{k+1} - Y_{k+1}` for `admmU`. -/
@[simp, grind =]
theorem admmU_succ {E : Type*} [AddCommGroup E] (projK projC : E → E) (X₀ Y₀ U₀ : E) (k : ℕ) :
    admmU projK projC X₀ Y₀ U₀ (k + 1) =
      admmU projK projC X₀ Y₀ U₀ k + admmX projK projC X₀ Y₀ U₀ (k + 1) -
        admmY projK projC X₀ Y₀ U₀ (k + 1) := by
  rfl

/-- Proximal characterization of the `{0, ∞}` indicator of a nonempty complete convex set `S`:
for every penalty parameter `ρ > 0` and target `v : E`, `p ∈ S` minimizes `(ρ / 2) ‖x - v‖²`
over `x ∈ S` if and only if `p = GameTheory.hilbertProjection S ... v`, independent of `ρ`. -/
theorem prox_indicator_eq_hilbertProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Set E) (hne : S.Nonempty) (hcomp : IsComplete S)
    (hconv : Convex ℝ S) {ρ : ℝ} (hρ : 0 < ρ) (v : E) {p : E} (hp : p ∈ S) :
    (∀ x ∈ S, (ρ / 2) * ‖p - v‖ ^ 2 ≤ (ρ / 2) * ‖x - v‖ ^ 2) ↔
      p = GameTheory.hilbertProjection S hne hcomp hconv v := by
  have hhalf : 0 < ρ / 2 := half_pos hρ
  constructor
  · intro hmin
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨hp, fun y hy ↦ ?_⟩
    by_contra hpos
    push Not at hpos
    set t : ℝ := min 1 (inner ℝ (v - p) (y - p) / ‖y - p‖ ^ 2)
    have hy_ne : y - p ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    have hynorm_pos : 0 < ‖y - p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy_ne)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hynorm_pos)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ inner ℝ (v - p) (y - p) / ‖y - p‖ ^ 2 := min_le_right _ _
    set xt : E := (1 - t) • p + t • y
    have hxt_mem : xt ∈ S := hconv hp hy (by linarith) ht_pos.le (by ring)
    have hxt_sub : xt - v = (p - v) + t • (y - p) := by
      dsimp only [xt]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm_lt : ‖xt - v‖ ^ 2 < ‖p - v‖ ^ 2 := by
      rw [hxt_sub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
        real_inner_smul_right]
      have hcomm : inner ℝ (p - v) (y - p) = -inner ℝ (v - p) (y - p) := by
        rw [show p - v = -(v - p) by abel, inner_neg_left]
      have hmul : t * ‖y - p‖ ^ 2 ≤ inner ℝ (v - p) (y - p) :=
        (le_div_iff₀ hynorm_pos).mp ht_le_div
      rw [hcomm]
      nlinarith
    have hmul_lt := mul_lt_mul_of_pos_left hnorm_lt hhalf
    linarith [hmin xt hxt_mem]
  · rintro rfl x hx
    refine mul_le_mul_of_nonneg_left ?_ hhalf.le
    have hdist : dist v (GameTheory.hilbertProjection S hne hcomp hconv v) ≤ dist v x :=
      (isNearestPointProj_hilbertProjection S hne hcomp hconv).dist_le v hx
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev v, norm_sub_rev v x] at hdist
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2

/-- **Penalty-parameter invariance of feasibility ADMM** (Subsection B.2): for any penalty
parameter `ρ > 0`, unscaled dual iterates `Λ_k` starting at `Λ_0 = ρ • U_0` and evolving via
`X'_{k+1} = P_C(Y'_k - ρ⁻¹ • Λ_k)`, `Y'_{k+1} = P_K(X'_{k+1} + ρ⁻¹ • Λ_k)`,
`Λ_{k+1} = Λ_k + ρ • (X'_{k+1} - Y'_{k+1})` produce the exact same iterates as parameter-free
ADMM equation (16), with `ρ⁻¹ • Λ_k = U_k`. -/
theorem admm_penalty_invariance {E : Type*} [AddCommGroup E] [Module ℝ E]
    (projK projC : E → E) (X₀ Y₀ U₀ : E) {ρ : ℝ} (hρ : 0 < ρ)
    (X' Y' Λ : ℕ → E)
    (hX₀ : X' 0 = X₀) (hY₀ : Y' 0 = Y₀) (hΛ₀ : Λ 0 = ρ • U₀)
    (hX_step : ∀ k, X' (k + 1) = projC (Y' k - ρ⁻¹ • Λ k))
    (hY_step : ∀ k, Y' (k + 1) = projK (X' (k + 1) + ρ⁻¹ • Λ k))
    (hΛ_step : ∀ k, Λ (k + 1) = Λ k + ρ • (X' (k + 1) - Y' (k + 1))) (k : ℕ) :
    X' k = admmX projK projC X₀ Y₀ U₀ k ∧
      Y' k = admmY projK projC X₀ Y₀ U₀ k ∧
      ρ⁻¹ • Λ k = admmU projK projC X₀ Y₀ U₀ k := by
  induction k with
  | zero =>
    refine ⟨hX₀, hY₀, ?_⟩
    rw [hΛ₀, inv_smul_smul₀ hρ.ne', admmU_zero]
  | succ k ih =>
    rcases ih with ⟨ihX, ihY, ihU⟩
    have hX1 : X' (k + 1) = admmX projK projC X₀ Y₀ U₀ (k + 1) := by
      rw [hX_step, ihY, ihU, admmX_succ]
    have hY1 : Y' (k + 1) = admmY projK projC X₀ Y₀ U₀ (k + 1) := by
      rw [hY_step, hX1, ihU, admmY_succ]
    have hU1 : ρ⁻¹ • Λ (k + 1) = admmU projK projC X₀ Y₀ U₀ (k + 1) := by
      rw [hΛ_step, smul_add, inv_smul_smul₀ hρ.ne', ihU, hX1, hY1, admmU_succ]
      abel
    exact ⟨hX1, hY1, hU1⟩

/-- **Exact equivalence between ADMM and Douglas–Rachford splitting on the swapped/dual pair
`(projC, projK)`**: when `projK (Y₀ + U₀) = Y₀` (which holds after the first `Y`-update), setting
`Z₀ := Y₀ + U₀` identifies `admmY k`, `admmX (k + 1)`, and `admmU k` with `drY projC projK Z₀ k`,
`drX projC projK Z₀ k`, and `drZ projC projK Z₀ k - drY projC projK Z₀ k` for all `k : ℕ`. -/
theorem admm_eq_dual_dr_of_init {E : Type*} [AddCommGroup E] [Module ℝ E]
    (projK projC : E → E) (X₀ Y₀ U₀ : E) (hY₀ : projK (Y₀ + U₀) = Y₀) (k : ℕ) :
    admmY projK projC X₀ Y₀ U₀ k = drY projC projK (Y₀ + U₀) k ∧
      admmX projK projC X₀ Y₀ U₀ (k + 1) = drX projC projK (Y₀ + U₀) k ∧
      admmU projK projC X₀ Y₀ U₀ k =
        drZ projC projK (Y₀ + U₀) k - drY projC projK (Y₀ + U₀) k := by
  suffices h : ∀ n : ℕ,
      admmY projK projC X₀ Y₀ U₀ n = drY projC projK (Y₀ + U₀) n ∧
      admmU projK projC X₀ Y₀ U₀ n =
        drZ projC projK (Y₀ + U₀) n - drY projC projK (Y₀ + U₀) n by
    refine ⟨(h k).1, ?_, (h k).2⟩
    rw [admmX_succ, (h k).1, (h k).2, drX_def]
    congr 1
    rw [two_smul]
    abel
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [admmY_zero, drY_def, drZ_zero, hY₀]
    · rw [admmU_zero, drZ_zero, drY_def, drZ_zero, hY₀, add_sub_cancel_left]
  | succ n ih =>
    have hX1 : admmX projK projC X₀ Y₀ U₀ (n + 1) = drX projC projK (Y₀ + U₀) n := by
      rw [admmX_succ, ih.1, ih.2, drX_def]
      congr 1
      rw [two_smul]
      abel
    have hZ1 : admmX projK projC X₀ Y₀ U₀ (n + 1) + admmU projK projC X₀ Y₀ U₀ n =
        drZ projC projK (Y₀ + U₀) (n + 1) := by
      rw [hX1, ih.2, drZ_succ_eq]
      abel
    have hY1 : admmY projK projC X₀ Y₀ U₀ (n + 1) = drY projC projK (Y₀ + U₀) (n + 1) := by
      rw [admmY_succ, hZ1, drY_def]
    refine ⟨hY1, ?_⟩
    rw [admmU_succ, hY1, ← hZ1]
    abel

/-- **Unconditional shifted equivalence between ADMM and dual DR**: for arbitrary initial
`(X₀, Y₀, U₀)`, setting `Z₁ := admmX projK projC X₀ Y₀ U₀ 1 + U₀`, the shifted ADMM sequence
`(admmX (k + 2), admmY (k + 1), admmU (k + 1))` coincides for every `k : ℕ` with the dual DR
iterates `(drX projC projK Z₁ k, drY projC projK Z₁ k, drZ projC projK Z₁ k - drY projC projK Z₁ k)`
for all `k : ℕ`. -/
theorem admm_eq_dual_dr_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (projK projC : E → E) (X₀ Y₀ U₀ : E) (k : ℕ) :
    let Z₁ := admmX projK projC X₀ Y₀ U₀ 1 + U₀
    admmY projK projC X₀ Y₀ U₀ (k + 1) = drY projC projK Z₁ k ∧
      admmX projK projC X₀ Y₀ U₀ (k + 2) = drX projC projK Z₁ k ∧
      admmU projK projC X₀ Y₀ U₀ (k + 1) = drZ projC projK Z₁ k - drY projC projK Z₁ k := by
  dsimp only
  set X₁ := admmX projK projC X₀ Y₀ U₀ 1
  set Y₁ := admmY projK projC X₀ Y₀ U₀ 1
  set U₁ := admmU projK projC X₀ Y₀ U₀ 1
  have hsum : Y₁ + U₁ = X₁ + U₀ := by
    dsimp only [Y₁, U₁]
    rw [admmU_succ, admmU_zero]
    abel
  have hinit : projK (Y₁ + U₁) = Y₁ := by
    rw [hsum]
    rfl
  have hshift : ∀ m : ℕ, admmState projK projC X₀ Y₀ U₀ (m + 1) =
      admmState projK projC X₁ Y₁ U₁ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [admmState, ihm, admmState]
  have hmain := admm_eq_dual_dr_of_init projK projC X₁ Y₁ U₁ hinit k
  rw [hsum] at hmain
  refine ⟨?_, ?_, ?_⟩
  · change (admmState projK projC X₀ Y₀ U₀ (k + 1)).2.1 = _
    rw [hshift k]
    exact hmain.1
  · change (admmState projK projC X₀ Y₀ U₀ (k + 2)).1 = _
    rw [hshift (k + 1)]
    exact hmain.2.1
  · change (admmState projK projC X₀ Y₀ U₀ (k + 1)).2.2 = _
    rw [hshift k]
    exact hmain.2.2

/-- **Reduction of Douglas–Rachford splitting to Alternating Projections when the offset
`Z_k - Y_k` vanishes**: if `drZ projK projC Z₀ k - drY projK projC Z₀ k = 0` for all `k`, then
`drZ projK projC Z₀ k = apA projK projC Z₀ k` and `drY projK projC Z₀ k = apX projK projC Z₀ k`. -/
theorem dr_reduces_to_ap_of_offset_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (projK projC : E → E) (Z₀ : E)
    (hoff : ∀ k : ℕ, drZ projK projC Z₀ k - drY projK projC Z₀ k = 0) (k : ℕ) :
    drZ projK projC Z₀ k = apA projK projC Z₀ k ∧
      drY projK projC Z₀ k = apX projK projC Z₀ k := by
  suffices hZ : ∀ n : ℕ, drZ projK projC Z₀ n = apA projK projC Z₀ n by
    exact ⟨hZ k, by rw [drY_def, apX_def, hZ k]⟩
  intro n
  induction n with
  | zero => rw [drZ_zero, apA_zero]
  | succ n ih =>
    have hYZ : drY projK projC Z₀ n = drZ projK projC Z₀ n :=
      (sub_eq_zero.mp (hoff n)).symm
    have hX : drX projK projC Z₀ n = projK (projC (drZ projK projC Z₀ n)) := by
      rw [drX_def, drY_def]
      congr 1
      have hproj : projC (drZ projK projC Z₀ n) = drZ projK projC Z₀ n := hYZ
      rw [two_smul, hproj, add_sub_cancel_right]
    rw [drZ_succ_eq, hX, hYZ, add_sub_cancel, apA_succ, apX_def, ih]

/-- **Reduction of ADMM to Alternating Projections when the dual offset `U_k` vanishes**: if
`admmU projK projC X₀ Y₀ U₀ k = 0` for all `k`, then
`admmY projK projC X₀ Y₀ U₀ k = apA projK projC Y₀ k` and
`admmX projK projC X₀ Y₀ U₀ (k + 1) = apX projK projC Y₀ k`. -/
theorem admm_reduces_to_ap_of_dual_offset_zero {E : Type*} [AddCommGroup E]
    (projK projC : E → E) (X₀ Y₀ U₀ : E)
    (hoff : ∀ k : ℕ, admmU projK projC X₀ Y₀ U₀ k = 0) (k : ℕ) :
    admmY projK projC X₀ Y₀ U₀ k = apA projK projC Y₀ k ∧
      admmX projK projC X₀ Y₀ U₀ (k + 1) = apX projK projC Y₀ k := by
  suffices hY : ∀ n : ℕ, admmY projK projC X₀ Y₀ U₀ n = apA projK projC Y₀ n by
    refine ⟨hY k, ?_⟩
    rw [admmX_succ, hoff k, sub_zero, hY k, apX_def]
  intro n
  induction n with
  | zero => rw [admmY_zero, apA_zero]
  | succ n ih =>
    rw [admmY_succ, admmX_succ, hoff n, sub_zero, add_zero, apA_succ, apX_def, ih]

end ADMMAndEquivalence

section NontrivialWitness

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

private def drWitnessK : Set Mat2 :=
  {X | X 0 0 = 1 ∧ X 1 0 = 0}

private def drWitnessC : Set Mat2 :=
  {X | X 0 0 = X 0 1}

private def projDrWitnessK (Z : Mat2) : Mat2 :=
  !![1, Z 0 1; 0, Z 1 1]

private noncomputable def projDrWitnessC (Z : Mat2) : Mat2 :=
  !![(Z 0 0 + Z 0 1) / 2, (Z 0 0 + Z 0 1) / 2; Z 1 0, Z 1 1]

private lemma drWitnessK_nonempty : drWitnessK.Nonempty :=
  ⟨!![1, 0; 0, 0], by simp [drWitnessK]⟩

private lemma drWitnessK_isClosed : IsClosed drWitnessK :=
  (isClosed_eq (continuous_id.matrix_elem 0 0) continuous_const).inter
    (isClosed_eq (continuous_id.matrix_elem 1 0) continuous_const)

private lemma drWitnessK_convex : Convex ℝ drWitnessK := by
  intro x hx y hy a b _ _ hab
  simp only [drWitnessK, Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *
  constructor <;> nlinarith

private lemma drWitnessC_nonempty : drWitnessC.Nonempty :=
  ⟨0, by simp [drWitnessC]⟩

private lemma drWitnessC_isClosed : IsClosed drWitnessC :=
  isClosed_eq (continuous_id.matrix_elem 0 0) (continuous_id.matrix_elem 0 1)

private lemma drWitnessC_convex : Convex ℝ drWitnessC := by
  intro x hx y hy a b _ _ hab
  simp only [drWitnessC, Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *
  rw [hx, hy]

private lemma hilbertProjection_drWitnessK (Z : Mat2) :
    GameTheory.hilbertProjection drWitnessK drWitnessK_nonempty drWitnessK_isClosed.isComplete
      (frobeniusConvex drWitnessK_convex) Z = projDrWitnessK Z := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨by simp [drWitnessK, projDrWitnessK], fun Y hY ↦ ?_⟩
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, projDrWitnessK,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rcases hY with ⟨hY00, hY10⟩
  rw [hY00, hY10]
  ring_nf
  exact le_rfl

private lemma hilbertProjection_drWitnessC (Z : Mat2) :
    GameTheory.hilbertProjection drWitnessC drWitnessC_nonempty drWitnessC_isClosed.isComplete
      (frobeniusConvex drWitnessC_convex) Z = projDrWitnessC Z := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨by simp [drWitnessC, projDrWitnessC], fun Y hY ↦ ?_⟩
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, projDrWitnessC,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hYeq : Y 0 0 = Y 0 1 := hY
  rw [hYeq]
  ring_nf
  exact le_rfl

private noncomputable def drWitnessCoord : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let p := drWitnessCoord k
    (1 + (p.1 - p.2) / 2, (p.1 + p.2) / 2)

private lemma drWitnessCoord_norm_sq (k : ℕ) :
    ((drWitnessCoord k).1 - 1) ^ 2 + ((drWitnessCoord k).2 - 1) ^ 2 = (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp [drWitnessCoord]
  | succ k ih =>
    simp only [drWitnessCoord, pow_succ]
    linarith [show ((1 + ((drWitnessCoord k).1 - (drWitnessCoord k).2) / 2) - 1) ^ 2 +
        (((drWitnessCoord k).1 + (drWitnessCoord k).2) / 2 - 1) ^ 2 =
      (((drWitnessCoord k).1 - 1) ^ 2 + ((drWitnessCoord k).2 - 1) ^ 2) * (1 / 2) by ring]

private lemma drWitness_drZ_eq (k : ℕ) :
    drZ projDrWitnessK projDrWitnessC !![(0 : ℝ), 1; 0, 2] k =
      !![(drWitnessCoord k).1, (drWitnessCoord k).2; 0, 2] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [drWitnessCoord]
  | succ k ih =>
    rw [drZ_succ, drStepOp_eq, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projDrWitnessK, projDrWitnessC, drWitnessCoord] <;> ring

private lemma drWitness_norm_mat2_top (a b : ℝ) :
    ‖(!![a, b; 0, 0] : Mat2)‖ = √(a ^ 2 + b ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Fin.sum_univ_two]

private lemma drWitness_tendsto_of_norm_sub_tendsto_zero (f : ℕ → Mat2) (X_star : Mat2)
    (hnorm : Filter.Tendsto (fun k ↦ ‖f k - X_star‖) Filter.atTop (𝓝 0)) :
    Filter.Tendsto f Filter.atTop (𝓝 X_star) := by
  have hpi : Filter.Tendsto (fun n (i : Fin 2) (j : Fin 2) ↦ f n i j) Filter.atTop
      (𝓝 fun i j ↦ X_star i j) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ Matrix.norm_apply_le_frobenius_norm (f n - X_star) i j) hnorm
  exact (continuous_matrixOf.mpr continuous_id).continuousAt.tendsto.comp hpi

/-- **Nontrivial `2 × 2` matrix witness for Douglas–Rachford splitting and ADMM**:
in `Matrix (Fin 2) (Fin 2) ℝ` under the Frobenius norm, for the affine subspace
`K = {X | X 0 0 = 1 ∧ X 1 0 = 0}`, the linear subspace `C = {X | X 0 0 = X 0 1}`, and
starting point `Z₀ = !![0, 1; 0, 2] ∉ K ∪ C`:
1. `Z_star = !![1, 1; 0, 2]` is a fixed point of `drStepOp projK projC` whose shadow
   `projC Z_star = Z_star` lies in `K ∩ C`;
2. `‖drZ projK projC Z₀ k - Z_star‖ = √((1 / 2) ^ k)` decays strictly geometrically with strict
   Fejér decrease `‖Z_{k+1} - Z_star‖ < ‖Z_k - Z_star‖` for all `k : ℕ`, and both `drZ` and the
   shadow `drY` converge to `Z_star ∈ K ∩ C`;
3. For `(X₀, Y₀, U₀) = (!![0, 0; 0, 2], !![1, 1; 0, 2], !![-1, 0; 0, 0])` with `U₀ ≠ 0` and
   `Y₀ + U₀ = Z₀`, consensus ADMM on `(projK, projC)` matches dual DR on `(projC, projK)`
   identically for every `k : ℕ`. -/
theorem dr_admm_nontrivial_fin_two_witness :
    let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {X | X 0 0 = 1 ∧ X 1 0 = 0}
    let C : Set (Matrix (Fin 2) (Fin 2) ℝ) := {X | X 0 0 = X 0 1}
    let Z₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 2]
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 2]
    let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 0]
    ∃ (hneK : K.Nonempty) (hclosedK : IsClosed K) (hconvK : Convex ℝ K)
      (hneC : C.Nonempty) (hclosedC : IsClosed C) (hconvC : Convex ℝ C),
      let projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete
        (frobeniusConvex hconvK)
      let projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete
        (frobeniusConvex hconvC)
      Z₀ ∉ K ∧
      Z₀ ∉ C ∧
      U₀ ≠ 0 ∧
      Y₀ + U₀ = Z₀ ∧
      ∃ Z_star ∈ Function.fixedPoints (drStepOp projK projC),
        projC Z_star ∈ K ∩ C ∧
        (∀ k : ℕ, ‖drZ projK projC Z₀ k - Z_star‖ = √((1 / 2 : ℝ) ^ k)) ∧
        (∀ k : ℕ, ‖drZ projK projC Z₀ (k + 1) - Z_star‖ < ‖drZ projK projC Z₀ k - Z_star‖) ∧
        Filter.Tendsto (drZ projK projC Z₀) Filter.atTop (𝓝 Z_star) ∧
        Filter.Tendsto (drY projK projC Z₀) Filter.atTop (𝓝 Z_star) ∧
        ∀ k : ℕ,
          admmY projK projC X₀ Y₀ U₀ k = drY projC projK Z₀ k ∧
          admmX projK projC X₀ Y₀ U₀ (k + 1) = drX projC projK Z₀ k ∧
          admmU projK projC X₀ Y₀ U₀ k = drZ projC projK Z₀ k - drY projC projK Z₀ k := by
  refine ⟨drWitnessK_nonempty, drWitnessK_isClosed, drWitnessK_convex,
    drWitnessC_nonempty, drWitnessC_isClosed, drWitnessC_convex, ?_⟩
  set projK := GameTheory.hilbertProjection drWitnessK drWitnessK_nonempty
    drWitnessK_isClosed.isComplete (frobeniusConvex drWitnessK_convex)
  set projC := GameTheory.hilbertProjection drWitnessC drWitnessC_nonempty
    drWitnessC_isClosed.isComplete (frobeniusConvex drWitnessC_convex)
  let Z₀ : Mat2 := !![0, 1; 0, 2]
  let X₀ : Mat2 := !![0, 0; 0, 2]
  let Y₀ : Mat2 := !![1, 1; 0, 2]
  let U₀ : Mat2 := !![-1, 0; 0, 0]
  have hprojK : projK = projDrWitnessK := funext hilbertProjection_drWitnessK
  have hprojC : projC = projDrWitnessC := funext hilbertProjection_drWitnessC
  have hnotK : Z₀ ∉ drWitnessK := by
    intro h
    exact zero_ne_one h.1
  have hnotC : Z₀ ∉ drWitnessC := by
    intro h
    have h01 : (0 : ℝ) = 1 := h
    exact zero_ne_one h01
  have hU₀ : U₀ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [U₀] at h00
  have hYU : Y₀ + U₀ = Z₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y₀, U₀, Z₀]
  let Z_star : Mat2 := !![1, 1; 0, 2]
  have hZstar_inter : Z_star ∈ drWitnessK ∩ drWitnessC := ⟨⟨rfl, rfl⟩, rfl⟩
  have hZstar_fix : Z_star ∈ Function.fixedPoints (drStepOp projK projC) :=
    mem_fixedPoints_drStepOp_of_mem_inter
      (isNearestPointProj_hilbertProjection_of_isClosed drWitnessK drWitnessK_nonempty
        drWitnessK_isClosed (frobeniusConvex drWitnessK_convex))
      (isNearestPointProj_hilbertProjection_of_isClosed drWitnessC drWitnessC_nonempty
        drWitnessC_isClosed (frobeniusConvex drWitnessC_convex))
      hZstar_inter
  have hZstar_shadow : projC Z_star ∈ drWitnessK ∩ drWitnessC :=
    projC_mem_inter_of_mem_fixedPoints_drStepOp
      (isNearestPointProj_hilbertProjection_of_isClosed drWitnessK drWitnessK_nonempty
        drWitnessK_isClosed (frobeniusConvex drWitnessK_convex))
      (isNearestPointProj_hilbertProjection_of_isClosed drWitnessC drWitnessC_nonempty
        drWitnessC_isClosed (frobeniusConvex drWitnessC_convex))
      hZstar_fix
  have hnorm_drZ : ∀ k : ℕ, ‖drZ projK projC Z₀ k - Z_star‖ = √((1 / 2 : ℝ) ^ k) := by
    intro k
    rw [hprojK, hprojC, drWitness_drZ_eq k]
    have hdiff : (!![(drWitnessCoord k).1, (drWitnessCoord k).2; 0, 2] : Mat2) - Z_star =
        !![(drWitnessCoord k).1 - 1, (drWitnessCoord k).2 - 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Z_star]
    rw [hdiff, drWitness_norm_mat2_top]
    have hcoord := drWitnessCoord_norm_sq k
    norm_num at hcoord
    rw [hcoord]
  have hstrict : ∀ k : ℕ,
      ‖drZ projK projC Z₀ (k + 1) - Z_star‖ < ‖drZ projK projC Z₀ k - Z_star‖ := by
    intro k
    rw [hnorm_drZ (k + 1), hnorm_drZ k]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [pow_succ]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlimZ : Filter.Tendsto (drZ projK projC Z₀) Filter.atTop (𝓝 Z_star) := by
    refine drWitness_tendsto_of_norm_sub_tendsto_zero (drZ projK projC Z₀) Z_star ?_
    simp_rw [hnorm_drZ]
    have hsqrt_lim : Filter.Tendsto (fun k : ℕ ↦ √((1 / 2 : ℝ) ^ k)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hpow_lim
    exact hsqrt_lim
  have hlimY : Filter.Tendsto (drY projK projC Z₀) Filter.atTop (𝓝 Z_star) := by
    have hprojC_Zstar : projC Z_star = Z_star := by
      rw [hprojC]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [projDrWitnessC, Z_star]
    rw [← hprojC_Zstar]
    exact (GameTheory.continuous_hilbertProjection drWitnessC drWitnessC_nonempty
      drWitnessC_isClosed.isComplete (frobeniusConvex drWitnessC_convex)).continuousAt.tendsto.comp
      hlimZ
  have hinitK : projK (Y₀ + U₀) = Y₀ := by
    rw [hYU, hprojK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projDrWitnessK, Z₀, Y₀]
  have hadmm : ∀ k : ℕ,
      admmY projK projC X₀ Y₀ U₀ k = drY projC projK Z₀ k ∧
      admmX projK projC X₀ Y₀ U₀ (k + 1) = drX projC projK Z₀ k ∧
      admmU projK projC X₀ Y₀ U₀ k = drZ projC projK Z₀ k - drY projC projK Z₀ k := by
    intro k
    have h := admm_eq_dual_dr_of_init projK projC X₀ Y₀ U₀ hinitK k
    rwa [hYU] at h
  exact ⟨hnotK, hnotC, hU₀, hYU, Z_star, hZstar_fix, hZstar_shadow, hnorm_drZ, hstrict,
    hlimZ, hlimY, hadmm⟩

end NontrivialWitness

end Papers.arxiv_2607_09254
