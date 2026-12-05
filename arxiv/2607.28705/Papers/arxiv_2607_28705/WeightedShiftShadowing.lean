module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu and Guting Wang,
   "Shadowing and metric expansivity on Fréchet spaces", arXiv:2607.28705 (staged 2026-07-30),
   https://arxiv.org/abs/2607.28705. Original paper copyright (c) 2026 Xinxing Wu and Guting Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, lemmas, theorems, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Shadowing

/-!
# Linear Shadowing for Bilateral Weighted Shifts on `ℤ → 𝕜`

This module formalizes linear shadowing for bilateral weighted forward shifts on the product
sequence space `ℤ → 𝕜` over a nontrivially normed scalar field `𝕜`. All declarations reside in
`namespace Papers.arxiv_2607_28705`.

- Coordinate-supremum seminorms `shiftSeminorm 𝕜 m` (`p_m(x) = max_{|j| ≤ m} ‖x_j‖`), their
  monotonicity and directedness, and generation of the product topology on `ℤ → 𝕜`
  (`withSeminorms_shiftSeminorm`, `mem_nhds_zero_int_pi_iff`).
- The bilateral weighted forward shift `weightedForwardShift w hw : (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜)` for an
  arbitrary two-sided sequence `w : ℤ → 𝕜` of nonzero scalars without boundedness assumptions on
  `w` or `w⁻¹`.
- Consecutive weight products `weightProd` and exact coordinatewise formulas for positive and
  negative integer iterates (`weightedForwardShift_pow_apply`,
  `weightedForwardShift_neg_zpow_apply`).
- The unconditional linear shadowing theorem `hasLinearShadowing_weightedForwardShift`, showing that
  every bilateral weighted forward shift with nonzero weights on `ℤ → 𝕜` has the linear shadowing
  property (`Dynamics.HasLinearShadowing`), together with Fréchet-space and unbounded-weight
  witnesses on `ℝ` and `ℂ`.

## Main declarations

- `Papers.arxiv_2607_28705.shiftSeminorm`, `Papers.arxiv_2607_28705.shiftSeminorm_def`,
  `Papers.arxiv_2607_28705.norm_apply_le_shiftSeminorm`,
  `Papers.arxiv_2607_28705.shiftSeminorm_le_iff`,
  `Papers.arxiv_2607_28705.shiftSeminorm_lt_iff`,
  `Papers.arxiv_2607_28705.monotone_shiftSeminorm`,
  `Papers.arxiv_2607_28705.isDirectedSeminormFamily_shiftSeminorm`,
  `Papers.arxiv_2607_28705.withSeminorms_shiftSeminorm`,
  `Papers.arxiv_2607_28705.mem_nhds_zero_int_pi_iff`: coordinate-supremum seminorms `p_m` and the
  seminorm neighborhood base of `0` on `ℤ → 𝕜`.
- `Papers.arxiv_2607_28705.weightedForwardShift`,
  `Papers.arxiv_2607_28705.weightedForwardShift_def`,
  `Papers.arxiv_2607_28705.weightedForwardShift_apply`,
  `Papers.arxiv_2607_28705.weightedForwardShift_symm_apply`: the bilateral weighted forward
  shift `F_w` as a continuous linear automorphism of `ℤ → 𝕜`.
- `Papers.arxiv_2607_28705.weightProd`, `Papers.arxiv_2607_28705.weightProd_def`,
  `Papers.arxiv_2607_28705.weightProd_zero`, `Papers.arxiv_2607_28705.weightProd_succ`,
  `Papers.arxiv_2607_28705.weightProd_ne_zero`,
  `Papers.arxiv_2607_28705.weightedForwardShift_pow_apply`,
  `Papers.arxiv_2607_28705.weightedForwardShift_neg_zpow_apply`: weight products `W_i(n)` and
  two-sided iterate formulas for `F_w`.
- `Papers.arxiv_2607_28705.hasLinearShadowing_weightedForwardShift`: every bilateral weighted
  forward shift with nonzero weights on `ℤ → 𝕜` has the linear shadowing property.
- `Papers.arxiv_2607_28705.isFrechetSpace_int_fun`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_twoPowShift_real`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_twoPowShift_complex`,
  `Papers.arxiv_2607_28705.exists_unbounded_weightedForwardShift_hasLinearShadowing`:
  Fréchet-space and concrete unbounded-weight shadowing witnesses.

## Source correspondence

Corresponds to `JFA-2026-01R1-AMS-submission.tex`
(`arXiv:2607.28705`, staged 2026-07-30):

- `Sec:omega-shadowing`: module scope on linear shadowing for bilateral weighted shifts on
  `ℤ → 𝕜`.
- `eq:local_base_0`: `Papers.arxiv_2607_28705.shiftSeminorm`,
  `Papers.arxiv_2607_28705.shiftSeminorm_def`,
  `Papers.arxiv_2607_28705.norm_apply_le_shiftSeminorm`,
  `Papers.arxiv_2607_28705.shiftSeminorm_le_iff`,
  `Papers.arxiv_2607_28705.shiftSeminorm_lt_iff`,
  `Papers.arxiv_2607_28705.monotone_shiftSeminorm`,
  `Papers.arxiv_2607_28705.isDirectedSeminormFamily_shiftSeminorm`,
  `Papers.arxiv_2607_28705.withSeminorms_shiftSeminorm`,
  `Papers.arxiv_2607_28705.mem_nhds_zero_int_pi_iff`.
- `eq:Def-bilateral_weighted_forward_shift`: `Papers.arxiv_2607_28705.weightedForwardShift`,
  `Papers.arxiv_2607_28705.weightedForwardShift_def`,
  `Papers.arxiv_2607_28705.weightedForwardShift_apply`,
  `Papers.arxiv_2607_28705.weightedForwardShift_symm_apply`.
- `eq:Iteration_Formula`: `Papers.arxiv_2607_28705.weightProd`,
  `Papers.arxiv_2607_28705.weightProd_def`, `Papers.arxiv_2607_28705.weightProd_zero`,
  `Papers.arxiv_2607_28705.weightProd_succ`, `Papers.arxiv_2607_28705.weightProd_ne_zero`,
  `Papers.arxiv_2607_28705.weightedForwardShift_pow_apply`,
  `Papers.arxiv_2607_28705.weightedForwardShift_neg_zpow_apply`.
- `thm:omega-weighted-shift-shadowing`:
  `Papers.arxiv_2607_28705.hasLinearShadowing_weightedForwardShift`,
  `Papers.arxiv_2607_28705.isFrechetSpace_int_fun`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_twoPowShift_real`,
  `Papers.arxiv_2607_28705.hasLinearShadowing_twoPowShift_complex`,
  `Papers.arxiv_2607_28705.exists_unbounded_weightedForwardShift_hasLinearShadowing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_28705

open Dynamics Filter Topology
open scoped NNReal

/-! ### Coordinate-supremum seminorms on `ℤ → 𝕜` -/

section ShiftSeminorm

/-- The `m`-th coordinate-supremum seminorm `p_m(x) = sup_{|j| ≤ m} ‖x j‖` on the two-sided
sequence space `ℤ → 𝕜` over a normed field `𝕜`. -/
noncomputable def shiftSeminorm (𝕜 : Type*) [NormedField 𝕜] (m : ℕ) : Seminorm 𝕜 (ℤ → 𝕜) :=
  (Finset.Icc (-(m : ℤ)) m).sup fun j ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj j)

/-- Definitional unfolding of `Dynamics.shiftSeminorm` as a finite supremum of coordinate norm
seminorms over `Finset.Icc (-m) m`. -/
lemma shiftSeminorm_def (𝕜 : Type*) [NormedField 𝕜] (m : ℕ) :
    shiftSeminorm 𝕜 m =
      (Finset.Icc (-(m : ℤ)) m).sup fun j ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj j) :=
  rfl

/-- Every coordinate `x j` with `|j| ≤ m` has norm bounded above by `shiftSeminorm 𝕜 m x`. -/
lemma norm_apply_le_shiftSeminorm {𝕜 : Type*} [NormedField 𝕜] {m : ℕ} (x : ℤ → 𝕜) {j : ℤ}
    (hj : |j| ≤ (m : ℤ)) :
    ‖x j‖ ≤ shiftSeminorm 𝕜 m x := by
  have hmem : j ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.mpr (abs_le.mp hj)
  simpa only [shiftSeminorm_def, Seminorm.comp_apply, LinearMap.proj_apply, coe_normSeminorm] using
    Seminorm.le_finset_sup_apply (p := fun i ↦ (normSeminorm 𝕜 𝕜).comp (LinearMap.proj i))
      (x := x) hmem

/-- For `0 ≤ r`, `shiftSeminorm 𝕜 m x ≤ r` holds if and only if `‖x j‖ ≤ r` for all `j : ℤ` with
`|j| ≤ m`. -/
lemma shiftSeminorm_le_iff {𝕜 : Type*} [NormedField 𝕜] {m : ℕ} {x : ℤ → 𝕜} {r : ℝ} (hr : 0 ≤ r) :
    shiftSeminorm 𝕜 m x ≤ r ↔ ∀ j : ℤ, |j| ≤ (m : ℤ) → ‖x j‖ ≤ r := by
  refine ⟨fun h j hj ↦ (norm_apply_le_shiftSeminorm x hj).trans h, fun h ↦ ?_⟩
  rw [shiftSeminorm_def]
  refine Seminorm.finset_sup_apply_le hr fun j hj ↦ ?_
  simpa only [Seminorm.comp_apply, LinearMap.proj_apply, coe_normSeminorm] using
    h j (abs_le.mpr (Finset.mem_Icc.mp hj))

/-- For `0 < r`, `shiftSeminorm 𝕜 m x < r` holds if and only if `‖x j‖ < r` for all `j : ℤ` with
`|j| ≤ m`. -/
lemma shiftSeminorm_lt_iff {𝕜 : Type*} [NormedField 𝕜] {m : ℕ} {x : ℤ → 𝕜} {r : ℝ} (hr : 0 < r) :
    shiftSeminorm 𝕜 m x < r ↔ ∀ j : ℤ, |j| ≤ (m : ℤ) → ‖x j‖ < r := by
  refine ⟨fun h j hj ↦ (norm_apply_le_shiftSeminorm x hj).trans_lt h, fun h ↦ ?_⟩
  rw [shiftSeminorm_def]
  refine Seminorm.finset_sup_apply_lt hr fun j hj ↦ ?_
  simpa only [Seminorm.comp_apply, LinearMap.proj_apply, coe_normSeminorm] using
    h j (abs_le.mpr (Finset.mem_Icc.mp hj))

/-- The coordinate-supremum seminorm family `m ↦ shiftSeminorm 𝕜 m` is monotone in `m : ℕ`. -/
lemma monotone_shiftSeminorm (𝕜 : Type*) [NormedField 𝕜] :
    Monotone (shiftSeminorm 𝕜) := by
  intro m₁ m₂ hm
  rw [shiftSeminorm_def, shiftSeminorm_def]
  refine Finset.sup_mono fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj ⊢
  have hm' : (m₁ : ℤ) ≤ (m₂ : ℤ) := Int.ofNat_le.mpr hm
  omega

/-- The coordinate-supremum seminorms `shiftSeminorm 𝕜` form an upward-directed seminorm family on
`ℤ → 𝕜`. -/
lemma isDirectedSeminormFamily_shiftSeminorm (𝕜 : Type*) [NormedField 𝕜] :
    IsDirectedSeminormFamily (shiftSeminorm 𝕜 : SeminormFamily 𝕜 (ℤ → 𝕜) ℕ) :=
  (monotone_shiftSeminorm 𝕜).isDirectedSeminormFamily

/-- The product topology on `ℤ → 𝕜` over a normed field `𝕜` is generated by the countable family
of coordinate-supremum seminorms `shiftSeminorm 𝕜`. -/
theorem withSeminorms_shiftSeminorm (𝕜 : Type*) [NormedField 𝕜] :
    WithSeminorms (shiftSeminorm 𝕜 : SeminormFamily 𝕜 (ℤ → 𝕜) ℕ) := by
  have hp_pi := withSeminorms_pi (ι := ℤ) (E := fun _ ↦ 𝕜) fun _ ↦ norm_withSeminorms 𝕜 𝕜
  refine hp_pi.congr ?_ ?_
  · intro m
    refine ⟨(Finset.Icc (-(m : ℤ)) m).map
      ⟨fun j ↦ ⟨j, default⟩, fun _ _ h ↦ (Sigma.mk.inj h).1⟩, 1, ?_⟩
    intro x
    simp only [Seminorm.comp_id, one_smul, Finset.sup_map, shiftSeminorm_def]
    rfl
  · rintro ⟨j, _⟩
    refine ⟨{j.natAbs}, 1, ?_⟩
    intro x
    simp only [Seminorm.comp_id, one_smul, Finset.sup_singleton, SeminormFamily.sigma,
      SeminormFamily.comp_apply, Seminorm.comp_apply, LinearMap.proj_apply, coe_normSeminorm]
    exact norm_apply_le_shiftSeminorm x (by rw [Int.abs_eq_natAbs])

/-- Neighborhood-base characterization at `0` in `ℤ → 𝕜`: a set `V` belongs to `𝓝 0` if and only if
it contains an open `shiftSeminorm` ball `{x | shiftSeminorm 𝕜 m x < ε}` for some `m : ℕ` and
`ε > 0`. -/
lemma mem_nhds_zero_int_pi_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Set (ℤ → 𝕜)} :
    V ∈ 𝓝 (0 : ℤ → 𝕜) ↔ ∃ (m : ℕ) (ε : ℝ), 0 < ε ∧ (shiftSeminorm 𝕜 m).ball 0 ε ⊆ V := by
  rw [(withSeminorms_shiftSeminorm 𝕜).mem_nhds_iff 0 V]
  constructor
  · rintro ⟨s, ε, hε, hsV⟩
    obtain ⟨m, hm⟩ := (isDirectedSeminormFamily_shiftSeminorm 𝕜).exists_finset_sup_le s
    exact ⟨m, ε, hε, (Seminorm.ball_antitone hm).trans hsV⟩
  · rintro ⟨m, ε, hε, hmV⟩
    refine ⟨{m}, ε, hε, ?_⟩
    simpa only [Finset.sup_singleton] using hmV

end ShiftSeminorm

/-! ### Bilateral weighted forward shift and weight products -/

section WeightedShift

/-- For any two-sided sequence `w : ℤ → 𝕜` of nonzero scalars in a normed field `𝕜` (with no
boundedness assumption on `w` or `w⁻¹`), the bilateral weighted forward shift
`F_w : (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜)` sends `x` to `fun j ↦ w (j - 1) * x (j - 1)`, with continuous linear
inverse `fun j ↦ x (j + 1) / w j`. -/
def weightedForwardShift {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜) (hw : ∀ i : ℤ, w i ≠ 0) :
    (ℤ → 𝕜) ≃L[𝕜] (ℤ → 𝕜) where
  toFun x j := w (j - 1) * x (j - 1)
  invFun x j := x (j + 1) / w j
  left_inv x := by
    ext j
    dsimp only
    have hj : j + 1 - 1 = j := by omega
    rw [hj, mul_div_cancel_left₀ _ (hw j)]
  right_inv x := by
    ext j
    dsimp only
    have hj : j - 1 + 1 = j := by omega
    rw [hj, mul_div_cancel₀ _ (hw (j - 1))]
  map_add' x y := by
    ext j
    simp [mul_add]
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  continuous_toFun := continuous_pi fun j ↦ continuous_const.mul (continuous_apply (j - 1))
  continuous_invFun := continuous_pi fun j ↦ by
    simp_rw [div_eq_mul_inv]
    exact (continuous_apply (j + 1)).mul continuous_const

/-- Definitional characterization of `Dynamics.weightedForwardShift` on a sequence `x : ℤ → 𝕜`. -/
lemma weightedForwardShift_def {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜) (hw : ∀ i : ℤ, w i ≠ 0)
    (x : ℤ → 𝕜) :
    weightedForwardShift w hw x = fun j ↦ w (j - 1) * x (j - 1) :=
  rfl

/-- Coordinatewise evaluation of `Dynamics.weightedForwardShift`. -/
@[simp, grind =]
lemma weightedForwardShift_apply {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜) (hw : ∀ i : ℤ, w i ≠ 0)
    (x : ℤ → 𝕜) (j : ℤ) :
    weightedForwardShift w hw x j = w (j - 1) * x (j - 1) :=
  rfl

/-- Coordinatewise evaluation of the inverse `(Dynamics.weightedForwardShift w hw).symm`. -/
@[simp, grind =]
lemma weightedForwardShift_symm_apply {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ i : ℤ, w i ≠ 0) (x : ℤ → 𝕜) (j : ℤ) :
    (weightedForwardShift w hw).symm x j = x (j + 1) / w j :=
  rfl

/-- Consecutive weight product `W_i(n) = ∏_{k = 0}^{n - 1} w (i + k)` starting at `i : ℤ` of length
`n : ℕ`, with empty product `W_i(0) = 1`. -/
def weightProd {𝕜 : Type*} [CommMonoid 𝕜] (w : ℤ → 𝕜) (i : ℤ) (n : ℕ) : 𝕜 :=
  ∏ k ∈ Finset.range n, w (i + (k : ℤ))

/-- Definitional unfolding of `Dynamics.weightProd`. -/
lemma weightProd_def {𝕜 : Type*} [CommMonoid 𝕜] (w : ℤ → 𝕜) (i : ℤ) (n : ℕ) :
    weightProd w i n = ∏ k ∈ Finset.range n, w (i + (k : ℤ)) :=
  rfl

/-- Empty-product identity `W_i(0) = 1` for `Dynamics.weightProd`. -/
@[simp, grind =]
lemma weightProd_zero {𝕜 : Type*} [CommMonoid 𝕜] (w : ℤ → 𝕜) (i : ℤ) :
    weightProd w i 0 = 1 :=
  Finset.prod_range_zero _

/-- Step recursion `W_i(n + 1) = W_i(n) * w (i + n)` for `Dynamics.weightProd`. -/
lemma weightProd_succ {𝕜 : Type*} [CommMonoid 𝕜] (w : ℤ → 𝕜) (i : ℤ) (n : ℕ) :
    weightProd w i (n + 1) = weightProd w i n * w (i + (n : ℤ)) :=
  Finset.prod_range_succ _ n

/-- When all weights `w i` are nonzero in a domain/monoid with zero without zero divisors, every
weight product `weightProd w i n` is nonzero. -/
lemma weightProd_ne_zero {𝕜 : Type*} [CommMonoidWithZero 𝕜] [NoZeroDivisors 𝕜] {w : ℤ → 𝕜}
    (hw : ∀ i : ℤ, w i ≠ 0) (i : ℤ) (n : ℕ) :
    weightProd w i n ≠ 0 := by
  have : Nontrivial 𝕜 := ⟨⟨w 0, 0, hw 0⟩⟩
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hw (i + (k : ℤ))

private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x :=
  rfl

private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (S T : X ≃L[𝕜] X) (x : X) : (S * T) x = S (T x) :=
  rfl

private lemma cle_inv_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (x : X) : T⁻¹ x = T.symm x :=
  rfl

/-- Positive-iterate coordinate formula for `Dynamics.weightedForwardShift`:
`((F_w ^ n) x) j = W_{j - n}(n) * x (j - n)` for all `n : ℕ` and `j : ℤ`. -/
theorem weightedForwardShift_pow_apply {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ i : ℤ, w i ≠ 0) (n : ℕ) (x : ℤ → 𝕜) (j : ℤ) :
    ((weightedForwardShift w hw ^ n) x) j =
      weightProd w (j - (n : ℤ)) n * x (j - (n : ℤ)) := by
  induction n generalizing j with
  | zero => simp [cle_one_apply]
  | succ n ih =>
    rw [pow_succ', cle_mul_apply, weightedForwardShift_apply, ih (j - 1)]
    have hidx : j - 1 - (n : ℤ) = j - ↑(n + 1) := by omega
    have hlast : j - ↑(n + 1) + (n : ℤ) = j - 1 := by omega
    rw [hidx, weightProd_succ, hlast]
    ring

/-- Negative-iterate coordinate formula for `Dynamics.weightedForwardShift`:
`((F_w ^ (-n)) x) j = W_j(n)⁻¹ * x (j + n)` for all `n : ℕ` and `j : ℤ`. -/
theorem weightedForwardShift_neg_zpow_apply {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ i : ℤ, w i ≠ 0) (n : ℕ) (x : ℤ → 𝕜) (j : ℤ) :
    ((weightedForwardShift w hw ^ (-(n : ℤ))) x) j =
      (weightProd w j n)⁻¹ * x (j + (n : ℤ)) := by
  induction n generalizing x with
  | zero => simp [cle_one_apply]
  | succ n ih =>
    have hexp : (-(↑(n + 1) : ℤ)) = -(n : ℤ) + (-1 : ℤ) := by omega
    rw [hexp, zpow_add, zpow_neg_one, cle_mul_apply, cle_inv_apply, ih,
      weightedForwardShift_symm_apply, weightProd_succ, mul_inv]
    have hidx : j + (n : ℤ) + 1 = j + ↑(n + 1) := by omega
    rw [hidx, div_eq_mul_inv]
    ring

end WeightedShift

/-! ### Linear shadowing of bilateral weighted forward shifts -/

section ShadowingTheorem

private lemma pseudoTrajectory_telescope {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X ≃L[𝕜] X) (x : ℤ → X) (a : ℤ) (k : ℕ) :
    x (a + (k : ℤ)) =
      (T ^ k) (x a) +
        ∑ s ∈ Finset.range k,
          (T ^ s) (x (a + (k : ℤ) - (s : ℤ)) - T (x (a + (k : ℤ) - 1 - (s : ℤ)))) := by
  induction k with
  | zero => simp [cle_one_apply]
  | succ k ih =>
    have hstep : x (a + ↑(k + 1)) =
        T (x (a + (k : ℤ))) + (x (a + (k : ℤ) + 1) - T (x (a + (k : ℤ)))) := by
      have ha : a + ↑(k + 1) = a + (k : ℤ) + 1 := by omega
      rw [ha, add_sub_cancel]
    have hT : T (x (a + (k : ℤ))) =
        (T ^ (k + 1)) (x a) +
          ∑ s ∈ Finset.range k,
            (T ^ (s + 1)) (x (a + ↑(k + 1) - ↑(s + 1)) -
              T (x (a + ↑(k + 1) - 1 - ↑(s + 1)))) := by
      rw [ih, map_add, map_sum, pow_succ', cle_mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_succ', cle_mul_apply]
      have h1 : a + ↑(k + 1) - ↑(s + 1) = a + (k : ℤ) - (s : ℤ) := by omega
      have h2 : a + ↑(k + 1) - 1 - ↑(s + 1) = a + (k : ℤ) - 1 - (s : ℤ) := by omega
      rw [h1, h2]
    have h0 : x (a + (k : ℤ) + 1) - T (x (a + (k : ℤ))) =
        (T ^ 0) (x (a + ↑(k + 1) - ↑(0 : ℕ)) - T (x (a + ↑(k + 1) - 1 - ↑(0 : ℕ)))) := by
      simp only [pow_zero, cle_one_apply, Nat.cast_zero, sub_zero]
      have ha2 : a + ↑(k + 1) - 1 = a + (k : ℤ) := by omega
      have ha1 : a + ↑(k + 1) = a + (k : ℤ) + 1 := by omega
      rw [ha2, ha1]
    rw [hstep, h0, hT, Finset.sum_range_succ', add_assoc]

private noncomputable def shiftPosConst {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜) (m : ℕ) : ℝ≥0 :=
  (Finset.Icc (1 : ℤ) (m : ℤ)).sup fun j ↦
    ∑ q ∈ Finset.Icc (1 : ℤ) j, ‖weightProd w q (j - q).toNat‖₊

private noncomputable def shiftNegConst {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜) (m : ℕ) : ℝ≥0 :=
  (Finset.Icc (-(m : ℤ)) (-1)).sup fun j ↦
    (‖weightProd w j (-j).toNat‖₊)⁻¹ *
      ∑ q ∈ Finset.Icc (j + 1) 0, ‖weightProd w q (-q).toNat‖₊

private def shiftShadowingOrbit {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜) (x : ℤ → ℤ → 𝕜)
    (i : ℤ) : 𝕜 :=
  if i ≤ 0 then (weightProd w i (-i).toNat)⁻¹ * x (-i) 0
  else weightProd w 0 i.toNat * x (-i) 0

private lemma shiftShadowingOrbit_zpow_zero {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ i : ℤ, w i ≠ 0) (x : ℤ → ℤ → 𝕜) (n : ℤ) :
    ((weightedForwardShift w hw ^ n) (shiftShadowingOrbit w x)) 0 = x n 0 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, weightedForwardShift_pow_apply]
    have hk_neg : (0 : ℤ) - (k : ℤ) = -(k : ℤ) := by omega
    have hk_le : (-(k : ℤ)) ≤ 0 := by omega
    rw [hk_neg]
    simp only [shiftShadowingOrbit, hk_le, ↓reduceIte, neg_neg, Int.toNat_natCast]
    rw [← mul_assoc, mul_inv_cancel₀ (weightProd_ne_zero hw (-(k : ℤ)) k), one_mul]
  · cases k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, cle_one_apply, shiftShadowingOrbit, le_refl,
        ↓reduceIte, Int.toNat_zero, weightProd_zero, inv_one, one_mul]
    | succ k =>
      rw [weightedForwardShift_neg_zpow_apply]
      have hk_add : (0 : ℤ) + ↑(k + 1) = ↑(k + 1) := by omega
      have hk_not_le : ¬ ((↑(k + 1) : ℤ) ≤ 0) := by omega
      rw [hk_add]
      simp only [shiftShadowingOrbit, hk_not_le, ↓reduceIte, Int.toNat_natCast]
      rw [← mul_assoc, inv_mul_cancel₀ (weightProd_ne_zero hw 0 (k + 1)), one_mul]

private lemma shiftShadowingOrbit_error_pos {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ i : ℤ, w i ≠ 0) {m : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {x : ℤ → ℤ → 𝕜}
    (he_le : ∀ n q : ℤ, |q| ≤ (m : ℤ) → ‖(x (n + 1) - weightedForwardShift w hw (x n)) q‖ ≤ ξ)
    (n : ℤ) {j : ℤ} (hj_pos : 0 < j) (hj : |j| ≤ (m : ℤ)) :
    ‖x n j - ((weightedForwardShift w hw ^ n) (shiftShadowingOrbit w x)) j‖ ≤
      (shiftPosConst w m : ℝ) * ξ := by
  let Fw := weightedForwardShift w hw
  let e : ℤ → ℤ → 𝕜 := fun r ↦ x (r + 1) - Fw (x r)
  let k : ℕ := j.toNat
  have hk : (k : ℤ) = j := Int.toNat_of_nonneg hj_pos.le
  have hFw_y : ((Fw ^ n) (shiftShadowingOrbit w x)) j = weightProd w 0 k * x (n - j) 0 := by
    have hpow : Fw ^ n = Fw ^ k * Fw ^ (n - j) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      omega
    rw [hpow, cle_mul_apply, weightedForwardShift_pow_apply]
    have hsub : j - (k : ℤ) = 0 := by omega
    rw [hsub, shiftShadowingOrbit_zpow_zero w hw x (n - j)]
  have htel := congrFun (pseudoTrajectory_telescope Fw x (n - j) k) j
  have ha_k : n - j + (k : ℤ) = n := by omega
  rw [ha_k] at htel
  simp only [Pi.add_apply, Finset.sum_apply, Fw, weightedForwardShift_pow_apply] at htel
  have hsub0 : j - (k : ℤ) = 0 := by omega
  rw [hsub0] at htel
  have hsum_Icc :
      (∑ s ∈ Finset.range k,
        weightProd w (j - (s : ℤ)) s *
          (x (n - (s : ℤ)) - Fw (x (n - 1 - (s : ℤ)))) (j - (s : ℤ))) =
      ∑ q ∈ Finset.Icc (1 : ℤ) j,
        weightProd w q (j - q).toNat * e (n - j + q - 1) q := by
    refine Finset.sum_bij (fun s _ ↦ j - (s : ℤ)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [Finset.mem_Icc]
      omega
    · intro _ _ _ _ hEq
      omega
    · intro q hq
      rw [Finset.mem_Icc] at hq
      refine ⟨(j - q).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · intro s hs
      rw [Finset.mem_range] at hs
      have h1 : (j - (j - (s : ℤ))).toNat = s := by omega
      have h2 : n - j + (j - (s : ℤ)) - 1 = n - 1 - (s : ℤ) := by omega
      have h3 : n - 1 - (s : ℤ) + 1 = n - (s : ℤ) := by omega
      dsimp only [e]
      rw [h1, h2, h3]
  have hdiff : x n j - ((Fw ^ n) (shiftShadowingOrbit w x)) j =
      ∑ q ∈ Finset.Icc (1 : ℤ) j,
        weightProd w q (j - q).toNat * e (n - j + q - 1) q := by
    have htel' : x n j = weightProd w 0 k * x (n - j) 0 +
        ∑ s ∈ Finset.range k,
          weightProd w (j - (s : ℤ)) s *
            (x (n - (s : ℤ)) - Fw (x (n - 1 - (s : ℤ)))) (j - (s : ℤ)) := by
      simpa only [ha_k] using htel
    rw [htel', hFw_y, hsum_Icc, add_sub_cancel_left]
  have hj_mem : j ∈ Finset.Icc (1 : ℤ) (m : ℤ) := by
    rw [Finset.mem_Icc]
    have hm := abs_le.mp hj
    omega
  have hcPos_le :
      ((∑ q ∈ Finset.Icc (1 : ℤ) j, ‖weightProd w q (j - q).toNat‖₊ : ℝ≥0) : ℝ) ≤
        shiftPosConst w m := by
    exact_mod_cast Finset.le_sup
      (f := fun i ↦ ∑ q ∈ Finset.Icc (1 : ℤ) i, ‖weightProd w q (i - q).toNat‖₊) hj_mem
  change ‖x n j - ((Fw ^ n) (shiftShadowingOrbit w x)) j‖ ≤ (shiftPosConst w m : ℝ) * ξ
  rw [hdiff]
  calc ‖∑ q ∈ Finset.Icc (1 : ℤ) j, weightProd w q (j - q).toNat * e (n - j + q - 1) q‖
      ≤ ∑ q ∈ Finset.Icc (1 : ℤ) j,
          ‖weightProd w q (j - q).toNat * e (n - j + q - 1) q‖ := norm_sum_le _ _
    _ = ∑ q ∈ Finset.Icc (1 : ℤ) j,
          ‖weightProd w q (j - q).toNat‖ * ‖e (n - j + q - 1) q‖ :=
        Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    _ ≤ ∑ q ∈ Finset.Icc (1 : ℤ) j, ‖weightProd w q (j - q).toNat‖ * ξ := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_Icc] at hq
        have hq_abs : |q| ≤ (m : ℤ) := by
          rw [abs_le]
          have hm := abs_le.mp hj
          omega
        exact mul_le_mul_of_nonneg_left (he_le _ q hq_abs) (norm_nonneg _)
    _ = (∑ q ∈ Finset.Icc (1 : ℤ) j, ‖weightProd w q (j - q).toNat‖) * ξ :=
        (Finset.sum_mul _ _ _).symm
    _ = ((∑ q ∈ Finset.Icc (1 : ℤ) j, ‖weightProd w q (j - q).toNat‖₊ : ℝ≥0) : ℝ) * ξ := by
        simp only [NNReal.coe_sum, coe_nnNorm]
    _ ≤ (shiftPosConst w m : ℝ) * ξ := mul_le_mul_of_nonneg_right hcPos_le hξ

private lemma shiftShadowingOrbit_error_neg {𝕜 : Type*} [NormedField 𝕜] (w : ℤ → 𝕜)
    (hw : ∀ i : ℤ, w i ≠ 0) {m : ℕ} {ξ : ℝ} (hξ : 0 ≤ ξ) {x : ℤ → ℤ → 𝕜}
    (he_le : ∀ n q : ℤ, |q| ≤ (m : ℤ) → ‖(x (n + 1) - weightedForwardShift w hw (x n)) q‖ ≤ ξ)
    (n : ℤ) {j : ℤ} (hj_neg : j < 0) (hj : |j| ≤ (m : ℤ)) :
    ‖x n j - ((weightedForwardShift w hw ^ n) (shiftShadowingOrbit w x)) j‖ ≤
      (shiftNegConst w m : ℝ) * ξ := by
  let Fw := weightedForwardShift w hw
  let e : ℤ → ℤ → 𝕜 := fun r ↦ x (r + 1) - Fw (x r)
  let k : ℕ := (-j).toNat
  have hk : (k : ℤ) = -j := Int.toNat_of_nonneg (by omega)
  have hFw_y : ((Fw ^ n) (shiftShadowingOrbit w x)) j =
      (weightProd w j k)⁻¹ * x (n - j) 0 := by
    have hpow : Fw ^ n = Fw ^ (-(k : ℤ)) * Fw ^ (n - j) := by
      rw [← zpow_add]
      congr 1
      omega
    rw [hpow, cle_mul_apply, weightedForwardShift_neg_zpow_apply]
    have hadd0 : j + (k : ℤ) = 0 := by omega
    rw [hadd0, shiftShadowingOrbit_zpow_zero w hw x (n - j)]
  have htel := congrFun (pseudoTrajectory_telescope Fw x n k) 0
  have ha_k : n + (k : ℤ) = n - j := by omega
  rw [ha_k] at htel
  simp only [Pi.add_apply, Finset.sum_apply, Fw, weightedForwardShift_pow_apply] at htel
  have hsub_j : (0 : ℤ) - (k : ℤ) = j := by omega
  rw [hsub_j] at htel
  have hsum_Icc :
      (∑ s ∈ Finset.range k,
        weightProd w ((0 : ℤ) - (s : ℤ)) s *
          (x (n - j - (s : ℤ)) - Fw (x (n - j - 1 - (s : ℤ)))) ((0 : ℤ) - (s : ℤ))) =
      ∑ q ∈ Finset.Icc (j + 1) 0,
        weightProd w q (-q).toNat * e (n + q - j - 1) q := by
    refine Finset.sum_bij (fun s _ ↦ -(s : ℤ)) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [Finset.mem_Icc]
      omega
    · intro _ _ _ _ hEq
      omega
    · intro q hq
      rw [Finset.mem_Icc] at hq
      refine ⟨(-q).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · omega
    · intro s hs
      rw [Finset.mem_range] at hs
      have h0s : (0 : ℤ) - (s : ℤ) = -(s : ℤ) := by omega
      have h1 : (-(-(s : ℤ))).toNat = s := by simp
      have h2 : n + -(s : ℤ) - j - 1 = n - j - 1 - (s : ℤ) := by omega
      have h3 : n - j - 1 - (s : ℤ) + 1 = n - j - (s : ℤ) := by omega
      dsimp only [e]
      rw [h0s, h1, h2, h3]
  have hdiff : x n j - ((Fw ^ n) (shiftShadowingOrbit w x)) j =
      -((weightProd w j k)⁻¹ *
        ∑ q ∈ Finset.Icc (j + 1) 0,
          weightProd w q (-q).toNat * e (n + q - j - 1) q) := by
    have htel' : x (n - j) 0 = weightProd w j k * x n j +
        ∑ q ∈ Finset.Icc (j + 1) 0,
          weightProd w q (-q).toNat * e (n + q - j - 1) q := by
      rw [← hsum_Icc]
      exact htel
    rw [hFw_y, htel', mul_add, ← mul_assoc, inv_mul_cancel₀ (weightProd_ne_zero hw j k), one_mul]
    abel
  have hj_mem : j ∈ Finset.Icc (-(m : ℤ)) (-1) := by
    rw [Finset.mem_Icc]
    have hm := abs_le.mp hj
    omega
  have hcNeg_le :
      (((‖weightProd w j k‖₊)⁻¹ *
        ∑ q ∈ Finset.Icc (j + 1) 0, ‖weightProd w q (-q).toNat‖₊ : ℝ≥0) : ℝ) ≤
        shiftNegConst w m := by
    exact_mod_cast Finset.le_sup
      (f := fun i ↦ (‖weightProd w i (-i).toNat‖₊)⁻¹ *
        ∑ q ∈ Finset.Icc (i + 1) 0, ‖weightProd w q (-q).toNat‖₊) hj_mem
  change ‖x n j - ((Fw ^ n) (shiftShadowingOrbit w x)) j‖ ≤ (shiftNegConst w m : ℝ) * ξ
  rw [hdiff, norm_neg, norm_mul, norm_inv]
  calc ‖weightProd w j k‖⁻¹ *
        ‖∑ q ∈ Finset.Icc (j + 1) 0, weightProd w q (-q).toNat * e (n + q - j - 1) q‖
      ≤ ‖weightProd w j k‖⁻¹ *
          ∑ q ∈ Finset.Icc (j + 1) 0,
            ‖weightProd w q (-q).toNat * e (n + q - j - 1) q‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ‖weightProd w j k‖⁻¹ *
          ∑ q ∈ Finset.Icc (j + 1) 0,
            ‖weightProd w q (-q).toNat‖ * ‖e (n + q - j - 1) q‖ := by
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    _ ≤ ‖weightProd w j k‖⁻¹ *
          ∑ q ∈ Finset.Icc (j + 1) 0, ‖weightProd w q (-q).toNat‖ * ξ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq ↦ ?_) (by positivity)
        rw [Finset.mem_Icc] at hq
        have hq_abs : |q| ≤ (m : ℤ) := by
          rw [abs_le]
          have hm := abs_le.mp hj
          omega
        exact mul_le_mul_of_nonneg_left (he_le _ q hq_abs) (norm_nonneg _)
    _ = (‖weightProd w j k‖⁻¹ *
          ∑ q ∈ Finset.Icc (j + 1) 0, ‖weightProd w q (-q).toNat‖) * ξ := by
        rw [← Finset.sum_mul, mul_assoc]
    _ = (((‖weightProd w j k‖₊)⁻¹ *
          ∑ q ∈ Finset.Icc (j + 1) 0, ‖weightProd w q (-q).toNat‖₊ : ℝ≥0) : ℝ) * ξ := by
        simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sum, coe_nnNorm]
    _ ≤ (shiftNegConst w m : ℝ) * ξ := mul_le_mul_of_nonneg_right hcNeg_le hξ

/-- Every bilateral weighted forward shift `weightedForwardShift w hw` with nonzero weights on
`ℤ → 𝕜` over a nontrivially normed field `𝕜` has the linear shadowing property. -/
theorem hasLinearShadowing_weightedForwardShift {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (w : ℤ → 𝕜) (hw : ∀ i : ℤ, w i ≠ 0) :
    HasLinearShadowing (weightedForwardShift w hw) := by
  let Fw := weightedForwardShift w hw
  change HasLinearShadowing Fw
  rw [hasLinearShadowing_iff]
  intro V₁ hV₁
  obtain ⟨m, ε, hε, hV_sub⟩ := mem_nhds_zero_int_pi_iff.mp hV₁
  let C_pos : ℝ := shiftPosConst w m
  let C_neg : ℝ := shiftNegConst w m
  let C_m : ℝ := 1 + C_pos + C_neg
  have hC_pos_nonneg : 0 ≤ C_pos := (shiftPosConst w m).coe_nonneg
  have hC_neg_nonneg : 0 ≤ C_neg := (shiftNegConst w m).coe_nonneg
  have hCm_pos : 0 < C_m := by linarith
  let ξ : ℝ := ε / C_m
  have hξ_pos : 0 < ξ := div_pos hε hCm_pos
  have hCm_mul_ξ : C_m * ξ = ε := mul_div_cancel₀ ε hCm_pos.ne'
  let U : Set (ℤ → 𝕜) := (shiftSeminorm 𝕜 m).ball 0 ξ
  have hU_nhds : U ∈ 𝓝 (0 : ℤ → 𝕜) :=
    mem_nhds_zero_int_pi_iff.mpr ⟨m, ξ, hξ_pos, Set.Subset.rfl⟩
  refine ⟨U, hU_nhds, fun x hx ↦ ?_⟩
  have he_le : ∀ n q : ℤ, |q| ≤ (m : ℤ) → ‖(x (n + 1) - Fw (x n)) q‖ ≤ ξ := by
    intro n q hq
    have hmem : shiftSeminorm 𝕜 m (x (n + 1) - Fw (x n)) < ξ := by
      simpa only [U, Seminorm.mem_ball_zero] using hx n
    exact ((shiftSeminorm_lt_iff hξ_pos).mp hmem q hq).le
  refine ⟨shiftShadowingOrbit w x, fun n ↦ hV_sub ?_⟩
  rw [Seminorm.mem_ball_zero, shiftSeminorm_lt_iff hε]
  intro j hj
  change ‖x n j - ((Fw ^ n) (shiftShadowingOrbit w x)) j‖ < ε
  rcases lt_trichotomy 0 j with hj_pos | rfl | hj_neg
  · have hlt : C_pos < C_m := by linarith
    exact (shiftShadowingOrbit_error_pos w hw hξ_pos.le he_le n hj_pos hj).trans_lt
      ((mul_lt_mul_of_pos_right hlt hξ_pos).trans_eq hCm_mul_ξ)
  · rw [shiftShadowingOrbit_zpow_zero w hw x n, sub_self, norm_zero]
    exact hε
  · have hlt : C_neg < C_m := by linarith
    exact (shiftShadowingOrbit_error_neg w hw hξ_pos.le he_le n hj_neg hj).trans_lt
      ((mul_lt_mul_of_pos_right hlt hξ_pos).trans_eq hCm_mul_ξ)

end ShadowingTheorem

/-! ### Fréchet-space and unbounded-weight witnesses -/

section Witnesses

/-- Countable product witness: for any complete nontrivially normed field `𝕜` (in particular `ℝ`
or `ℂ`), the two-sided sequence space `ℤ → 𝕜` is a Fréchet space over `𝕜`. -/
theorem isFrechetSpace_int_fun (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] :
    IsFrechetSpace 𝕜 (ℤ → 𝕜) := by
  have : IsFrechetSpace 𝕜 𝕜 := IsFrechetSpace.of_normed
  exact IsFrechetSpace.pi

/-- Concrete real unbounded-weight witness: the bilateral weighted forward shift on `ℤ → ℝ` with
weights `w n = 2 ^ n` (unbounded as `n → +∞` with `w⁻¹` unbounded as `n → -∞`) has the linear
shadowing property. -/
theorem hasLinearShadowing_twoPowShift_real :
    HasLinearShadowing
      (weightedForwardShift (fun n : ℤ ↦ (2 : ℝ) ^ n) (fun n ↦ zpow_ne_zero n two_ne_zero)) :=
  hasLinearShadowing_weightedForwardShift _ _

/-- Concrete complex unbounded-weight witness: the bilateral weighted forward shift on `ℤ → ℂ` with
weights `w n = 2 ^ n` has the linear shadowing property. -/
theorem hasLinearShadowing_twoPowShift_complex :
    HasLinearShadowing
      (weightedForwardShift (fun n : ℤ ↦ (2 : ℂ) ^ n) (fun n ↦ zpow_ne_zero n two_ne_zero)) :=
  hasLinearShadowing_weightedForwardShift _ _

/-- Over any `RCLike` scalar field `𝕜`, the geometric weight sequence `w i = 2 ^ i` satisfies
`∀ i, w i ≠ 0`, is unbounded in norm (`¬ BddAbove (Set.range (‖w ·‖))`), has unbounded reciprocals
(`¬ BddAbove (Set.range (‖(w ·)⁻¹‖))`), and defines a bilateral weighted forward shift with the
linear shadowing property. -/
theorem exists_unbounded_weightedForwardShift_hasLinearShadowing (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (w : ℤ → 𝕜) (hw : ∀ i : ℤ, w i ≠ 0),
      ¬ BddAbove (Set.range fun i : ℤ ↦ ‖w i‖) ∧
        ¬ BddAbove (Set.range fun i : ℤ ↦ ‖(w i)⁻¹‖) ∧
        HasLinearShadowing (weightedForwardShift w hw) := by
  let w : ℤ → 𝕜 := fun i ↦ (2 : 𝕜) ^ i
  have hw : ∀ i : ℤ, w i ≠ 0 := fun i ↦ zpow_ne_zero i two_ne_zero
  have hnorm_two : ‖(2 : 𝕜)‖ = 2 := by
    simp
  have hunb_pos : ¬ BddAbove (Set.range fun i : ℤ ↦ ‖w i‖) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : ‖w (n : ℤ)‖ ≤ M := hM ⟨(n : ℤ), rfl⟩
    rw [show ‖w (n : ℤ)‖ = (2 : ℝ) ^ n by
      simp only [w, zpow_natCast, norm_pow, hnorm_two]] at hle
    have hlt_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
    linarith
  have hunb_inv : ¬ BddAbove (Set.range fun i : ℤ ↦ ‖(w i)⁻¹‖) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle : ‖(w (-(n : ℤ)))⁻¹‖ ≤ M := hM ⟨-(n : ℤ), rfl⟩
    rw [show ‖(w (-(n : ℤ)))⁻¹‖ = (2 : ℝ) ^ n by
      simp only [w, zpow_neg, inv_inv, zpow_natCast, norm_pow, hnorm_two]] at hle
    have hlt_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
    linarith
  exact ⟨w, hw, hunb_pos, hunb_inv, hasLinearShadowing_weightedForwardShift w hw⟩

end Witnesses

end Papers.arxiv_2607_28705
