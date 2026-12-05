module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scale-Invariant Tropical QFTs in Dimension Two: Potential and Turning Points

Formalization of Sections 2.5 (Newton reduction, potential `V(x)`, well geometry, and Lambert `W`
turning points) of Borinsky, Radkovski, and Rajalingam Kannagi, "Tropical QFT and the sine-Gordon
model" (`arXiv:2610.12653v1`), under standard Lean axioms.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2610_12653

private lemma mvt_diff_eq {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    ∃ ξ ∈ Ioo a b, f b - f a = (b - a) * g ξ := by
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f g hab hfc hfd
  exact ⟨ξ, hξ, by rw [mul_comm]; exact (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hsl.symm⟩

/-! ### Section 1: Scale-invariant tropical fixed-point equations -/

/-- Scale-invariant tropical free energy ODE globally on `ℝ`. -/
def IsScaleInvFreeEnergy (D : ℝ) (W W' W'' : ℝ → ℝ) : Prop :=
  ∀ j : ℝ, HasDerivAt W (W' j) j ∧ HasDerivAt W' (W'' j) j ∧
    -D * W j - (W' j) ^ 2 + ((D - 2) / 2) * j * W' j - W'' j = 0

/-- Unfolding characterization of `IsScaleInvFreeEnergy`. -/
theorem IsScaleInvFreeEnergy_def (D : ℝ) (W W' W'' : ℝ → ℝ) : IsScaleInvFreeEnergy D W W' W'' ↔
    ∀ j : ℝ, HasDerivAt W (W' j) j ∧ HasDerivAt W' (W'' j) j ∧
      -D * W j - (W' j) ^ 2 + ((D - 2) / 2) * j * W' j - W'' j = 0 := by
  unfold IsScaleInvFreeEnergy; rfl

/-- `@[simp]` characterization of `IsScaleInvFreeEnergy`. -/
@[simp, grind =] theorem IsScaleInvFreeEnergy_iff (D : ℝ) (W W' W'' : ℝ → ℝ) :
    IsScaleInvFreeEnergy D W W' W'' ↔ ∀ j : ℝ, HasDerivAt W (W' j) j ∧ HasDerivAt W' (W'' j) j ∧
      -D * W j - (W' j) ^ 2 + ((D - 2) / 2) * j * W' j - W'' j = 0 := by
  unfold IsScaleInvFreeEnergy; rfl

/-- Scale-invariant tropical effective action ODE on `I`. -/
def IsScaleInvEffectiveAction (D : ℝ) (Γ Γ' Γ'' : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ φ ∈ I, HasDerivAt Γ (Γ' φ) φ ∧ HasDerivAt Γ' (Γ'' φ) φ ∧ Γ'' φ ≠ 1 ∧
    -D * Γ φ - (1 - D / 2) * φ * Γ' φ = (1 - Γ'' φ)⁻¹ - 1

/-- Unfolding characterization of `IsScaleInvEffectiveAction`. -/
theorem IsScaleInvEffectiveAction_def (D : ℝ) (Γ Γ' Γ'' : ℝ → ℝ) (I : Set ℝ) :
    IsScaleInvEffectiveAction D Γ Γ' Γ'' I ↔ ∀ φ ∈ I, HasDerivAt Γ (Γ' φ) φ ∧
      HasDerivAt Γ' (Γ'' φ) φ ∧ Γ'' φ ≠ 1 ∧
      -D * Γ φ - (1 - D / 2) * φ * Γ' φ = (1 - Γ'' φ)⁻¹ - 1 := by
  unfold IsScaleInvEffectiveAction; rfl

/-- `@[simp]` characterization of `IsScaleInvEffectiveAction`. -/
@[simp, grind =] theorem IsScaleInvEffectiveAction_iff (D : ℝ) (Γ Γ' Γ'' : ℝ → ℝ)
    (I : Set ℝ) : IsScaleInvEffectiveAction D Γ Γ' Γ'' I ↔ ∀ φ ∈ I, HasDerivAt Γ (Γ' φ) φ ∧
      HasDerivAt Γ' (Γ'' φ) φ ∧ Γ'' φ ≠ 1 ∧
      -D * Γ φ - (1 - D / 2) * φ * Γ' φ = (1 - Γ'' φ)⁻¹ - 1 := by
  unfold IsScaleInvEffectiveAction; rfl

/-- Any solution of the `D = 2` scale-invariant effective action ODE avoids `Γ φ = 1 / 2`. -/
theorem IsScaleInvEffectiveAction.ne_half_at_two {Γ Γ' Γ'' : ℝ → ℝ} {I : Set ℝ}
    (h : IsScaleInvEffectiveAction 2 Γ Γ' Γ'' I) {φ : ℝ} (hφ : φ ∈ I) : Γ φ ≠ 1 / 2 := by
  obtain ⟨_, _, hne, heq⟩ := h φ hφ; intro hhalf; rw [hhalf] at heq
  exact inv_ne_zero (sub_ne_zero.mpr hne.symm) (by linarith)

/-- Legendre-transform bridge from `IsScaleInvFreeEnergy` to `IsScaleInvEffectiveAction`. -/
theorem isScaleInvEffectiveAction_of_freeEnergy {D : ℝ} {W W' W'' Γ Γ' Γ'' J : ℝ → ℝ}
    {I : Set ℝ} (hW : IsScaleInvFreeEnergy D W W' W'')
    (hJ_cont : ContinuousOn J I) (hJ_inv : ∀ φ ∈ I, J φ + W' (J φ) = φ)
    (hW''_ne : ∀ φ ∈ I, 1 + W'' (J φ) ≠ 0)
    (hΓ_eq : ∀ φ, Γ φ = W (J φ) + (1 / 2 : ℝ) * (W' (J φ)) ^ 2)
    (hΓ'_eq : ∀ φ, Γ' φ = W' (J φ)) (hΓ''_eq : ∀ φ, Γ'' φ = 1 - (1 + W'' (J φ))⁻¹)
    (hI_open : IsOpen I) : IsScaleInvEffectiveAction D Γ Γ' Γ'' I := by
  intro φ hφ; have hne := hW''_ne φ hφ
  have hJ_d := ((hasDerivAt_id (J φ)).add (hW (J φ)).2.1).of_local_left_inverse
    (hJ_cont.continuousAt (hI_open.mem_nhds hφ)) hne
    (Filter.eventually_of_mem (hI_open.mem_nhds hφ) hJ_inv)
  have hW_d := (hW (J φ)).1.comp φ hJ_d; have hW'_d := (hW (J φ)).2.1.comp φ hJ_d
  refine ⟨((hW_d.fun_add ((hW'_d.fun_mul hW'_d).const_mul (1 / 2 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp; rw [hΓ_eq t]; ring)).congr_deriv (by
      dsimp; rw [hΓ'_eq φ]; field_simp [hne]; ring),
    (hW'_d.congr_of_eventuallyEq (Eventually.of_forall hΓ'_eq)).congr_deriv
      (by rw [hΓ''_eq φ]; field_simp [hne]; ring),
    fun h ↦ inv_ne_zero hne (by rw [hΓ''_eq φ] at h; linarith), ?_⟩
  rw [hΓ_eq φ, hΓ'_eq φ, hΓ''_eq φ,
    show 1 - (1 - (1 + W'' (J φ))⁻¹) = (1 + W'' (J φ))⁻¹ by ring, inv_inv]
  linear_combination (hJ_inv φ hφ) * ((1 - D / 2) * W' (J φ)) + (hW (J φ)).2.2

/-- Trivial zero witness for both scale-invariant fixed-point equations. -/
theorem isScaleInv_zero_witness (D : ℝ) :
    IsScaleInvFreeEnergy D (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsScaleInvEffectiveAction D (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) univ :=
  ⟨fun j ↦ ⟨hasDerivAt_const j 0, hasDerivAt_const j 0, by ring⟩,
    fun φ _ ↦ ⟨hasDerivAt_const φ 0, hasDerivAt_const φ 0, zero_ne_one, by norm_num⟩⟩

/-- Non-zero quadratic witness `W(j) = D⁻¹ - j^2 / 2` for `IsScaleInvFreeEnergy D` when
`D ≠ 0` (in particular `W(j) = (1 - j^2) / 2` at `D = 2`). -/
theorem isScaleInvFreeEnergy_nonempty_witness {D : ℝ} (hD : D ≠ 0) :
    IsScaleInvFreeEnergy D (fun j ↦ D⁻¹ - j ^ 2 / 2) (fun j ↦ -j) (fun _ ↦ -1) := by
  intro j
  refine ⟨((hasDerivAt_const j D⁻¹).sub ((hasDerivAt_pow 2 j).div_const 2)).congr_deriv (by
    norm_num), (hasDerivAt_id j).neg, ?_⟩
  field_simp [hD]; ring

/-! ### Section 2: `D = 2` Newton reduction, potential `V`, and well geometry -/

/-- Effective mechanical potential `V(x) = -x - (1 / 2) * log |1 - 2 * x|` at `D = 2`. -/
noncomputable def scaleInvPotential (x : ℝ) : ℝ := -x - (1 / 2 : ℝ) * Real.log |1 - 2 * x|

/-- Unfolding equality for `scaleInvPotential`. -/
theorem scaleInvPotential_def :
    scaleInvPotential = fun x ↦ -x - (1 / 2 : ℝ) * Real.log |1 - 2 * x| := by
  unfold scaleInvPotential; rfl

/-- Pointwise evaluation formula for `scaleInvPotential`. -/
@[simp, grind =] theorem scaleInvPotential_apply (x : ℝ) :
    scaleInvPotential x = -x - (1 / 2 : ℝ) * Real.log |1 - 2 * x| := by
  unfold scaleInvPotential; rfl

/-- First derivative `V'(x) = 2 * x / (1 - 2 * x)` away from `x = 1 / 2`. -/
noncomputable def scaleInvPotentialDeriv1 (x : ℝ) : ℝ := 2 * x / (1 - 2 * x)

/-- Unfolding equality for `scaleInvPotentialDeriv1`. -/
theorem scaleInvPotentialDeriv1_def :
    scaleInvPotentialDeriv1 = fun x ↦ 2 * x / (1 - 2 * x) := by
  unfold scaleInvPotentialDeriv1; rfl

/-- Pointwise evaluation formula for `scaleInvPotentialDeriv1`. -/
@[simp, grind =] theorem scaleInvPotentialDeriv1_apply (x : ℝ) :
    scaleInvPotentialDeriv1 x = 2 * x / (1 - 2 * x) := by
  unfold scaleInvPotentialDeriv1; rfl

/-- Second derivative `V''(x) = 2 / (1 - 2 * x) ^ 2` away from `x = 1 / 2`. -/
noncomputable def scaleInvPotentialDeriv2 (x : ℝ) : ℝ := 2 / (1 - 2 * x) ^ 2

/-- Unfolding equality for `scaleInvPotentialDeriv2`. -/
theorem scaleInvPotentialDeriv2_def :
    scaleInvPotentialDeriv2 = fun x ↦ 2 / (1 - 2 * x) ^ 2 := by
  unfold scaleInvPotentialDeriv2; rfl

/-- Pointwise evaluation formula for `scaleInvPotentialDeriv2`. -/
@[simp, grind =] theorem scaleInvPotentialDeriv2_apply (x : ℝ) :
    scaleInvPotentialDeriv2 x = 2 / (1 - 2 * x) ^ 2 := by
  unfold scaleInvPotentialDeriv2; rfl

/-- Third derivative `V'''(x) = 8 / (1 - 2 * x) ^ 3` away from `x = 1 / 2`. -/
noncomputable def scaleInvPotentialDeriv3 (x : ℝ) : ℝ := 8 / (1 - 2 * x) ^ 3

/-- Unfolding equality for `scaleInvPotentialDeriv3`. -/
theorem scaleInvPotentialDeriv3_def :
    scaleInvPotentialDeriv3 = fun x ↦ 8 / (1 - 2 * x) ^ 3 := by
  unfold scaleInvPotentialDeriv3; rfl

/-- Pointwise evaluation formula for `scaleInvPotentialDeriv3`. -/
@[simp, grind =] theorem scaleInvPotentialDeriv3_apply (x : ℝ) :
    scaleInvPotentialDeriv3 x = 8 / (1 - 2 * x) ^ 3 := by
  unfold scaleInvPotentialDeriv3; rfl

/-- Fourth derivative `V''''(x) = 48 / (1 - 2 * x) ^ 4` away from `x = 1 / 2`. -/
noncomputable def scaleInvPotentialDeriv4 (x : ℝ) : ℝ := 48 / (1 - 2 * x) ^ 4

/-- Unfolding equality for `scaleInvPotentialDeriv4`. -/
theorem scaleInvPotentialDeriv4_def :
    scaleInvPotentialDeriv4 = fun x ↦ 48 / (1 - 2 * x) ^ 4 := by
  unfold scaleInvPotentialDeriv4; rfl

/-- Pointwise evaluation formula for `scaleInvPotentialDeriv4`. -/
@[simp, grind =] theorem scaleInvPotentialDeriv4_apply (x : ℝ) :
    scaleInvPotentialDeriv4 x = 48 / (1 - 2 * x) ^ 4 := by
  unfold scaleInvPotentialDeriv4; rfl

private lemma one_sub_two_mul_ne_zero {x : ℝ} (hx : x ≠ 1 / 2) : 1 - 2 * x ≠ 0 :=
  fun h ↦ hx (by linarith)

private lemma hasDerivAt_one_sub_two_mul (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x :=
  ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)

/-- Real-logarithm form of `scaleInvPotential` valid away from `x = 1 / 2`. -/
theorem scaleInvPotential_eq_sub_log_one_sub (x : ℝ) :
    scaleInvPotential x = -x - (1 / 2 : ℝ) * Real.log (1 - 2 * x) := by
  rw [scaleInvPotential_apply, Real.log_abs]

/-- `V` is differentiable with derivative `V'` on `ℝ \ {1 / 2}`. -/
theorem hasDerivAt_scaleInvPotential {x : ℝ} (hx : x ≠ 1 / 2) :
    HasDerivAt scaleInvPotential (scaleInvPotentialDeriv1 x) x := by
  have hne := one_sub_two_mul_ne_zero hx
  refine (((hasDerivAt_id x).neg.fun_sub (((hasDerivAt_one_sub_two_mul x).log hne).const_mul
    (1 / 2 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall
    scaleInvPotential_eq_sub_log_one_sub)).congr_deriv (by
    rw [scaleInvPotentialDeriv1_apply]; field_simp [hne]; ring)

/-- `V'` is differentiable with derivative `V''` on `ℝ \ {1 / 2}`. -/
theorem hasDerivAt_scaleInvPotentialDeriv1 {x : ℝ} (hx : x ≠ 1 / 2) :
    HasDerivAt scaleInvPotentialDeriv1 (scaleInvPotentialDeriv2 x) x := by
  have hne := one_sub_two_mul_ne_zero hx
  refine ((((hasDerivAt_id x).const_mul 2).fun_div (hasDerivAt_one_sub_two_mul x)
    hne).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      by simp [scaleInvPotentialDeriv1_apply])).congr_deriv (by
    dsimp [id_eq]; rw [scaleInvPotentialDeriv2_apply]; field_simp [hne]; ring)

/-- `V''` is differentiable with derivative `V'''` on `ℝ \ {1 / 2}`. -/
theorem hasDerivAt_scaleInvPotentialDeriv2 {x : ℝ} (hx : x ≠ 1 / 2) :
    HasDerivAt scaleInvPotentialDeriv2 (scaleInvPotentialDeriv3 x) x := by
  have hne := one_sub_two_mul_ne_zero hx
  refine (((hasDerivAt_const x (2 : ℝ)).fun_div ((hasDerivAt_one_sub_two_mul x).fun_pow 2)
    (pow_ne_zero 2 hne)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (scaleInvPotentialDeriv2_apply t).symm)).congr_deriv (by
    rw [scaleInvPotentialDeriv3_apply]; field_simp [hne]; ring)

/-- `V'''` is differentiable with derivative `V''''` on `ℝ \ {1 / 2}`. -/
theorem hasDerivAt_scaleInvPotentialDeriv3 {x : ℝ} (hx : x ≠ 1 / 2) :
    HasDerivAt scaleInvPotentialDeriv3 (scaleInvPotentialDeriv4 x) x := by
  have hne := one_sub_two_mul_ne_zero hx
  refine (((hasDerivAt_const x (8 : ℝ)).fun_div ((hasDerivAt_one_sub_two_mul x).fun_pow 3)
    (pow_ne_zero 3 hne)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (scaleInvPotentialDeriv3_apply t).symm)).congr_deriv (by
    rw [scaleInvPotentialDeriv4_apply]; field_simp [hne]; ring)

/-- `scaleInvPotential` is continuous on `(-∞, 1 / 2)`. -/
theorem continuousOn_scaleInvPotential_Iio : ContinuousOn scaleInvPotential (Iio (1 / 2)) :=
  fun _ hx ↦ (hasDerivAt_scaleInvPotential (ne_of_lt hx)).continuousAt.continuousWithinAt

/-- `scaleInvPotential` is continuous on `(1 / 2, ∞)`. -/
theorem continuousOn_scaleInvPotential_Ioi : ContinuousOn scaleInvPotential (Ioi (1 / 2)) :=
  fun _ hx ↦ (hasDerivAt_scaleInvPotential (ne_of_gt hx)).continuousAt.continuousWithinAt

/-- Equivalence between the `D = 2` scale-invariant ODE and Newton's equation `Γ'' = -V'(Γ)`. -/
theorem scaleInv_newton_iff {Γ Γ'' : ℝ → ℝ} {φ : ℝ} (hΓ : Γ φ ≠ 1 / 2) (hΓ'' : Γ'' φ ≠ 1) :
    -2 * Γ φ = (1 - Γ'' φ)⁻¹ - 1 ↔ Γ'' φ = -scaleInvPotentialDeriv1 (Γ φ) := by
  have h1 := one_sub_two_mul_ne_zero hΓ; rw [scaleInvPotentialDeriv1_apply]
  constructor <;> intro h
  · have hmul : (1 - Γ'' φ) * (1 - 2 * Γ φ) = 1 := by
      rw [show 1 - 2 * Γ φ = (1 - Γ'' φ)⁻¹ by linarith]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hΓ''.symm)
    have hdiv := eq_div_of_mul_eq h1 hmul; field_simp [h1] at hdiv ⊢; linarith
  · have hsub : 1 - Γ'' φ = (1 - 2 * Γ φ)⁻¹ := by rw [h]; field_simp [h1]; ring
    rw [hsub, inv_inv]; ring

/-- Explicit propagator identities for `Γ'' = -V'(Γ)` with `Γ ≠ 1 / 2`. -/
theorem scaleInv_propagator_eq {Γ Γ'' : ℝ → ℝ} {φ : ℝ} (hΓ : Γ φ ≠ 1 / 2)
    (h : Γ'' φ = -scaleInvPotentialDeriv1 (Γ φ)) :
    1 - Γ'' φ = (1 - 2 * Γ φ)⁻¹ ∧ (1 - Γ'' φ)⁻¹ = 1 - 2 * Γ φ ∧ Γ'' φ ≠ 1 := by
  have h1 := one_sub_two_mul_ne_zero hΓ
  have hsub : 1 - Γ'' φ = (1 - 2 * Γ φ)⁻¹ := by
    rw [h, scaleInvPotentialDeriv1_apply]; field_simp [h1]; ring
  exact ⟨hsub, by rw [hsub, inv_inv],
    fun heq ↦ inv_ne_zero h1 (by rw [heq, sub_self] at hsub; exact hsub.symm)⟩

/-- Equivalence between `IsScaleInvEffectiveAction 2` on `I` and `Γ'' = -V'(Γ)`
avoiding `1 / 2`. -/
theorem isScaleInvEffectiveAction_two_iff {Γ Γ' Γ'' : ℝ → ℝ} {I : Set ℝ} :
    IsScaleInvEffectiveAction 2 Γ Γ' Γ'' I ↔
      ∀ φ ∈ I, HasDerivAt Γ (Γ' φ) φ ∧ HasDerivAt Γ' (Γ'' φ) φ ∧
        Γ'' φ = -scaleInvPotentialDeriv1 (Γ φ) ∧ Γ φ ≠ 1 / 2 := by
  constructor <;> intro h φ hφ
  · have hne := h.ne_half_at_two hφ; obtain ⟨h1, h2, hne1, heq⟩ := h φ hφ
    exact ⟨h1, h2, (scaleInv_newton_iff hne hne1).mp
      (by simpa [show (1 - (2 : ℝ) / 2) = 0 by norm_num] using heq), hne⟩
  · obtain ⟨h1, h2, hnewt, hne⟩ := h φ hφ
    obtain ⟨_, hprop, hne1⟩ := scaleInv_propagator_eq hne hnewt
    refine ⟨h1, h2, hne1, ?_⟩
    rw [show (1 - (2 : ℝ) / 2) = 0 by norm_num, zero_mul, zero_mul, sub_zero, hprop]; ring

/-- Conservation of energy `(1 / 2) * (Γ' φ) ^ 2 + scaleInvPotential (Γ φ)` along any solution
on a convex interval `I` avoiding `1 / 2`. -/
theorem scaleInvEnergy_const {Γ Γ' : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hode : ∀ φ ∈ I, HasDerivAt Γ (Γ' φ) φ ∧ HasDerivAt Γ' (-scaleInvPotentialDeriv1 (Γ φ)) φ ∧
      Γ φ ≠ 1 / 2) {φ₀ φ : ℝ} (hφ₀ : φ₀ ∈ I) (hφ : φ ∈ I) :
    (1 / 2 : ℝ) * (Γ' φ) ^ 2 + scaleInvPotential (Γ φ) =
      (1 / 2 : ℝ) * (Γ' φ₀) ^ 2 + scaleInvPotential (Γ φ₀) := by
  let Efun : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (Γ' t) ^ 2 + scaleInvPotential (Γ t)
  have hd : ∀ t ∈ I, HasDerivAt Efun 0 t := fun t ht ↦ let ⟨h1, h2, hne⟩ := hode t ht
    (((h2.fun_pow 2).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_scaleInvPotential hne).comp t h1)).congr_deriv (by dsimp; ring)
  have hseg : ∀ a b, a ∈ I → b ∈ I → a < b → Efun b = Efun a := fun a b ha hb hab ↦ by
    have hsub := hI.ordConnected.out ha hb
    obtain ⟨_, _, h⟩ := mvt_diff_eq hab
      (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
      fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht))
    linarith
  rcases lt_trichotomy φ₀ φ with h | rfl | h
  exacts [hseg φ₀ φ hφ₀ hφ h, rfl, (hseg φ φ₀ hφ hφ₀ h).symm]

theorem scaleInvPotential_zero : scaleInvPotential 0 = 0 := by simp
theorem scaleInvPotentialDeriv1_zero : scaleInvPotentialDeriv1 0 = 0 := by simp
theorem scaleInvPotentialDeriv2_zero : scaleInvPotentialDeriv2 0 = 2 := by simp

/-- Positivity of `V''(x)` on `ℝ \ {1 / 2}`. -/
theorem scaleInvPotentialDeriv2_pos {x : ℝ} (hx : x ≠ 1 / 2) : 0 < scaleInvPotentialDeriv2 x :=
  div_pos two_pos (sq_pos_of_ne_zero (one_sub_two_mul_ne_zero hx))

/-- `V'` is strictly increasing on `(-∞, 1 / 2)`. -/
theorem scaleInvPotentialDeriv1_strictMonoOn_Iio :
    StrictMonoOn scaleInvPotentialDeriv1 (Iio (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iio (1 / 2)) (fun _ hx ↦
    (hasDerivAt_scaleInvPotentialDeriv1 (ne_of_lt hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ by rw [interior_Iio] at hx
                  rw [(hasDerivAt_scaleInvPotentialDeriv1 (ne_of_lt hx)).deriv]
                  exact scaleInvPotentialDeriv2_pos (ne_of_lt hx)

/-- `V'(x) < 0` for `x < 0`. -/
theorem scaleInvPotentialDeriv1_neg {x : ℝ} (hx : x < 0) : scaleInvPotentialDeriv1 x < 0 := by
  simpa using scaleInvPotentialDeriv1_strictMonoOn_Iio (by linarith : x < 1 / 2) (by norm_num) hx

/-- `0 < V'(x)` for `x ∈ (0, 1 / 2)`. -/
theorem scaleInvPotentialDeriv1_pos {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1 / 2) :
    0 < scaleInvPotentialDeriv1 x := by
  simpa using scaleInvPotentialDeriv1_strictMonoOn_Iio (by norm_num) hx₁ hx₀

/-- `V` is strictly decreasing on `(-∞, 0]`. -/
theorem scaleInvPotential_strictAntiOn_Iic_zero : StrictAntiOn scaleInvPotential (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0)
    (continuousOn_scaleInvPotential_Iio.mono fun _ hx ↦ lt_of_le_of_lt hx (by norm_num))
    fun x hx ↦ by rw [interior_Iic] at hx
                  rw [(hasDerivAt_scaleInvPotential (by linarith [mem_Iio.mp hx])).deriv]
                  exact scaleInvPotentialDeriv1_neg hx

/-- `V` is strictly increasing on `[0, 1 / 2)`. -/
theorem scaleInvPotential_strictMonoOn_Ico_zero : StrictMonoOn scaleInvPotential (Ico 0 (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 (1 / 2))
    (continuousOn_scaleInvPotential_Iio.mono fun _ hx ↦ hx.2) fun x hx ↦ by
      rw [interior_Ico] at hx; rw [(hasDerivAt_scaleInvPotential (ne_of_lt hx.2)).deriv]
      exact scaleInvPotentialDeriv1_pos hx.1 hx.2

/-- Non-negativity of `V` on `(-∞, 1 / 2)`. -/
theorem scaleInvPotential_nonneg {x : ℝ} (hx : x < 1 / 2) : 0 ≤ scaleInvPotential x := by
  rcases le_or_gt x 0 with hle | hgt
  · exact scaleInvPotential_zero ▸ scaleInvPotential_strictAntiOn_Iic_zero.antitoneOn hle le_rfl hle
  · exact scaleInvPotential_zero ▸
      scaleInvPotential_strictMonoOn_Ico_zero.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hx⟩ hgt.le

/-- Strict positivity of `V(x)` away from `0` on `(-∞, 1 / 2)`. -/
theorem scaleInvPotential_pos {x : ℝ} (hx : x < 1 / 2) (hne : x ≠ 0) : 0 < scaleInvPotential x := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact scaleInvPotential_zero ▸ scaleInvPotential_strictAntiOn_Iic_zero hlt.le le_rfl hlt
  · exact scaleInvPotential_zero ▸
      scaleInvPotential_strictMonoOn_Ico_zero ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hx⟩ hgt

/-- `V(x) → ∞` as `x → -∞`. -/
theorem tendsto_scaleInvPotential_atBot : Tendsto scaleInvPotential atBot atTop := by
  rw [tendsto_atTop]; intro M
  filter_upwards [eventually_le_atBot (min (-9 : ℝ) (2 - 2 * M))] with x hx
  have hx9 := hx.trans (min_le_left _ _); have hxM := hx.trans (min_le_right _ _)
  have hpos : 0 < 1 - 2 * x := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - 2 * x) := Real.sqrt_pos.mpr hpos
  have hsq_le : Real.sqrt (1 - 2 * x) ≤ -x / 2 := (Real.sqrt_le_left (by linarith)).mpr
    (by nlinarith [sq_nonneg (x + 9)])
  have hlog : Real.log (1 - 2 * x) ≤ 2 * (Real.sqrt (1 - 2 * x) - 1) := by
    have h1 : Real.log (1 - 2 * x) = 2 * Real.log (Real.sqrt (1 - 2 * x)) := by
      rw [two_mul (Real.log _), ← Real.log_mul hsq_pos.ne' hsq_pos.ne', Real.mul_self_sqrt hpos.le]
    linarith [Real.log_le_sub_one_of_pos hsq_pos]
  rw [scaleInvPotential_eq_sub_log_one_sub]; linarith

private lemma tendsto_scaleInvPotential_nhdsNE_half :
    Tendsto scaleInvPotential (𝓝[≠] (1 / 2)) atTop := by
  have hsub : Tendsto (fun x : ℝ ↦ |1 - 2 * x|) (𝓝[≠] (1 / 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa [show |1 - 2 * (1 / 2 : ℝ)| = 0 by norm_num] using
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ |1 - 2 * x|) (1 / 2)).tendsto.mono_left
          nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hx ↦
        abs_pos.mpr (one_sub_two_mul_ne_zero (mem_compl_singleton_iff.mp hx)))
  have hlog := (tendsto_neg_atTop_iff.mpr
    (Real.tendsto_log_nhdsGT_zero.comp hsub)).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  exact ((continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add_atTop
    hlog).congr fun x ↦ by dsimp [Function.comp_def]; rw [scaleInvPotential_apply]; ring

/-- `V(x) → ∞` as `x → (1 / 2)⁻`. -/
theorem tendsto_scaleInvPotential_nhdsLT_half : Tendsto scaleInvPotential (𝓝[<] (1 / 2)) atTop :=
  tendsto_scaleInvPotential_nhdsNE_half.mono_left (nhdsWithin_mono _ fun _ ↦ ne_of_lt)

/-- `V'(x) < -1` on `(1 / 2, ∞)`. -/
theorem scaleInvPotentialDeriv1_lt_neg_one {x : ℝ} (hx : 1 / 2 < x) :
    scaleInvPotentialDeriv1 x < -1 := by
  rw [scaleInvPotentialDeriv1_apply, div_lt_iff_of_neg (by linarith)]; linarith

/-- `V'(x) < 0` on `(1 / 2, ∞)`. -/
theorem scaleInvPotentialDeriv1_neg_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    scaleInvPotentialDeriv1 x < 0 := (scaleInvPotentialDeriv1_lt_neg_one hx).trans (by norm_num)

/-- `V` is strictly decreasing on `(1 / 2, ∞)`. -/
theorem scaleInvPotential_strictAntiOn_Ioi_half :
    StrictAntiOn scaleInvPotential (Ioi (1 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Ioi (1 / 2)) continuousOn_scaleInvPotential_Ioi fun x hx ↦ by
    rw [interior_Ioi] at hx; rw [(hasDerivAt_scaleInvPotential (ne_of_gt hx)).deriv]
    exact scaleInvPotentialDeriv1_neg_of_half_lt hx

/-- `V(x) → ∞` as `x → (1 / 2)⁺`. -/
theorem tendsto_scaleInvPotential_nhdsGT_half : Tendsto scaleInvPotential (𝓝[>] (1 / 2)) atTop :=
  tendsto_scaleInvPotential_nhdsNE_half.mono_left (nhdsWithin_mono _ fun _ ↦ ne_of_gt)

/-- `V(x) → -∞` as `x → ∞`. -/
theorem tendsto_scaleInvPotential_atTop : Tendsto scaleInvPotential atTop atBot := by
  refine tendsto_atBot_mono' _ ?_ tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hlog : 0 ≤ Real.log (2 * x - 1) := Real.log_nonneg (by linarith)
  rw [scaleInvPotential_apply, abs_of_neg (by linarith : 1 - 2 * x < 0),
    show -(1 - 2 * x) = 2 * x - 1 by ring]; linarith

/-! ### Section 3: Exact Lambert `W` turning points -/

/-- Lower turning point `γ⁻(E) = 1 / 2 + (1 / 2) * W₋₁(-exp(-2 * E - 1))`. -/
noncomputable def turningPointNeg (E : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * Real.lambertWNeg (-Real.exp (-2 * E - 1))

/-- Unfolding equality for `turningPointNeg`. -/
theorem turningPointNeg_def :
    turningPointNeg = fun E ↦ 1 / 2 + 1 / 2 * Real.lambertWNeg (-Real.exp (-2 * E - 1)) := by
  unfold turningPointNeg; rfl

/-- Pointwise evaluation formula for `turningPointNeg`. -/
@[simp, grind =] theorem turningPointNeg_apply (E : ℝ) :
    turningPointNeg E = 1 / 2 + 1 / 2 * Real.lambertWNeg (-Real.exp (-2 * E - 1)) := by
  unfold turningPointNeg; rfl

/-- Upper turning point `γ⁺(E) = 1 / 2 + (1 / 2) * W₀(-exp(-2 * E - 1))`. -/
noncomputable def turningPointPos (E : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * Real.lambertW (-Real.exp (-2 * E - 1))

/-- Unfolding equality for `turningPointPos`. -/
theorem turningPointPos_def :
    turningPointPos = fun E ↦ 1 / 2 + 1 / 2 * Real.lambertW (-Real.exp (-2 * E - 1)) := by
  unfold turningPointPos; rfl

/-- Pointwise evaluation formula for `turningPointPos`. -/
@[simp, grind =] theorem turningPointPos_apply (E : ℝ) :
    turningPointPos E = 1 / 2 + 1 / 2 * Real.lambertW (-Real.exp (-2 * E - 1)) := by
  unfold turningPointPos; rfl

/-- Non-periodic turning point `γ(E) = 1 / 2 + (1 / 2) * W₀(exp(-2 * E - 1))` on `(1 / 2, ∞)`. -/
noncomputable def nonperiodicTurningPoint (E : ℝ) : ℝ :=
  1 / 2 + 1 / 2 * Real.lambertW (Real.exp (-2 * E - 1))

/-- Unfolding equality for `nonperiodicTurningPoint`. -/
theorem nonperiodicTurningPoint_def : nonperiodicTurningPoint =
    fun E ↦ 1 / 2 + 1 / 2 * Real.lambertW (Real.exp (-2 * E - 1)) := by
  unfold nonperiodicTurningPoint; rfl

/-- Pointwise evaluation formula for `nonperiodicTurningPoint`. -/
@[simp, grind =] theorem nonperiodicTurningPoint_apply (E : ℝ) :
    nonperiodicTurningPoint E = 1 / 2 + 1 / 2 * Real.lambertW (Real.exp (-2 * E - 1)) := by
  unfold nonperiodicTurningPoint; rfl

theorem turningPointNeg_zero : turningPointNeg 0 = 0 := by
  simp [Real.lambertWNeg_neg_exp_neg_one]

theorem turningPointPos_zero : turningPointPos 0 = 0 := by
  simp [Real.lambertW_neg_exp_neg_one]

private lemma neg_exp_bounds {E : ℝ} (hE : 0 < E) :
    -Real.exp (-1) < -Real.exp (-2 * E - 1) ∧ -Real.exp (-2 * E - 1) < 0 :=
  ⟨neg_lt_neg (Real.exp_lt_exp.mpr (by linarith)), neg_lt_zero.mpr (Real.exp_pos _)⟩

/-- For `E > 0`, `γ⁻(E) < 0`. -/
theorem turningPointNeg_lt_zero {E : ℝ} (hE : 0 < E) : turningPointNeg E < 0 := by
  have hb := neg_exp_bounds hE
  linarith [Real.lambertWNeg_lt_neg_one hb.1 hb.2, turningPointNeg_apply E]

/-- For `E > 0`, `0 < γ⁺(E)`. -/
theorem turningPointPos_pos {E : ℝ} (hE : 0 < E) : 0 < turningPointPos E := by
  linarith [Real.lambertW_neg_one_lt (neg_exp_bounds hE).1, turningPointPos_apply E]

/-- For `E > 0`, `γ⁺(E) < 1 / 2`. -/
theorem turningPointPos_lt_half {E : ℝ} (hE : 0 < E) : turningPointPos E < 1 / 2 := by
  have hb := neg_exp_bounds hE
  have hW := Real.lambertW_zero ▸ Real.lambertW_strictMonoOn hb.1.le
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le hb.2
  linarith [turningPointPos_apply E]

private lemma scaleInvPotential_eq_iff_mul_exp_of_lt_half {E x : ℝ} (hx : x < 1 / 2) :
    scaleInvPotential x = E ↔ (2 * x - 1) * Real.exp (2 * x - 1) = -Real.exp (-2 * E - 1) := by
  have hpos : 0 < 1 - 2 * x := by linarith
  rw [scaleInvPotential_eq_sub_log_one_sub]
  constructor <;> intro h
  · have hexp := congrArg Real.exp (by linarith : Real.log (1 - 2 * x) + (2 * x - 1) = -2 * E - 1)
    rw [Real.exp_add, Real.exp_log hpos] at hexp; linarith
  · have hlog := congrArg Real.log
      (by linarith : (1 - 2 * x) * Real.exp (2 * x - 1) = Real.exp (-2 * E - 1))
    rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hlog; linarith

/-- Complete characterization of `V(x) = E` on `(-∞, 1 / 2)` for `E > 0`. -/
theorem scaleInvPotential_eq_iff_of_lt_half {E x : ℝ} (hE : 0 < E) (hx : x < 1 / 2) :
    scaleInvPotential x = E ↔ x = turningPointNeg E ∨ x = turningPointPos E := by
  have hb := neg_exp_bounds hE
  rw [scaleInvPotential_eq_iff_mul_exp_of_lt_half hx,
    Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hb.1 hb.2, turningPointNeg_apply,
    turningPointPos_apply]
  exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inr (by linarith)) (fun _ ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun _ ↦ Or.inr (by linarith)) (fun _ ↦ Or.inl (by linarith))⟩

/-- `V(γ⁻(E)) = E` for `E ≥ 0`. -/
theorem scaleInvPotential_turningPointNeg {E : ℝ} (hE : 0 ≤ E) :
    scaleInvPotential (turningPointNeg E) = E := by
  rcases eq_or_lt_of_le hE with rfl | hlt; · simp
  exact (scaleInvPotential_eq_iff_of_lt_half hlt
    (by linarith [turningPointNeg_lt_zero hlt])).mpr (Or.inl rfl)

/-- `V(γ⁺(E)) = E` for `E ≥ 0`. -/
theorem scaleInvPotential_turningPointPos {E : ℝ} (hE : 0 ≤ E) :
    scaleInvPotential (turningPointPos E) = E := by
  rcases eq_or_lt_of_le hE with rfl | hlt; · simp
  exact (scaleInvPotential_eq_iff_of_lt_half hlt (turningPointPos_lt_half hlt)).mpr (Or.inr rfl)

/-- Uniqueness of the negative turning point `γ⁻(E)`. -/
theorem turningPointNeg_unique {E x : ℝ} (hE : 0 < E) (hx : x < 0)
    (hV : scaleInvPotential x = E) : x = turningPointNeg E := by
  rcases (scaleInvPotential_eq_iff_of_lt_half hE (by linarith)).mp hV with rfl | rfl
  · rfl
  · linarith [turningPointPos_pos hE]

/-- Uniqueness of the positive turning point `γ⁺(E)`. -/
theorem turningPointPos_unique {E x : ℝ} (hE : 0 < E) (hx₀ : 0 < x) (hx₁ : x < 1 / 2)
    (hV : scaleInvPotential x = E) : x = turningPointPos E := by
  rcases (scaleInvPotential_eq_iff_of_lt_half hE hx₁).mp hV with rfl | rfl
  · linarith [turningPointNeg_lt_zero hE]
  · rfl

/-- `V(x) < E` strictly inside `(γ⁻(E), γ⁺(E))`. -/
theorem scaleInvPotential_lt_of_mem_Ioo {E x : ℝ} (hE : 0 < E)
    (hx : x ∈ Ioo (turningPointNeg E) (turningPointPos E)) : scaleInvPotential x < E := by
  rcases le_or_gt x 0 with hle | hgt
  · exact scaleInvPotential_turningPointNeg hE.le ▸
      scaleInvPotential_strictAntiOn_Iic_zero (turningPointNeg_lt_zero hE).le hle hx.1
  · exact scaleInvPotential_turningPointPos hE.le ▸ scaleInvPotential_strictMonoOn_Ico_zero
      ⟨hgt.le, hx.2.trans (turningPointPos_lt_half hE)⟩
      ⟨(turningPointPos_pos hE).le, turningPointPos_lt_half hE⟩ hx.2

/-- Sublevel characterization `V(x) ≤ E ↔ x ∈ [γ⁻(E), γ⁺(E)]` on `(-∞, 1 / 2)`. -/
theorem scaleInvPotential_le_iff_mem_Icc {E x : ℝ} (hE : 0 < E) (hx : x < 1 / 2) :
    scaleInvPotential x ≤ E ↔ x ∈ Icc (turningPointNeg E) (turningPointPos E) := by
  constructor
  · intro hle; refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt; linarith [scaleInvPotential_turningPointNeg hE.le,
        scaleInvPotential_strictAntiOn_Iic_zero (hlt.le.trans (turningPointNeg_lt_zero hE).le)
          (turningPointNeg_lt_zero hE).le hlt]
    · by_contra hlt; push Not at hlt; linarith [scaleInvPotential_turningPointPos hE.le,
        scaleInvPotential_strictMonoOn_Ico_zero ⟨(turningPointPos_pos hE).le,
          turningPointPos_lt_half hE⟩ ⟨(turningPointPos_pos hE).le.trans hlt.le, hx⟩ hlt]
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact (scaleInvPotential_turningPointNeg hE.le).le
    · rcases eq_or_lt_of_le h2 with rfl | h2'
      exacts [(scaleInvPotential_turningPointPos hE.le).le,
        (scaleInvPotential_lt_of_mem_Ioo hE ⟨h1', h2'⟩).le]

/-- `γ⁻` is strictly decreasing on `[0, ∞)`. -/
theorem turningPointNeg_strictAntiOn : StrictAntiOn turningPointNeg (Ici 0) := by
  intro E₁ hE₁ E₂ _ hlt
  have h1 := neg_le_neg (Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hE₁] : -2 * E₁ - 1 ≤ -1))
  have h3 := neg_lt_neg (Real.exp_lt_exp.mpr (by linarith : -2 * E₂ - 1 < -2 * E₁ - 1))
  rw [turningPointNeg_apply, turningPointNeg_apply]; linarith [Real.lambertWNeg_strictAntiOn
    ⟨h1, neg_lt_zero.mpr (Real.exp_pos _)⟩ ⟨h1.trans h3.le, neg_lt_zero.mpr (Real.exp_pos _)⟩ h3]

/-- `γ⁺` is strictly increasing on `[0, ∞)`. -/
theorem turningPointPos_strictMonoOn : StrictMonoOn turningPointPos (Ici 0) := by
  intro E₁ hE₁ E₂ _ hlt
  have h1 := neg_le_neg (Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hE₁] : -2 * E₁ - 1 ≤ -1))
  have h3 := neg_lt_neg (Real.exp_lt_exp.mpr (by linarith : -2 * E₂ - 1 < -2 * E₁ - 1))
  rw [turningPointPos_apply, turningPointPos_apply]
  linarith [Real.lambertW_strictMonoOn h1 (h1.trans h3.le) h3]

/-- For every `E : ℝ`, `1 / 2 < γ(E)`. -/
theorem half_lt_nonperiodicTurningPoint (E : ℝ) : 1 / 2 < nonperiodicTurningPoint E := by
  rw [nonperiodicTurningPoint_apply]; linarith [Real.lambertW_pos (Real.exp_pos (-2 * E - 1))]

/-- `V(γ(E)) = E` for every `E : ℝ`. -/
theorem scaleInvPotential_nonperiodicTurningPoint (E : ℝ) :
    scaleInvPotential (nonperiodicTurningPoint E) = E := by
  have hpos := Real.lambertW_pos (Real.exp_pos (-2 * E - 1))
  have hexp_log := congrArg Real.log (Real.lambertW_mul_exp
    ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos (-2 * E - 1)).le))
  rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hexp_log
  rw [scaleInvPotential_apply, nonperiodicTurningPoint_apply,
    show 1 - 2 * (1 / 2 + 1 / 2 * Real.lambertW (Real.exp (-2 * E - 1))) =
      -Real.lambertW (Real.exp (-2 * E - 1)) by ring, abs_neg, abs_of_pos hpos]; linarith

/-- Equivalence `V(x) = E ↔ x = γ(E)` on `(1 / 2, ∞)`. -/
theorem scaleInvPotential_eq_iff_of_half_lt {E x : ℝ} (hx : 1 / 2 < x) :
    scaleInvPotential x = E ↔ x = nonperiodicTurningPoint E :=
  ⟨fun h ↦ scaleInvPotential_strictAntiOn_Ioi_half.injOn hx (half_lt_nonperiodicTurningPoint E)
    (h.trans (scaleInvPotential_nonperiodicTurningPoint E).symm),
    fun h ↦ h ▸ scaleInvPotential_nonperiodicTurningPoint E⟩

/-- Sublevel equivalence `V(x) ≤ E ↔ γ(E) ≤ x` on `(1 / 2, ∞)`. -/
theorem scaleInvPotential_le_iff_of_half_lt {E x : ℝ} (hx : 1 / 2 < x) :
    scaleInvPotential x ≤ E ↔ nonperiodicTurningPoint E ≤ x := by
  have hV := scaleInvPotential_nonperiodicTurningPoint E
  have hγ := half_lt_nonperiodicTurningPoint E
  constructor <;> intro h
  · by_contra hlt; push Not at hlt; linarith [scaleInvPotential_strictAntiOn_Ioi_half hx hγ hlt]
  · exact hV ▸ scaleInvPotential_strictAntiOn_Ioi_half.antitoneOn hγ hx h

/-- Strict sublevel equivalence `V(x) < E ↔ γ(E) < x` on `(1 / 2, ∞)`. -/
theorem scaleInvPotential_lt_iff_of_half_lt {E x : ℝ} (hx : 1 / 2 < x) :
    scaleInvPotential x < E ↔ nonperiodicTurningPoint E < x := by
  have hV := scaleInvPotential_nonperiodicTurningPoint E
  have hγ := half_lt_nonperiodicTurningPoint E
  constructor <;> intro h
  · by_contra hle; push Not at hle
    linarith [scaleInvPotential_strictAntiOn_Ioi_half.antitoneOn hx hγ hle]
  · exact hV ▸ scaleInvPotential_strictAntiOn_Ioi_half hγ hx h

end Papers.arxiv_2610_12653
