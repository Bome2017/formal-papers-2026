module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Jesse van Rhijn, Marc Uetz,
   Wick Wijnholds, "Physics-Informed Mixed Integer Programming Methods for Optimal Patch
   Antennas", arXiv:2610.28879v1, https://arxiv.org/abs/2610.28879v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_28879.Defs

/-!
# Input Impedance Reformulations, Polarization Purity, and Return Loss

This module formalizes the linear rectangular and binary wedge input-impedance reformulations,
the resistance-based input-power upper bound, linear and circular polarization purity and their
convex second-order cone optimization formulations, and the reflection-coefficient and return-loss
bandwidth metrics from Ruben Hoeksma, Jesse van Rhijn, Marc Uetz, and Wick Wijnholds,
*Physics-Informed Mixed Integer Programming Methods for Optimal Patch Antennas*
(`arXiv:2610.28879v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28879.inputImpedance`, `socp_impedance_lower_bound_iff`, `ImpedanceBounds`:
  scaled antenna input impedance, second-order cone magnitude lower bound, and rectangular
  resistance/reactance box bounds.
* `Papers.arxiv_2610_28879.ImpedanceRectConstraints`, `thm_impedance_rectangular_submesh_mp`,
  `thm_impedance_rectangular_mp`, `thm_impedance_rectangular_mpr`: exact linear auxiliary-variable
  reformulation of rectangular input-impedance constraints.
* `Papers.arxiv_2610_28879.ImpedanceWedgeConstraints`, `impedanceWedge_feed_re_pos`,
  `thm_impedance_wedge_submesh_mp`, `thm_impedance_wedge_mp`, `thm_impedance_wedge_mpr`: exact
  binary-wedge linear reformulation of rectangular input-impedance constraints.
* `Papers.arxiv_2610_28879.input_power_le_of_resistance_lower_bound`: upper bound
  `V_in ^ 2 / R_min` on input power induced by a positive minimum input resistance.
* `Papers.arxiv_2610_28879.IsPureLinearPolarized`, `IsPureCircularPolarized`,
  `exists_isLinearPolMIPOptimal`, `exists_isCircularPolMIPOptimal`, `lem_polarization_linear`,
  `lem_polarization_circular`, `exists_lem_polarization_linear`,
  `exists_lem_polarization_linear_submesh`, `exists_lem_polarization_circular`,
  `exists_lem_polarization_circular_submesh`: polarization purity definitions, global MISOCP
  attainment, and exactness of the convex MISOCP polarization constraints at optimal solutions.
* `Papers.arxiv_2610_28879.reflectionCoeff`, `one_sub_norm_sq_reflectionCoeff`, `returnLossDB`,
  `returnLossDB_le_neg_ten_iff`, `optimized_patch_impedance_metrics`: antenna reflection
  coefficient, accepted power fraction (`1 - |Γ|^2 = 1000000 / 1001521 ≈ 99.85% > 99.8%` at
  `Z_in = 50 - 3.9i Ω` against `Z_0 = 50 Ω`), and return loss in decibels.

## Source correspondence

* Section 4.2 (`\label{sec: impedance}`, `eq: impedance definition`, `eq: impedance lower bound`,
  `\label{lem: impedance rectangular}`, `\label{lem: impedance wedge}`, `eq: pmax`):
  `inputImpedance`, `socp_impedance_lower_bound_iff`, `ImpedanceBounds`,
  `ImpedanceRectConstraints`, `thm_impedance_rectangular_submesh_mp`,
  `thm_impedance_rectangular_mp`, `thm_impedance_rectangular_mpr`, `ImpedanceWedgeConstraints`,
  `impedanceWedge_feed_re_pos`, `thm_impedance_wedge_submesh_mp`, `thm_impedance_wedge_mp`,
  `thm_impedance_wedge_mpr`, `input_power_le_of_resistance_lower_bound`.
* Section 4.3 (`\label{sec: polarization}`, `\label{def: polarization}`,
  `\label{lem: polarization}`): `IsPureLinearPolarized`, `IsPureCircularPolarized`,
  `LinearPolMIPFeasible`, `IsLinearPolMIPOptimal`, `CircularPolMIPFeasible`,
  `IsCircularPolMIPOptimal`, `exists_isLinearPolMIPOptimal`, `exists_isCircularPolMIPOptimal`,
  `lem_polarization_linear`, `lem_polarization_linear_submesh`, `lem_polarization_circular`,
  `lem_polarization_circular_submesh`, `exists_lem_polarization_linear`,
  `exists_lem_polarization_linear_submesh`, `exists_lem_polarization_circular`,
  `exists_lem_polarization_circular_submesh`.
* Section 5.1 (`\label{section: patch}`, `main.tex` lines 1569–1595): `reflectionCoeff`,
  `one_sub_norm_sq_reflectionCoeff`, `norm_reflectionCoeff_le_one`, `returnLossDB`,
  `returnLossDB_le_neg_ten_iff`, `accepted_power_ge_nine_tenths_of_returnLossDB_le_neg_ten`,
  `optimized_patch_impedance_metrics`.
-/

public section

namespace Papers.arxiv_2610_28879

open MeasureTheory Metric
open scoped Matrix ComplexOrder

/-! ### Section 4.2: Input Impedance Reformulations and Power Upper Bound -/

/-- Scaled antenna input impedance `Z_in = (V_in · z) / (c_feedᵀ I)` associated with feed voltage
`V_in`, complex phase/scaling factor `z`, feed weight vector `c_feed`, and current vector `I`. -/
noncomputable def inputImpedance {B : Type*} [Fintype B] (V_in : ℝ) (z : ℂ)
    (c_feed I : B → ℂ) : ℂ :=
  ((V_in : ℂ) * z) / (c_feed ⬝ᵥ I)

lemma inputImpedance_def {B : Type*} [Fintype B] :
    inputImpedance (B := B) =
      fun (V_in : ℝ) (z : ℂ) (c_feed I : B → ℂ) ↦ ((V_in : ℂ) * z) / (c_feed ⬝ᵥ I) := by
  rfl

@[simp]
lemma inputImpedance_apply {B : Type*} [Fintype B] (V_in : ℝ) (z : ℂ) (c_feed I : B → ℂ) :
    inputImpedance V_in z c_feed I = ((V_in : ℂ) * z) / (c_feed ⬝ᵥ I) := by
  rfl

/-- Equivalence between a lower bound on the unscaled input-impedance magnitude and a second-order
cone upper bound on the feed current magnitude. -/
theorem socp_impedance_lower_bound_iff {B : Type*} [Fintype B] {V_in : ℝ} {Z_0 : ℂ}
    {c_feed I : B → ℂ} (hV : 0 < V_in) (hZ0 : Z_0 ≠ 0) (hI : c_feed ⬝ᵥ I ≠ 0) :
    ‖Z_0‖ ≤ ‖(V_in : ℂ) / (c_feed ⬝ᵥ I)‖ ↔ ‖c_feed ⬝ᵥ I‖ ≤ V_in / ‖Z_0‖ := by
  have hZ0_pos : 0 < ‖Z_0‖ := norm_pos_iff.mpr hZ0
  have hI_pos : 0 < ‖c_feed ⬝ᵥ I‖ := norm_pos_iff.mpr hI
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hV.le, le_div_iff₀ hI_pos,
    le_div_iff₀ hZ0_pos, mul_comm]

/-- Rectangular box bounds on the real part (input resistance) and imaginary part (input
reactance) of the antenna input impedance, with nonzero feed current. -/
def ImpedanceBounds {B : Type*} [Fintype B] (V_in R_min R_max X_min X_max : ℝ) (z : ℂ)
    (c_feed I : B → ℂ) : Prop :=
  c_feed ⬝ᵥ I ≠ 0 ∧
    R_min ≤ (inputImpedance V_in z c_feed I).re ∧
    (inputImpedance V_in z c_feed I).re ≤ R_max ∧
    X_min ≤ (inputImpedance V_in z c_feed I).im ∧
    (inputImpedance V_in z c_feed I).im ≤ X_max

@[simp]
lemma impedanceBounds_iff {B : Type*} [Fintype B] {V_in R_min R_max X_min X_max : ℝ} {z : ℂ}
    {c_feed I : B → ℂ} :
    ImpedanceBounds V_in R_min R_max X_min X_max z c_feed I ↔
      c_feed ⬝ᵥ I ≠ 0 ∧
        R_min ≤ (inputImpedance V_in z c_feed I).re ∧
        (inputImpedance V_in z c_feed I).re ≤ R_max ∧
        X_min ≤ (inputImpedance V_in z c_feed I).im ∧
        (inputImpedance V_in z c_feed I).im ≤ X_max := by
  rfl

/-- Strictly positive minimum input resistance forces both the feed current and the complex
scaling factor `z` to be nonzero, even without assuming `c_feed ⬝ᵥ I ≠ 0` a priori. -/
theorem feed_and_z_ne_zero_of_resistance_lower_bound {B : Type*} [Fintype B]
    {V_in R_min : ℝ} {z : ℂ} {c_feed I : B → ℂ}
    (hR : 0 < R_min) (hle : R_min ≤ (inputImpedance V_in z c_feed I).re) :
    c_feed ⬝ᵥ I ≠ 0 ∧ z ≠ 0 := by
  constructor
  · intro h0
    rw [inputImpedance_apply, h0, div_zero, Complex.zero_re] at hle
    linarith
  · intro hz
    rw [inputImpedance_apply, hz, mul_zero, zero_div, Complex.zero_re] at hle
    linarith

/-- Linear auxiliary-variable constraints normalizing the auxiliary feed current to `1` and
bounding input resistance and reactance via real scalars `a` and `b`. -/
def ImpedanceRectConstraints {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (V_in R_min R_max X_min X_max : ℝ)
    (c_feed : B → ℂ) (y : B → ℝ) (J : B → ℂ) (a b : ℝ) : Prop :=
  (∀ f : B, y f = 1 → (M.Z *ᵥ J) f = ((a : ℂ) + Complex.I * (b : ℂ)) * M.excitation f) ∧
    (∀ f : B, y f = 0 → J f = 0) ∧
    (c_feed ⬝ᵥ J).im = 0 ∧
    (c_feed ⬝ᵥ J).re = 1 ∧
    R_min ≤ V_in * a ∧ V_in * a ≤ R_max ∧
    X_min ≤ V_in * b ∧ V_in * b ≤ X_max

@[simp]
lemma impedanceRectConstraints_iff {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {y : B → ℝ} {J : B → ℂ} {a b : ℝ} :
    ImpedanceRectConstraints M V_in R_min R_max X_min X_max c_feed y J a b ↔
      (∀ f : B, y f = 1 → (M.Z *ᵥ J) f = ((a : ℂ) + Complex.I * (b : ℂ)) * M.excitation f) ∧
        (∀ f : B, y f = 0 → J f = 0) ∧
        (c_feed ⬝ᵥ J).im = 0 ∧
        (c_feed ⬝ᵥ J).re = 1 ∧
        R_min ≤ V_in * a ∧ V_in * a ≤ R_max ∧
        X_min ≤ V_in * b ∧ V_in * b ≤ X_max := by
  rfl

private lemma dotProduct_extendZero {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (T' : Finset (Finset V)) (c : B → ℂ)
    (I_sub : M.ActiveBasis T' → ℂ) :
    c ⬝ᵥ M.extendZero T' I_sub = M.restrictVec T' c ⬝ᵥ I_sub := by
  simp only [dotProduct, BEMDiscretization.restrictVec_apply]
  classical
  calc
    ∑ f : B, c f * M.extendZero T' I_sub f
      = ∑ f ∈ Finset.univ.filter (fun f : B ↦ M.basisSupp f ⊆ T'),
          c f * M.extendZero T' I_sub f := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_
          rw [Finset.mem_filter] at hf
          have hnot : ¬ M.basisSupp f ⊆ T' := fun h ↦ hf ⟨Finset.mem_univ f, h⟩
          rw [M.extendZero_of_not_subset I_sub hnot, mul_zero]
    _ = ∑ f : M.ActiveBasis T', c f.1 * I_sub f := by
          refine Finset.sum_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨f, hf⟩ _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩, rfl⟩)
            fun f hf ↦ ?_
          rw [M.extendZero_of_subset I_sub (Finset.mem_filter.mp hf).2]

private lemma extendZero_restrictVec_of_inactive_zero {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {K : B → ℂ}
    (hx : IsBinaryVec x) (hy : ∀ f : B, y f = M.basisIndicator x f)
    (hK0 : ∀ f : B, y f = 0 → K f = 0) :
    M.extendZero (M.selectedTriangles x) (M.restrictVec (M.selectedTriangles x) K) = K := by
  classical
  ext f
  by_cases hf : M.basisSupp f ⊆ M.selectedTriangles x
  · simp [hf]
  · rw [M.extendZero_of_not_subset _ hf, eq_comm]
    exact hK0 f ((hy f).trans ((M.basisIndicator_eq_zero_iff_not_subset hx f).mpr hf))

private lemma submatrixZ_mulVec_restrictVec_eq {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {K : B → ℂ} {w : ℂ}
    (hx : IsBinaryVec x) (hy : ∀ f : B, y f = M.basisIndicator x f)
    (hK1 : ∀ f : B, y f = 1 → (M.Z *ᵥ K) f = w * M.excitation f)
    (hK0 : ∀ f : B, y f = 0 → K f = 0) :
    M.submatrixZ (M.selectedTriangles x) *ᵥ M.restrictVec (M.selectedTriangles x) K =
      w • M.subvecV (M.selectedTriangles x) := by
  let T' := M.selectedTriangles x
  have hExt := extendZero_restrictVec_of_inactive_zero M hx hy hK0
  ext ⟨f, hf⟩
  have hy1 : y f = 1 := (hy f).trans ((M.basisIndicator_eq_one_iff_subset hx f).mpr hf)
  have hRow : (M.Z *ᵥ K) f = (M.submatrixZ T' *ᵥ M.restrictVec T' K) ⟨f, hf⟩ := by
    conv_lhs => rw [← hExt]
    change M.Z f ⬝ᵥ M.extendZero T' (M.restrictVec T' K) =
      M.submatrixZ T' ⟨f, hf⟩ ⬝ᵥ M.restrictVec T' K
    rw [dotProduct_extendZero]
    have hZrow : M.restrictVec T' (M.Z f) = M.submatrixZ T' ⟨f, hf⟩ := by
      ext g
      simp
    rw [hZrow]
  rw [← hRow, hK1 f hy1]
  simp

private lemma eq_smul_submesh_current {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {K : B → ℂ} {w : ℂ}
    (hx : IsBinaryVec x) (hy : ∀ f : B, y f = M.basisIndicator x f)
    (hK1 : ∀ f : B, y f = 1 → (M.Z *ᵥ K) f = w * M.excitation f)
    (hK0 : ∀ f : B, y f = 0 → K f = 0) :
    K = w • M.extendZero (M.selectedTriangles x)
      ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) := by
  let T' := M.selectedTriangles x
  have hUnit : IsUnit (M.submatrixZ T') := M.submatrixZ_isUnit (M.selectedTriangles_subset x)
  have hDet : IsUnit (M.submatrixZ T').det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hSys := submatrixZ_mulVec_restrictVec_eq M hx hy hK1 hK0
  have hRestr : M.restrictVec T' K = w • ((M.submatrixZ T')⁻¹ *ᵥ M.subvecV T') := by
    have hInvMul : (M.submatrixZ T')⁻¹ *ᵥ (M.submatrixZ T' *ᵥ M.restrictVec T' K) =
        (M.submatrixZ T')⁻¹ *ᵥ (w • M.subvecV T') :=
      congrArg ((M.submatrixZ T')⁻¹ *ᵥ ·) hSys
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hInvMul
    exact hInvMul
  calc
    K = M.extendZero T' (M.restrictVec T' K) :=
      (extendZero_restrictVec_of_inactive_zero M hx hy hK0).symm
    _ = M.extendZero T' (w • ((M.submatrixZ T')⁻¹ *ᵥ M.subvecV T')) := by rw [hRestr]
    _ = w • M.extendZero T' ((M.submatrixZ T')⁻¹ *ᵥ M.subvecV T') := by
      classical
      ext f
      by_cases hf : M.basisSupp f ⊆ T' <;> simp [hf]

/-- Unscaled physical submesh forward direction for the rectangular impedance constraints: without
any hypothesis on `z`, the physical submesh current `(submatrixZ T')⁻¹ *ᵥ subvecV T'` satisfies
the target impedance box bounds. -/
theorem thm_impedance_rectangular_submesh_mp {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] {M : BEMDiscretization V B S}
    {V_in R_min R_max X_min X_max : ℝ} {c_feed : B → ℂ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {J : B → ℂ} {a b : ℝ}
    (hV : 0 < V_in) (hRpos : 0 < R_min)
    (hx : IsBinaryVec x) (hy : ∀ f : B, y f = M.basisIndicator x f)
    (hRect : ImpedanceRectConstraints M V_in R_min R_max X_min X_max c_feed y J a b) :
    ImpedanceBounds V_in R_min R_max X_min X_max 1
      (M.restrictVec (M.selectedTriangles x) c_feed)
      ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) := by
  rcases hRect with ⟨hJ1, hJ0, hJim, hJre, hRmin, hRmax, hXmin, hXmax⟩
  let T' := M.selectedTriangles x
  let I_phys := (M.submatrixZ T')⁻¹ *ᵥ M.subvecV T'
  let w : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have ha_pos : 0 < a := by nlinarith
  have hJ_eq : J = w • M.extendZero T' I_phys :=
    eq_smul_submesh_current M hx hy hJ1 hJ0
  have hJ_feed : c_feed ⬝ᵥ J = 1 := Complex.ext (by simp [hJre]) (by simp [hJim])
  have hFeed_rel : w * (M.restrictVec T' c_feed ⬝ᵥ I_phys) = 1 := by
    calc
      w * (M.restrictVec T' c_feed ⬝ᵥ I_phys)
        = w * (c_feed ⬝ᵥ M.extendZero T' I_phys) := by rw [dotProduct_extendZero]
      _ = c_feed ⬝ᵥ (w • M.extendZero T' I_phys) := by rw [dotProduct_smul, smul_eq_mul]
      _ = c_feed ⬝ᵥ J := by rw [← hJ_eq]
      _ = 1 := hJ_feed
  have hPhys_ne : M.restrictVec T' c_feed ⬝ᵥ I_phys ≠ 0 :=
    right_ne_zero_of_mul_eq_one hFeed_rel
  have hZin_eq : inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys = (V_in : ℂ) * w := by
    rw [inputImpedance_apply, mul_one, div_eq_iff hPhys_ne]
    calc
      (V_in : ℂ) = (V_in : ℂ) * 1 := (mul_one _).symm
      _ = (V_in : ℂ) * (w * (M.restrictVec T' c_feed ⬝ᵥ I_phys)) := by rw [← hFeed_rel]
      _ = (V_in : ℂ) * w * (M.restrictVec T' c_feed ⬝ᵥ I_phys) := by ring
  have hRe : (inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys).re = V_in * a := by
    rw [hZin_eq]
    simp [w]
  have hIm : (inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys).im = V_in * b := by
    rw [hZin_eq]
    simp [w]
  exact ⟨hPhys_ne, hRe ▸ hRmin, hRe ▸ hRmax, hIm ▸ hXmin, hIm ▸ hXmax⟩

/-- Forward direction of the rectangular impedance reformulation: any integer-feasible solution
with `z ≠ 0` satisfying the linear rectangular auxiliary constraints satisfies the input-impedance
box bounds. -/
theorem thm_impedance_rectangular_mp {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I J : B → ℂ} {z : ℂ} {a b : ℝ}
    (hV : 0 < V_in) (hRpos : 0 < R_min)
    (hBase : M.BaseMIPFeasible x y I z)
    (hRect : ImpedanceRectConstraints M V_in R_min R_max X_min X_max c_feed y J a b)
    (hz : z ≠ 0) :
    ImpedanceBounds V_in R_min R_max X_min X_max z c_feed I := by
  have hSub := thm_impedance_rectangular_submesh_mp hV hRpos hBase.x_binary hBase.y_eq_prod hRect
  let T' := M.selectedTriangles x
  let I_phys := (M.submatrixZ T')⁻¹ *ᵥ M.subvecV T'
  have hI_act : ∀ f : B, y f = 1 → (M.Z *ᵥ I) f = z * M.excitation f :=
    fun f hf ↦ (hBase.active_eq f hf).trans (mul_comm _ _)
  have hI_eq : I = z • M.extendZero T' I_phys :=
    eq_smul_submesh_current M hBase.x_binary hBase.y_eq_prod hI_act hBase.inactive_zero
  have hFeed_I : c_feed ⬝ᵥ I = z * (M.restrictVec T' c_feed ⬝ᵥ I_phys) := by
    rw [hI_eq, dotProduct_smul, smul_eq_mul, dotProduct_extendZero]
  have hImp_eq :
      inputImpedance V_in z c_feed I =
        inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys := by
    rw [inputImpedance_apply, inputImpedance_apply, hFeed_I, mul_one, mul_comm z _,
      mul_div_mul_right _ _ hz]
  rcases hSub with ⟨hPhys_ne, hR1, hR2, hX1, hX2⟩
  exact ⟨hFeed_I ▸ mul_ne_zero hz hPhys_ne, hImp_eq ▸ hR1, hImp_eq ▸ hR2, hImp_eq ▸ hX1,
    hImp_eq ▸ hX2⟩

/-- Converse direction of the rectangular impedance reformulation: any integer-feasible solution
satisfying the input-impedance box bounds admits real scalars `a, b` and an auxiliary current
vector `J` satisfying the linear rectangular constraints. -/
theorem thm_impedance_rectangular_mpr {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hV : 0 < V_in)
    (hBase : M.BaseMIPFeasible x y I z)
    (hZ : ImpedanceBounds V_in R_min R_max X_min X_max z c_feed I) :
    ∃ (J : B → ℂ) (a b : ℝ),
      ImpedanceRectConstraints M V_in R_min R_max X_min X_max c_feed y J a b := by
  rcases hZ with ⟨hIf_ne, hRmin, hRmax, hXmin, hXmax⟩
  let Z_in := inputImpedance V_in z c_feed I
  let a : ℝ := Z_in.re / V_in
  let b : ℝ := Z_in.im / V_in
  let J : B → ℂ := (c_feed ⬝ᵥ I)⁻¹ • I
  have hV_ne : V_in ≠ 0 := hV.ne'
  have hVc_ne : (V_in : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV_ne
  have hw_eq : (a : ℂ) + Complex.I * (b : ℂ) = z / (c_feed ⬝ᵥ I) := by
    have hZin_decomp : (Z_in.re : ℂ) + Complex.I * (Z_in.im : ℂ) = Z_in := by
      rw [mul_comm Complex.I _, Complex.re_add_im]
    calc
      (a : ℂ) + Complex.I * (b : ℂ)
        = ((Z_in.re : ℂ) + Complex.I * (Z_in.im : ℂ)) / (V_in : ℂ) := by
          simp only [a, b, Complex.ofReal_div]
          ring
      _ = (((V_in : ℂ) * z) / (c_feed ⬝ᵥ I)) / (V_in : ℂ) := by
          rw [hZin_decomp]
          dsimp only [Z_in]
          rw [inputImpedance_apply]
      _ = z / (c_feed ⬝ᵥ I) := by
          rw [div_right_comm, mul_div_cancel_left₀ _ hVc_ne]
  have hFeedJ : c_feed ⬝ᵥ J = 1 := by
    simp [J, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hIf_ne]
  have hVa : V_in * a = Z_in.re := mul_div_cancel₀ Z_in.re hV_ne
  have hVb : V_in * b = Z_in.im := mul_div_cancel₀ Z_in.im hV_ne
  refine ⟨J, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hyf
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hBase.active_eq f hyf, hw_eq]
    ring
  · intro f hyf
    simp [J, hBase.inactive_zero f hyf]
  · rw [hFeedJ, Complex.one_im]
  · rw [hFeedJ, Complex.one_re]
  · rw [hVa]; exact hRmin
  · rw [hVa]; exact hRmax
  · rw [hVb]; exact hXmin
  · rw [hVb]; exact hXmax

/-- Binary wedge formulation of rectangular input-impedance constraints using an auxiliary binary
selector `u ∈ {0, 1}` that places `a - i b` on one of two unit-diamond segments in the right
half-plane. -/
def ImpedanceWedgeConstraints {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (V_in R_min R_max X_min X_max : ℝ)
    (c_feed : B → ℂ) (y : B → ℝ) (J : B → ℂ) (a b u : ℝ) : Prop :=
  (u = 0 ∨ u = 1) ∧
    (∀ f : B, y f = 1 → (M.Z *ᵥ J) f = ((a : ℂ) + Complex.I * (b : ℂ)) * M.excitation f) ∧
    (∀ f : B, y f = 0 → J f = 0) ∧
    (u = 1 → a + b = 1 ∧ 0 ≤ a ∧ 0 < b) ∧
    (u = 0 → a - b = 1 ∧ 0 ≤ a ∧ b ≤ 0) ∧
    (c_feed ⬝ᵥ J).im = 0 ∧
    R_min * (c_feed ⬝ᵥ J).re ≤ V_in * a ∧ V_in * a ≤ R_max * (c_feed ⬝ᵥ J).re ∧
    X_min * (c_feed ⬝ᵥ J).re ≤ V_in * b ∧ V_in * b ≤ X_max * (c_feed ⬝ᵥ J).re

@[simp]
lemma impedanceWedgeConstraints_iff {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {y : B → ℝ} {J : B → ℂ} {a b u : ℝ} :
    ImpedanceWedgeConstraints M V_in R_min R_max X_min X_max c_feed y J a b u ↔
      (u = 0 ∨ u = 1) ∧
        (∀ f : B, y f = 1 → (M.Z *ᵥ J) f = ((a : ℂ) + Complex.I * (b : ℂ)) * M.excitation f) ∧
        (∀ f : B, y f = 0 → J f = 0) ∧
        (u = 1 → a + b = 1 ∧ 0 ≤ a ∧ 0 < b) ∧
        (u = 0 → a - b = 1 ∧ 0 ≤ a ∧ b ≤ 0) ∧
        (c_feed ⬝ᵥ J).im = 0 ∧
        R_min * (c_feed ⬝ᵥ J).re ≤ V_in * a ∧ V_in * a ≤ R_max * (c_feed ⬝ᵥ J).re ∧
        X_min * (c_feed ⬝ᵥ J).re ≤ V_in * b ∧ V_in * b ≤ X_max * (c_feed ⬝ᵥ J).re := by
  rfl

/-- Every feasible solution of the wedge impedance constraints has strictly positive real auxiliary
feed current `(c_feed ⬝ᵥ J).re > 0`. -/
theorem impedanceWedge_feed_re_pos {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {y : B → ℝ} {J : B → ℂ} {a b u : ℝ}
    (hV : 0 < V_in) (hRpos : 0 < R_min) (hR : R_min ≤ R_max)
    (hWedge : ImpedanceWedgeConstraints M V_in R_min R_max X_min X_max c_feed y J a b u) :
    0 < (c_feed ⬝ᵥ J).re := by
  rcases hWedge with ⟨hu, _, _, hu1, hu0, _, _, hRmax, hXmin, hXmax⟩
  have hRmax_pos : 0 < R_max := lt_of_lt_of_le hRpos hR
  have ha_nonneg : 0 ≤ a := by
    rcases hu with rfl | rfl
    · exact (hu0 rfl).2.1
    · exact (hu1 rfl).2.1
  have hr_nonneg : 0 ≤ (c_feed ⬝ᵥ J).re := by
    have hVa : 0 ≤ V_in * a := mul_nonneg hV.le ha_nonneg
    nlinarith
  have hr_ne : (c_feed ⬝ᵥ J).re ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hRmax hXmin hXmax
    have ha0 : a = 0 := by nlinarith
    rcases hu with rfl | rfl
    · have hb : b = -1 := by linarith [(hu0 rfl).1, ha0]
      rw [hb] at hXmin
      linarith
    · have hb : b = 1 := by linarith [(hu1 rfl).1, ha0]
      rw [hb] at hXmax
      linarith
  exact lt_of_le_of_ne hr_nonneg hr_ne.symm

/-- Unscaled physical submesh forward direction for the wedge impedance constraints: without any
hypothesis on `z`, the physical submesh current `(submatrixZ T')⁻¹ *ᵥ subvecV T'` satisfies the
target impedance box bounds. -/
theorem thm_impedance_wedge_submesh_mp {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {J : B → ℂ} {a b u : ℝ}
    (hV : 0 < V_in) (hRpos : 0 < R_min) (hR : R_min ≤ R_max)
    (hx : IsBinaryVec x) (hy : ∀ f : B, y f = M.basisIndicator x f)
    (hWedge : ImpedanceWedgeConstraints M V_in R_min R_max X_min X_max c_feed y J a b u) :
    ImpedanceBounds V_in R_min R_max X_min X_max 1
      (M.restrictVec (M.selectedTriangles x) c_feed)
      ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) := by
  have hr_pos : 0 < (c_feed ⬝ᵥ J).re := impedanceWedge_feed_re_pos hV hRpos hR hWedge
  rcases hWedge with ⟨_, hJ1, hJ0, _, _, hJim, hRmin, hRmax, hXmin, hXmax⟩
  let T' := M.selectedTriangles x
  let I_phys := (M.submatrixZ T')⁻¹ *ᵥ M.subvecV T'
  let w : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  let r : ℝ := (c_feed ⬝ᵥ J).re
  have hJ_eq : J = w • M.extendZero T' I_phys :=
    eq_smul_submesh_current M hx hy hJ1 hJ0
  have hJ_feed : c_feed ⬝ᵥ J = (r : ℂ) :=
    Complex.ext (by simp [r]) (by simp [hJim])
  have hFeed_rel : w * (M.restrictVec T' c_feed ⬝ᵥ I_phys) = (r : ℂ) := by
    calc
      w * (M.restrictVec T' c_feed ⬝ᵥ I_phys)
        = w * (c_feed ⬝ᵥ M.extendZero T' I_phys) := by rw [dotProduct_extendZero]
      _ = c_feed ⬝ᵥ (w • M.extendZero T' I_phys) := by rw [dotProduct_smul, smul_eq_mul]
      _ = c_feed ⬝ᵥ J := by rw [← hJ_eq]
      _ = (r : ℂ) := hJ_feed
  have hr_c_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hPhys_ne : M.restrictVec T' c_feed ⬝ᵥ I_phys ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hFeed_rel
    exact hr_c_ne hFeed_rel.symm
  have hZin_eq :
      inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys = ((V_in : ℂ) * w) / (r : ℂ) := by
    rw [inputImpedance_apply, mul_one, div_eq_div_iff hPhys_ne hr_c_ne]
    calc
      (V_in : ℂ) * (r : ℂ)
        = (V_in : ℂ) * (w * (M.restrictVec T' c_feed ⬝ᵥ I_phys)) := by rw [← hFeed_rel]
      _ = (V_in : ℂ) * w * (M.restrictVec T' c_feed ⬝ᵥ I_phys) := by ring
  have hdiv : ((V_in : ℂ) * w) / (r : ℂ) =
      ((V_in * a / r : ℝ) : ℂ) + Complex.I * ((V_in * b / r : ℝ) : ℂ) := by
    simp only [w, Complex.ofReal_div, Complex.ofReal_mul]
    ring
  have hRe : (inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys).re = V_in * a / r := by
    rw [hZin_eq, hdiv]
    simp
  have hIm : (inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys).im = V_in * b / r := by
    rw [hZin_eq, hdiv]
    simp
  refine ⟨hPhys_ne, ?_, ?_, ?_, ?_⟩
  · rw [hRe, le_div_iff₀ hr_pos]; exact hRmin
  · rw [hRe, div_le_iff₀ hr_pos]; exact hRmax
  · rw [hIm, le_div_iff₀ hr_pos]; exact hXmin
  · rw [hIm, div_le_iff₀ hr_pos]; exact hXmax

/-- Forward direction of the binary wedge impedance reformulation: any integer-feasible solution
with `z ≠ 0` satisfying the wedge auxiliary constraints satisfies the input-impedance box
bounds. -/
theorem thm_impedance_wedge_mp {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I J : B → ℂ} {z : ℂ}
    {a b u : ℝ} (hV : 0 < V_in) (hRpos : 0 < R_min) (hR : R_min ≤ R_max)
    (hBase : M.BaseMIPFeasible x y I z)
    (hWedge : ImpedanceWedgeConstraints M V_in R_min R_max X_min X_max c_feed y J a b u)
    (hz : z ≠ 0) :
    ImpedanceBounds V_in R_min R_max X_min X_max z c_feed I := by
  have hSub := thm_impedance_wedge_submesh_mp hV hRpos hR hBase.x_binary hBase.y_eq_prod hWedge
  let T' := M.selectedTriangles x
  let I_phys := (M.submatrixZ T')⁻¹ *ᵥ M.subvecV T'
  have hI_act : ∀ f : B, y f = 1 → (M.Z *ᵥ I) f = z * M.excitation f :=
    fun f hf ↦ (hBase.active_eq f hf).trans (mul_comm _ _)
  have hI_eq : I = z • M.extendZero T' I_phys :=
    eq_smul_submesh_current M hBase.x_binary hBase.y_eq_prod hI_act hBase.inactive_zero
  have hFeed_I : c_feed ⬝ᵥ I = z * (M.restrictVec T' c_feed ⬝ᵥ I_phys) := by
    rw [hI_eq, dotProduct_smul, smul_eq_mul, dotProduct_extendZero]
  have hImp_eq :
      inputImpedance V_in z c_feed I =
        inputImpedance V_in 1 (M.restrictVec T' c_feed) I_phys := by
    rw [inputImpedance_apply, inputImpedance_apply, hFeed_I, mul_one, mul_comm z _,
      mul_div_mul_right _ _ hz]
  rcases hSub with ⟨hPhys_ne, hR1, hR2, hX1, hX2⟩
  exact ⟨hFeed_I ▸ mul_ne_zero hz hPhys_ne, hImp_eq ▸ hR1, hImp_eq ▸ hR2, hImp_eq ▸ hX1,
    hImp_eq ▸ hX2⟩

/-- Converse direction of the binary wedge impedance reformulation: any integer-feasible solution
satisfying the input-impedance box bounds admits a binary selector `u ∈ {0, 1}`, real scalars
`a, b`, and an auxiliary current vector `J` satisfying the wedge constraints via ray-segment
intersection in the right half-plane. -/
theorem thm_impedance_wedge_mpr {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {V_in R_min R_max X_min X_max : ℝ}
    {c_feed : B → ℂ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hV : 0 < V_in) (hRpos : 0 < R_min)
    (hBase : M.BaseMIPFeasible x y I z)
    (hZ : ImpedanceBounds V_in R_min R_max X_min X_max z c_feed I) :
    ∃ (J : B → ℂ) (a b u : ℝ),
      ImpedanceWedgeConstraints M V_in R_min R_max X_min X_max c_feed y J a b u := by
  rcases hZ with ⟨hIf_ne, hRmin, hRmax, hXmin, hXmax⟩
  let q : ℂ := z / (c_feed ⬝ᵥ I)
  have hZin_eq : inputImpedance V_in z c_feed I = (V_in : ℂ) * q := by
    simp [inputImpedance_apply, q, mul_div_assoc]
  have hZre : (inputImpedance V_in z c_feed I).re = V_in * q.re := by
    rw [hZin_eq]; simp
  have hZim : (inputImpedance V_in z c_feed I).im = V_in * q.im := by
    rw [hZin_eq]; simp
  have hq_re_pos : 0 < q.re := by
    have : 0 < V_in * q.re := lt_of_lt_of_le hRpos (hZre ▸ hRmin)
    exact (mul_pos_iff_of_pos_left hV).mp this
  have hScaled : ∀ (d : ℝ), 0 < d →
      let a := q.re / d
      let b := q.im / d
      let J : B → ℂ := (((d : ℂ) * (c_feed ⬝ᵥ I))⁻¹) • I
      (∀ f : B, y f = 1 → (M.Z *ᵥ J) f = ((a : ℂ) + Complex.I * (b : ℂ)) * M.excitation f) ∧
        (∀ f : B, y f = 0 → J f = 0) ∧
        (c_feed ⬝ᵥ J).im = 0 ∧
        R_min * (c_feed ⬝ᵥ J).re ≤ V_in * a ∧ V_in * a ≤ R_max * (c_feed ⬝ᵥ J).re ∧
        X_min * (c_feed ⬝ᵥ J).re ≤ V_in * b ∧ V_in * b ≤ X_max * (c_feed ⬝ᵥ J).re := by
    intro d hd_pos
    dsimp only
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hdc_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
    have hq_decomp : (q.re : ℂ) + Complex.I * (q.im : ℂ) = q := by
      rw [mul_comm Complex.I _, Complex.re_add_im]
    have hw_eq : ((q.re / d : ℝ) : ℂ) + Complex.I * ((q.im / d : ℝ) : ℂ) =
        z / ((d : ℂ) * (c_feed ⬝ᵥ I)) := by
      calc
        ((q.re / d : ℝ) : ℂ) + Complex.I * ((q.im / d : ℝ) : ℂ)
          = ((q.re : ℂ) + Complex.I * (q.im : ℂ)) / (d : ℂ) := by
            simp only [Complex.ofReal_div]; ring
        _ = (z / (c_feed ⬝ᵥ I)) / (d : ℂ) := by rw [hq_decomp]
        _ = z / ((d : ℂ) * (c_feed ⬝ᵥ I)) := by rw [div_div, mul_comm]
    have hFeedJ : c_feed ⬝ᵥ ((((d : ℂ) * (c_feed ⬝ᵥ I))⁻¹) • I) = ((d⁻¹ : ℝ) : ℂ) := by
      rw [dotProduct_smul, smul_eq_mul, Complex.ofReal_inv]
      field_simp
    have hd_inv_pos : 0 < d⁻¹ := inv_pos.mpr hd_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hyf
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hBase.active_eq f hyf, hw_eq]
      ring
    · intro f hyf
      simp [hBase.inactive_zero f hyf]
    · rw [hFeedJ, Complex.ofReal_im]
    · rw [hFeedJ, Complex.ofReal_re, div_eq_mul_inv, ← mul_assoc, ← hZre]
      exact mul_le_mul_of_nonneg_right hRmin hd_inv_pos.le
    · rw [hFeedJ, Complex.ofReal_re, div_eq_mul_inv, ← mul_assoc, ← hZre]
      exact mul_le_mul_of_nonneg_right hRmax hd_inv_pos.le
    · rw [hFeedJ, Complex.ofReal_re, div_eq_mul_inv, ← mul_assoc, ← hZim]
      exact mul_le_mul_of_nonneg_right hXmin hd_inv_pos.le
    · rw [hFeedJ, Complex.ofReal_re, div_eq_mul_inv, ← mul_assoc, ← hZim]
      exact mul_le_mul_of_nonneg_right hXmax hd_inv_pos.le
  by_cases hq_im : q.im ≤ 0
  · let d := q.re - q.im
    have hd_pos : 0 < d := by dsimp [d]; linarith
    rcases hScaled d hd_pos with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨(((d : ℂ) * (c_feed ⬝ᵥ I))⁻¹) • I, q.re / d, q.im / d, 0, Or.inl rfl,
      h1, h2, ?_, ?_, h3, h4, h5, h6, h7⟩
    · intro h01; norm_num at h01
    · intro _
      refine ⟨?_, div_nonneg hq_re_pos.le hd_pos.le, div_nonpos_of_nonpos_of_nonneg hq_im hd_pos.le⟩
      rw [← sub_div, div_self hd_pos.ne']
  · push Not at hq_im
    let d := q.re + q.im
    have hd_pos : 0 < d := by dsimp [d]; linarith
    rcases hScaled d hd_pos with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨(((d : ℂ) * (c_feed ⬝ᵥ I))⁻¹) • I, q.re / d, q.im / d, 1, Or.inr rfl,
      h1, h2, ?_, ?_, h3, h4, h5, h6, h7⟩
    · intro _
      refine ⟨?_, div_nonneg hq_re_pos.le hd_pos.le, div_pos hq_im hd_pos⟩
      rw [← add_div, div_self hd_pos.ne']
    · intro h10; norm_num at h10

/-- Input power upper bound from minimum input resistance: when the excitation vector corresponds
to a port voltage source `V_in • star c_feed` and `‖z‖ ≤ 1`, a lower bound `R_min > 0` on input
resistance bounds the input power `Re((z • V_ℳ)ᴴ I)` above by `V_in ^ 2 / R_min`. -/
theorem input_power_le_of_resistance_lower_bound {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] {M : BEMDiscretization V B S}
    {V_in R_min R_max X_min X_max : ℝ} {c_feed I : B → ℂ} {z : ℂ}
    (hExc : M.excitation = (V_in : ℂ) • star c_feed) (hV : 0 < V_in) (hR : 0 < R_min)
    (hz : ‖z‖ ≤ 1) (hZ : ImpedanceBounds V_in R_min R_max X_min X_max z c_feed I) :
    (star (z • M.excitation) ⬝ᵥ I).re ≤ V_in ^ 2 / R_min := by
  rcases hZ with ⟨hIf_ne, hRmin, _, _, _⟩
  let Z_in := inputImpedance V_in z c_feed I
  have hZin_norm : R_min ≤ ‖Z_in‖ := hRmin.trans (Complex.re_le_norm Z_in)
  have hZin_pos : 0 < ‖Z_in‖ := lt_of_lt_of_le hR hZin_norm
  have hZin_ne : Z_in ≠ 0 := norm_ne_zero_iff.mp hZin_pos.ne'
  have hIf_eq : c_feed ⬝ᵥ I = ((V_in : ℂ) * z) / Z_in := by
    have : Z_in * (c_feed ⬝ᵥ I) = (V_in : ℂ) * z := div_mul_cancel₀ _ hIf_ne
    exact eq_div_of_mul_eq hZin_ne (mul_comm _ _ |>.trans this)
  have hDot : star (z • M.excitation) ⬝ᵥ I = (((V_in ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) / Z_in := by
    rw [hExc, smul_smul, star_smul, star_star, smul_dotProduct, smul_eq_mul, hIf_eq, star_mul']
    have hVstar : star (V_in : ℂ) = (V_in : ℂ) := by simp
    have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hVstar]
    calc
      star z * (V_in : ℂ) * ((V_in : ℂ) * z / Z_in)
        = ((V_in : ℂ) ^ 2 * (star z * z)) / Z_in := by ring
      _ = (((V_in ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) / Z_in := by
        rw [hzz]
        push_cast
        ring
  have hz_sq : ‖z‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg z]
  calc
    (star (z • M.excitation) ⬝ᵥ I).re
      ≤ ‖star (z • M.excitation) ⬝ᵥ I‖ := Complex.re_le_norm _
    _ = (V_in ^ 2 * ‖z‖ ^ 2) / ‖Z_in‖ := by
      rw [hDot, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ V_in ^ 2 / ‖Z_in‖ := by
      refine div_le_div_of_nonneg_right ?_ hZin_pos.le
      nlinarith [sq_nonneg V_in]
    _ ≤ V_in ^ 2 / R_min :=
      div_le_div_of_nonneg_left (sq_nonneg V_in) hR hZin_norm

/-! ### Section 4.3: Linear and Circular Polarization Constraints -/

/-- Linear polarization purity of tolerance `ε` in direction `r` with respect to co-polar unit
vector `e_x` and cross-polar unit vector `e_y`. -/
def IsPureLinearPolarized (e_x e_y : EuclideanSpace ℝ (Fin 3)) (ε : ℝ)
    (E_FF : UnitSphere → Fin 3 → ℂ) (r : UnitSphere) : Prop :=
  ‖realVecDotComplex e_y (E_FF r)‖ ≤ ε * ‖realVecDotComplex e_x (E_FF r)‖

@[simp]
lemma isPureLinearPolarized_iff {e_x e_y : EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    {E_FF : UnitSphere → Fin 3 → ℂ} {r : UnitSphere} :
    IsPureLinearPolarized e_x e_y ε E_FF r ↔
      ‖realVecDotComplex e_y (E_FF r)‖ ≤ ε * ‖realVecDotComplex e_x (E_FF r)‖ := by
  rfl

/-- Circular polarization purity of tolerance `ε` at spherical angles `(θ, φ)`. -/
def IsPureCircularPolarized (θ φ ε : ℝ) (E_FF : UnitSphere → Fin 3 → ℂ) : Prop :=
  ‖realVecDotComplex (polarUnit θ φ) (E_FF (radialUnit θ φ)) -
      Complex.I * realVecDotComplex (azimuthalUnit φ) (E_FF (radialUnit θ φ))‖ ≤
    ε * ‖realVecDotComplex (polarUnit θ φ) (E_FF (radialUnit θ φ))‖

@[simp]
lemma isPureCircularPolarized_iff {θ φ ε : ℝ} {E_FF : UnitSphere → Fin 3 → ℂ} :
    IsPureCircularPolarized θ φ ε E_FF ↔
      ‖realVecDotComplex (polarUnit θ φ) (E_FF (radialUnit θ φ)) -
          Complex.I * realVecDotComplex (azimuthalUnit φ) (E_FF (radialUnit θ φ))‖ ≤
        ε * ‖realVecDotComplex (polarUnit θ φ) (E_FF (radialUnit θ φ))‖ := by
  rfl

/-- Feasibility for the linear-polarization MISOCP augmenting the base MIP with the convex cone
constraint `‖e_y · E_FF(r)‖ ≤ ε Re(e_x · E_FF(r))`. -/
def LinearPolMIPFeasible {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (e_x e_y : EuclideanSpace ℝ (Fin 3))
    (r : UnitSphere) (ε : ℝ) (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ) : Prop :=
  M.BaseMIPFeasible x y I z ∧
    ‖realVecDotComplex e_y (M.farFieldVec I r)‖ ≤
      ε * (realVecDotComplex e_x (M.farFieldVec I r)).re

@[simp]
lemma linearPolMIPFeasible_iff {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {e_x e_y : EuclideanSpace ℝ (Fin 3)}
    {r : UnitSphere} {ε : ℝ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ} :
    LinearPolMIPFeasible M e_x e_y r ε x y I z ↔
      M.BaseMIPFeasible x y I z ∧
        ‖realVecDotComplex e_y (M.farFieldVec I r)‖ ≤
          ε * (realVecDotComplex e_x (M.farFieldVec I r)).re := by
  rfl

/-- Optimality predicate for the linear-polarization MISOCP maximizing `Re(c_ℳ(r)ᵀ I)`. -/
def IsLinearPolMIPOptimal {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (e_x e_y : EuclideanSpace ℝ (Fin 3))
    (r : UnitSphere) (ε : ℝ) (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ) : Prop :=
  LinearPolMIPFeasible M e_x e_y r ε x y I z ∧
    ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
      LinearPolMIPFeasible M e_x e_y r ε x' y' I' z' →
        (M.dirFarField e_x r ⬝ᵥ I').re ≤ (M.dirFarField e_x r ⬝ᵥ I).re

@[simp]
lemma isLinearPolMIPOptimal_iff {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {e_x e_y : EuclideanSpace ℝ (Fin 3)}
    {r : UnitSphere} {ε : ℝ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ} :
    IsLinearPolMIPOptimal M e_x e_y r ε x y I z ↔
      LinearPolMIPFeasible M e_x e_y r ε x y I z ∧
        ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
          LinearPolMIPFeasible M e_x e_y r ε x' y' I' z' →
            (M.dirFarField e_x r ⬝ᵥ I').re ≤ (M.dirFarField e_x r ⬝ᵥ I).re := by
  rfl

/-- Feasibility for the circular-polarization MISOCP augmenting the base MIP with the convex cone
constraint `‖e_θ · E_FF - i e_φ · E_FF‖ ≤ ε Re(e_θ · E_FF)`. -/
def CircularPolMIPFeasible {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (θ φ ε : ℝ)
    (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ) : Prop :=
  M.BaseMIPFeasible x y I z ∧
    ‖realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ)) -
        Complex.I * realVecDotComplex (azimuthalUnit φ) (M.farFieldVec I (radialUnit θ φ))‖ ≤
      ε * (realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ))).re

@[simp]
lemma circularPolMIPFeasible_iff {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {θ φ ε : ℝ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ} :
    CircularPolMIPFeasible M θ φ ε x y I z ↔
      M.BaseMIPFeasible x y I z ∧
        ‖realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ)) -
            Complex.I * realVecDotComplex (azimuthalUnit φ) (M.farFieldVec I (radialUnit θ φ))‖ ≤
          ε * (realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ))).re := by
  rfl

/-- Optimality predicate for the circular-polarization MISOCP maximizing
`Re(c_ℳ(r̂_{θ,φ})ᵀ I)` along `e_θ`. -/
def IsCircularPolMIPOptimal {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (θ φ ε : ℝ)
    (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ) : Prop :=
  CircularPolMIPFeasible M θ φ ε x y I z ∧
    ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
      CircularPolMIPFeasible M θ φ ε x' y' I' z' →
        (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I').re ≤
          (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).re

@[simp]
lemma isCircularPolMIPOptimal_iff {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {θ φ ε : ℝ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ} :
    IsCircularPolMIPOptimal M θ φ ε x y I z ↔
      CircularPolMIPFeasible M θ φ ε x y I z ∧
        ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
          CircularPolMIPFeasible M θ φ ε x' y' I' z' →
            (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I').re ≤
              (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).re := by
  rfl

private lemma realVecDotComplex_farFieldVec_smul {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S)
    (e : EuclideanSpace ℝ (Fin 3)) (r : UnitSphere) (u : ℂ) (I : B → ℂ) :
    realVecDotComplex e (M.farFieldVec (u • I) r) =
      u * realVecDotComplex e (M.farFieldVec I r) := by
  rw [M.realVecDotComplex_farFieldVec, M.realVecDotComplex_farFieldVec, dotProduct_smul,
    smul_eq_mul]

private lemma baseMIPFeasible_zero {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hBase : M.BaseMIPFeasible x y I z) :
    M.BaseMIPFeasible x y 0 0 where
  x_binary := hBase.x_binary
  y_eq_prod := hBase.y_eq_prod
  active_eq _ _ := by simp
  inactive_zero _ _ := rfl
  norm_z_le_one := by simp

private lemma baseMIPFeasible_phase_rotate {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z u : ℂ}
    (hBase : M.BaseMIPFeasible x y I z) (hu : ‖u‖ = 1) :
    M.BaseMIPFeasible x y (u • I) (u * z) where
  x_binary := hBase.x_binary
  y_eq_prod := hBase.y_eq_prod
  active_eq f hyf := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hBase.active_eq f hyf]
    ring
  inactive_zero f hyf := by simp [hBase.inactive_zero f hyf]
  norm_z_le_one := by rw [norm_mul, hu, one_mul]; exact hBase.norm_z_le_one

private lemma phase_rotation_real_nonneg {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S)
    (c : B → ℂ) (P : (B → ℂ) → Prop)
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hBase : M.BaseMIPFeasible x y I z) (hP0 : P 0)
    (hRot : ∀ u : ℂ, ‖u‖ = 1 → (c ⬝ᵥ I).re ≤ (c ⬝ᵥ (u • I)).re → P (u • I))
    (hOpt : ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
      M.BaseMIPFeasible x' y' I' z' → P I' → (c ⬝ᵥ I').re ≤ (c ⬝ᵥ I).re) :
    (c ⬝ᵥ I).im = 0 ∧ 0 ≤ (c ⬝ᵥ I).re ∧ c ⬝ᵥ I = ((‖c ⬝ᵥ I‖ : ℝ) : ℂ) := by
  let w := c ⬝ᵥ I
  have hw_re_nonneg : 0 ≤ w.re := by
    have h0 := hOpt x y 0 0 (baseMIPFeasible_zero M hBase) hP0
    simpa [w] using h0
  have hw_im_zero : w.im = 0 := by
    by_contra hne
    have hw_ne : w ≠ 0 := fun h0 ↦ hne (by rw [h0, Complex.zero_im])
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_lt : w.re < ‖w‖ := by
      have hsq : w.re ^ 2 < ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have him_pos : 0 < w.im * w.im := mul_self_pos.mpr hne
        nlinarith
      nlinarith [hw_re_nonneg, hw_pos]
    let u : ℂ := star w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, Complex.norm_real, div_self hw_pos.ne']
    have huw : c ⬝ᵥ (u • I) = ((‖w‖ : ℝ) : ℂ) := by
      rw [dotProduct_smul, smul_eq_mul]
      change (star w / (‖w‖ : ℂ)) * w = ((‖w‖ : ℝ) : ℂ)
      have hconj : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hwc_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      rw [div_mul_eq_mul_div, hconj, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hwc_ne]
    have huw_re : (c ⬝ᵥ (u • I)).re = ‖w‖ := by rw [huw, Complex.ofReal_re]
    have hPu : P (u • I) := hRot u hu_norm (huw_re ▸ hw_lt.le)
    have hLe := hOpt x y (u • I) (u * z) (baseMIPFeasible_phase_rotate M hBase hu_norm) hPu
    linarith [huw_re]
  have hw_eq_norm : w = ((‖w‖ : ℝ) : ℂ) := by
    have hre_eq : w = (w.re : ℂ) :=
      Complex.ext (Complex.ofReal_re w.re).symm (hw_im_zero.trans (Complex.ofReal_im w.re).symm)
    have hnorm : ‖w‖ = w.re := by
      rw [congrArg norm hre_eq, Complex.norm_real, Real.norm_of_nonneg hw_re_nonneg]
    exact hre_eq.trans (congrArg Complex.ofReal hnorm.symm)
  exact ⟨hw_im_zero, hw_re_nonneg, hw_eq_norm⟩

/-- Strictly positive co-polar objective value forces the scaling factor `z` in any base-MIP
feasible solution to be nonzero. -/
theorem z_ne_zero_of_dirFarField_re_pos {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] {M : BEMDiscretization V B S}
    {e : EuclideanSpace ℝ (Fin 3)} {r : UnitSphere}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hBase : M.BaseMIPFeasible x y I z) (hPos : 0 < (M.dirFarField e r ⬝ᵥ I).re) :
    z ≠ 0 := by
  intro hz0
  have hI_act : ∀ f : B, y f = 1 → (M.Z *ᵥ I) f = (0 : ℂ) * M.excitation f := by
    intro f hf
    rw [hBase.active_eq f hf, hz0, mul_zero, zero_mul]
  have hI0 : I = 0 := by
    have hEq := eq_smul_submesh_current M hBase.x_binary hBase.y_eq_prod hI_act hBase.inactive_zero
    simpa using hEq
  rw [hI0, dotProduct_zero, Complex.zero_re] at hPos
  exact lt_irrefl 0 hPos

/-- Every optimal solution `(x, y, I, z)` of the linear-polarization MISOCP has purely real
nonnegative co-polar far-field projection `c_ℳ(r)ᵀ I = ‖e_x · E_FF(r)‖` and radiates an `ε`-pure
linearly polarized field (both for `I` and for the unscaled current `z⁻¹ • I`). -/
theorem lem_polarization_linear {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {e_x e_y : EuclideanSpace ℝ (Fin 3)}
    {r : UnitSphere} {ε : ℝ} {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hε : 0 ≤ ε) (hOpt : IsLinearPolMIPOptimal M e_x e_y r ε x y I z) :
    (M.dirFarField e_x r ⬝ᵥ I).im = 0 ∧
      0 ≤ (M.dirFarField e_x r ⬝ᵥ I).re ∧
      realVecDotComplex e_x (M.farFieldVec I r) =
        ((‖realVecDotComplex e_x (M.farFieldVec I r)‖ : ℝ) : ℂ) ∧
      IsPureLinearPolarized e_x e_y ε (M.farFieldVec I) r ∧
      IsPureLinearPolarized e_x e_y ε (M.farFieldVec (z⁻¹ • I)) r := by
  rcases hOpt with ⟨⟨hBase, hPol⟩, hMax⟩
  let P : (B → ℂ) → Prop := fun I' ↦
    ‖realVecDotComplex e_y (M.farFieldVec I' r)‖ ≤
      ε * (realVecDotComplex e_x (M.farFieldVec I' r)).re
  have hP0 : P 0 := by
    dsimp only [P]
    rw [M.farFieldVec_zero, realVecDotComplex_zero_right, realVecDotComplex_zero_right]
    simp
  have hPhase := phase_rotation_real_nonneg M (M.dirFarField e_x r) P hBase hP0
    (fun u hu hle ↦ by
      change ‖realVecDotComplex e_y (M.farFieldVec (u • I) r)‖ ≤
        ε * (realVecDotComplex e_x (M.farFieldVec (u • I) r)).re
      rw [realVecDotComplex_farFieldVec_smul M e_y r u I, norm_mul, hu, one_mul,
        M.realVecDotComplex_farFieldVec e_x r (u • I)]
      have hPol' : ‖realVecDotComplex e_y (M.farFieldVec I r)‖ ≤
          ε * (M.dirFarField e_x r ⬝ᵥ I).re := by
        rwa [M.realVecDotComplex_farFieldVec e_x r I] at hPol
      exact hPol'.trans (mul_le_mul_of_nonneg_left hle hε))
    (fun x' y' I' z' hB' hP' ↦ hMax x' y' I' z' ⟨hB', hP'⟩)
  rcases hPhase with ⟨hIm, hRe, hEqNorm⟩
  have hExNorm : (realVecDotComplex e_x (M.farFieldVec I r)).re =
      ‖realVecDotComplex e_x (M.farFieldVec I r)‖ := by
    rw [M.realVecDotComplex_farFieldVec]
    have := congrArg Complex.re hEqNorm
    simpa using this
  have hPure : IsPureLinearPolarized e_x e_y ε (M.farFieldVec I) r := by
    rw [isPureLinearPolarized_iff, ← hExNorm]
    exact hPol
  have hPureSub : IsPureLinearPolarized e_x e_y ε (M.farFieldVec (z⁻¹ • I)) r := by
    rw [isPureLinearPolarized_iff, realVecDotComplex_farFieldVec_smul,
      realVecDotComplex_farFieldVec_smul, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hPure (norm_nonneg z⁻¹)
  refine ⟨hIm, hRe, ?_, hPure, hPureSub⟩
  simpa [← M.realVecDotComplex_farFieldVec] using hEqNorm

/-- When `z ≠ 0`, the physical unscaled submesh current
`extendZero T' ((submatrixZ T')⁻¹ *ᵥ subvecV T')` equals `z⁻¹ • I` and satisfies `ε`-pure linear
polarization at any optimal solution of the linear-polarization MISOCP. -/
theorem lem_polarization_linear_submesh {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] {M : BEMDiscretization V B S}
    {e_x e_y : EuclideanSpace ℝ (Fin 3)} {r : UnitSphere} {ε : ℝ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hε : 0 ≤ ε) (hOpt : IsLinearPolMIPOptimal M e_x e_y r ε x y I z) (hz : z ≠ 0) :
    M.extendZero (M.selectedTriangles x)
        ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) =
      z⁻¹ • I ∧
    IsPureLinearPolarized e_x e_y ε
      (M.farFieldVec (M.extendZero (M.selectedTriangles x)
        ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)))) r := by
  have hBase := hOpt.1.1
  have hI_act : ∀ f : B, y f = 1 → (M.Z *ᵥ I) f = z * M.excitation f :=
    fun f hf ↦ (hBase.active_eq f hf).trans (mul_comm _ _)
  have hI_eq := eq_smul_submesh_current M hBase.x_binary hBase.y_eq_prod hI_act hBase.inactive_zero
  have hSub_eq :
      M.extendZero (M.selectedTriangles x)
        ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) =
      z⁻¹ • I := by
    rw [hI_eq, inv_smul_smul₀ hz]
  exact ⟨hSub_eq, hSub_eq.symm ▸ (lem_polarization_linear hε hOpt).2.2.2.2⟩

/-- Every optimal solution `(x, y, I, z)` of the circular-polarization MISOCP has purely real
nonnegative polar far-field projection and radiates an `ε`-pure circularly polarized field (both
for `I` and for the unscaled current `z⁻¹ • I`). -/
theorem lem_polarization_circular {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] {M : BEMDiscretization V B S} {θ φ ε : ℝ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hε : 0 ≤ ε) (hOpt : IsCircularPolMIPOptimal M θ φ ε x y I z) :
    (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).im = 0 ∧
      0 ≤ (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).re ∧
      realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ)) =
        ((‖realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ))‖ : ℝ) : ℂ) ∧
      IsPureCircularPolarized θ φ ε (M.farFieldVec I) ∧
      IsPureCircularPolarized θ φ ε (M.farFieldVec (z⁻¹ • I)) := by
  rcases hOpt with ⟨⟨hBase, hPol⟩, hMax⟩
  let e_θ := polarUnit θ φ
  let e_φ := azimuthalUnit φ
  let r := radialUnit θ φ
  let P : (B → ℂ) → Prop := fun I' ↦
    ‖realVecDotComplex e_θ (M.farFieldVec I' r) -
        Complex.I * realVecDotComplex e_φ (M.farFieldVec I' r)‖ ≤
      ε * (realVecDotComplex e_θ (M.farFieldVec I' r)).re
  have hP0 : P 0 := by
    dsimp only [P]
    rw [M.farFieldVec_zero, realVecDotComplex_zero_right, realVecDotComplex_zero_right]
    simp
  have hPhase := phase_rotation_real_nonneg M (M.dirFarField e_θ r) P hBase hP0
    (fun u hu hle ↦ by
      change ‖realVecDotComplex e_θ (M.farFieldVec (u • I) r) -
          Complex.I * realVecDotComplex e_φ (M.farFieldVec (u • I) r)‖ ≤
        ε * (realVecDotComplex e_θ (M.farFieldVec (u • I) r)).re
      have hFactor :
          realVecDotComplex e_θ (M.farFieldVec (u • I) r) -
            Complex.I * realVecDotComplex e_φ (M.farFieldVec (u • I) r) =
          u * (realVecDotComplex e_θ (M.farFieldVec I r) -
            Complex.I * realVecDotComplex e_φ (M.farFieldVec I r)) := by
        rw [realVecDotComplex_farFieldVec_smul, realVecDotComplex_farFieldVec_smul]
        ring
      rw [hFactor, norm_mul, hu, one_mul, M.realVecDotComplex_farFieldVec e_θ r (u • I)]
      have hPol' : ‖realVecDotComplex e_θ (M.farFieldVec I r) -
          Complex.I * realVecDotComplex e_φ (M.farFieldVec I r)‖ ≤
          ε * (M.dirFarField e_θ r ⬝ᵥ I).re := by
        simpa only [e_θ, e_φ, r, M.realVecDotComplex_farFieldVec] using hPol
      exact hPol'.trans (mul_le_mul_of_nonneg_left hle hε))
    (fun x' y' I' z' hB' hP' ↦ hMax x' y' I' z' ⟨hB', hP'⟩)
  rcases hPhase with ⟨hIm, hRe, hEqNorm⟩
  have hExNorm : (realVecDotComplex e_θ (M.farFieldVec I r)).re =
      ‖realVecDotComplex e_θ (M.farFieldVec I r)‖ := by
    rw [M.realVecDotComplex_farFieldVec]
    have := congrArg Complex.re hEqNorm
    simpa using this
  have hPure : IsPureCircularPolarized θ φ ε (M.farFieldVec I) := by
    rw [isPureCircularPolarized_iff, ← hExNorm]
    exact hPol
  have hPureSub : IsPureCircularPolarized θ φ ε (M.farFieldVec (z⁻¹ • I)) := by
    rw [isPureCircularPolarized_iff]
    have hFactor :
        realVecDotComplex e_θ (M.farFieldVec (z⁻¹ • I) r) -
          Complex.I * realVecDotComplex e_φ (M.farFieldVec (z⁻¹ • I) r) =
        z⁻¹ * (realVecDotComplex e_θ (M.farFieldVec I r) -
          Complex.I * realVecDotComplex e_φ (M.farFieldVec I r)) := by
      rw [realVecDotComplex_farFieldVec_smul, realVecDotComplex_farFieldVec_smul]
      ring
    change ‖realVecDotComplex e_θ (M.farFieldVec (z⁻¹ • I) r) -
        Complex.I * realVecDotComplex e_φ (M.farFieldVec (z⁻¹ • I) r)‖ ≤
      ε * ‖realVecDotComplex e_θ (M.farFieldVec (z⁻¹ • I) r)‖
    rw [hFactor, realVecDotComplex_farFieldVec_smul, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hPure (norm_nonneg z⁻¹)
  refine ⟨hIm, hRe, ?_, hPure, hPureSub⟩
  simpa [← M.realVecDotComplex_farFieldVec] using hEqNorm

/-- When `z ≠ 0`, the physical unscaled submesh current equals `z⁻¹ • I` and satisfies `ε`-pure
circular polarization at any optimal solution of the circular-polarization MISOCP. -/
theorem lem_polarization_circular_submesh {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] {M : BEMDiscretization V B S} {θ φ ε : ℝ}
    {x : M.mesh.triangles → ℝ} {y : B → ℝ} {I : B → ℂ} {z : ℂ}
    (hε : 0 ≤ ε) (hOpt : IsCircularPolMIPOptimal M θ φ ε x y I z) (hz : z ≠ 0) :
    M.extendZero (M.selectedTriangles x)
        ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) =
      z⁻¹ • I ∧
    IsPureCircularPolarized θ φ ε
      (M.farFieldVec (M.extendZero (M.selectedTriangles x)
        ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)))) := by
  have hBase := hOpt.1.1
  have hI_act : ∀ f : B, y f = 1 → (M.Z *ᵥ I) f = z * M.excitation f :=
    fun f hf ↦ (hBase.active_eq f hf).trans (mul_comm _ _)
  have hI_eq := eq_smul_submesh_current M hBase.x_binary hBase.y_eq_prod hI_act hBase.inactive_zero
  have hSub_eq :
      M.extendZero (M.selectedTriangles x)
        ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) =
      z⁻¹ • I := by
    rw [hI_eq, inv_smul_smul₀ hz]
  exact ⟨hSub_eq, hSub_eq.symm ▸ (lem_polarization_circular hε hOpt).2.2.2.2⟩

private lemma complex_cone_fiber_opt (a b : ℂ) (ε : ℝ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ‖z * b‖ ≤ ε * (z * a).re ∧
      ∀ z' : ℂ, ‖z'‖ ≤ 1 → ‖z' * b‖ ≤ ε * (z' * a).re → (z' * a).re ≤ (z * a).re := by
  by_cases hcond : 0 ≤ ε ∧ ‖b‖ ≤ ε * ‖a‖
  · rcases hcond with ⟨hε, hba⟩
    by_cases ha : a = 0
    · refine ⟨1, by simp, ?_, ?_⟩
      · have hb0 : ‖b‖ = 0 := le_antisymm (by simpa [ha] using hba) (norm_nonneg b)
        simp [ha, hb0]
      · intro z' _ _
        simp [ha]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hac_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      let z : ℂ := star a / (‖a‖ : ℂ)
      have hz_norm : ‖z‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, norm_star,
          div_self ha_pos.ne']
      have hza : z * a = ((‖a‖ : ℝ) : ℂ) := by
        change (star a / (‖a‖ : ℂ)) * a = ((‖a‖ : ℝ) : ℂ)
        have hconj : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [div_mul_eq_mul_div, hconj, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hac_ne]
      have hza_re : (z * a).re = ‖a‖ := by rw [hza, Complex.ofReal_re]
      refine ⟨z, hz_norm.le, ?_, ?_⟩
      · rw [norm_mul, hz_norm, one_mul, hza_re]
        exact hba
      · intro z' hz' _
        rw [hza_re]
        calc
          (z' * a).re ≤ ‖z' * a‖ := Complex.re_le_norm _
          _ = ‖z'‖ * ‖a‖ := norm_mul _ _
          _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hz' (norm_nonneg a)
          _ = ‖a‖ := one_mul _
  · refine ⟨0, by simp, by simp, ?_⟩
    intro z' hz' hcone'
    simp only [zero_mul, Complex.zero_re]
    by_cases hε : 0 ≤ ε
    · have hlt : ε * ‖a‖ < ‖b‖ := lt_of_not_ge fun hle ↦ hcond ⟨hε, hle⟩
      by_cases hz'0 : ‖z'‖ = 0
      · have hz'_eq : z' = 0 := norm_eq_zero.mp hz'0
        simp [hz'_eq]
      · have hz'_pos : 0 < ‖z'‖ := lt_of_le_of_ne (norm_nonneg z') (Ne.symm hz'0)
        have hmul : ‖z'‖ * ‖b‖ ≤ ‖z'‖ * (ε * ‖a‖) := by
          calc
            ‖z'‖ * ‖b‖ = ‖z' * b‖ := (norm_mul _ _).symm
            _ ≤ ε * (z' * a).re := hcone'
            _ ≤ ε * ‖z' * a‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hε
            _ = ‖z'‖ * (ε * ‖a‖) := by rw [norm_mul]; ring
        exact absurd (le_of_mul_le_mul_left hmul hz'_pos) (not_le_of_gt hlt)
    · push Not at hε
      have hnonneg : 0 ≤ ε * (z' * a).re := (norm_nonneg _).trans hcone'
      nlinarith

private lemma baseMIPFeasible_submesh {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) {T' : Finset (Finset V)}
    (hT' : T' ⊆ M.mesh.triangles) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let x : M.mesh.triangles → ℝ := fun t ↦ if (t : Finset V) ∈ T' then 1 else 0
    let I_phys : B → ℂ := M.extendZero T' ((M.submatrixZ T')⁻¹ *ᵥ M.subvecV T')
    M.BaseMIPFeasible x (M.basisIndicator x) (z • I_phys) z := by
  intro x I_phys
  have hx : IsBinaryVec x := by
    rw [isBinaryVec_iff]
    intro t
    dsimp only [x]
    split_ifs <;> simp
  have hsel : M.selectedTriangles x = T' := by
    ext t
    rw [M.mem_selectedTriangles_iff]
    constructor
    · rintro ⟨_, hxt⟩
      dsimp only [x] at hxt
      split_ifs at hxt with h
      · exact h
      · norm_num at hxt
    · intro ht
      exact ⟨hT' ht, by simp [x, ht]⟩
  have hUnit : IsUnit (M.submatrixZ T') := M.submatrixZ_isUnit hT'
  have hDet : IsUnit (M.submatrixZ T').det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  refine ⟨hx, fun _ ↦ rfl, ?_, ?_, hz⟩
  · intro f hyf
    have hf : M.basisSupp f ⊆ T' :=
      hsel ▸ (M.basisIndicator_eq_one_iff_subset hx f).mp hyf
    have hZrow : M.restrictVec T' (M.Z f) = M.submatrixZ T' ⟨f, hf⟩ := by
      ext g
      simp
    have hAct : (M.Z *ᵥ I_phys) f = M.excitation f := by
      change M.Z f ⬝ᵥ M.extendZero T' ((M.submatrixZ T')⁻¹ *ᵥ M.subvecV T') = M.excitation f
      rw [dotProduct_extendZero, hZrow]
      change (M.submatrixZ T' *ᵥ ((M.submatrixZ T')⁻¹ *ᵥ M.subvecV T')) ⟨f, hf⟩ =
        M.excitation f
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec,
        M.subvecV_apply]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hAct, mul_comm]
  · intro f hyf
    have hnot : ¬ M.basisSupp f ⊆ T' :=
      hsel ▸ (M.basisIndicator_eq_zero_iff_not_subset hx f).mp hyf
    dsimp only [I_phys]
    rw [Pi.smul_apply, smul_eq_mul, M.extendZero_of_not_subset _ hnot, mul_zero]

private lemma exists_conePolMIPOptimal {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (c_co c_err : B → ℂ) (ε : ℝ) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      (M.BaseMIPFeasible x y I z ∧ ‖c_err ⬝ᵥ I‖ ≤ ε * (c_co ⬝ᵥ I).re) ∧
        ∀ (x' : M.mesh.triangles → ℝ) (y' : B → ℝ) (I' : B → ℂ) (z' : ℂ),
          M.BaseMIPFeasible x' y' I' z' →
            ‖c_err ⬝ᵥ I'‖ ≤ ε * (c_co ⬝ᵥ I').re →
              (c_co ⬝ᵥ I').re ≤ (c_co ⬝ᵥ I).re := by
  let I_phys : Finset (Finset V) → B → ℂ :=
    fun T' ↦ M.extendZero T' ((M.submatrixZ T')⁻¹ *ᵥ M.subvecV T')
  have hFiber : ∀ T' : Finset (Finset V),
      ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ‖z * (c_err ⬝ᵥ I_phys T')‖ ≤ ε * (z * (c_co ⬝ᵥ I_phys T')).re ∧
        ∀ z' : ℂ, ‖z'‖ ≤ 1 →
          ‖z' * (c_err ⬝ᵥ I_phys T')‖ ≤ ε * (z' * (c_co ⬝ᵥ I_phys T')).re →
            (z' * (c_co ⬝ᵥ I_phys T')).re ≤ (z * (c_co ⬝ᵥ I_phys T')).re :=
    fun T' ↦ complex_cone_fiber_opt (c_co ⬝ᵥ I_phys T') (c_err ⬝ᵥ I_phys T') ε
  let zOpt : Finset (Finset V) → ℂ := fun T' ↦ (hFiber T').choose
  have hzOpt_norm : ∀ T', ‖zOpt T'‖ ≤ 1 := fun T' ↦ (hFiber T').choose_spec.1
  have hzOpt_cone : ∀ T',
      ‖zOpt T' * (c_err ⬝ᵥ I_phys T')‖ ≤ ε * (zOpt T' * (c_co ⬝ᵥ I_phys T')).re :=
    fun T' ↦ (hFiber T').choose_spec.2.1
  have hzOpt_max : ∀ T' (z' : ℂ), ‖z'‖ ≤ 1 →
      ‖z' * (c_err ⬝ᵥ I_phys T')‖ ≤ ε * (z' * (c_co ⬝ᵥ I_phys T')).re →
        (z' * (c_co ⬝ᵥ I_phys T')).re ≤ (zOpt T' * (c_co ⬝ᵥ I_phys T')).re :=
    fun T' ↦ (hFiber T').choose_spec.2.2
  let val : Finset (Finset V) → ℝ := fun T' ↦ (zOpt T' * (c_co ⬝ᵥ I_phys T')).re
  obtain ⟨T_opt, hT_mem, hT_max⟩ :=
    Finset.exists_max_image M.mesh.triangles.powerset val ⟨∅, Finset.empty_mem_powerset _⟩
  have hT_sub : T_opt ⊆ M.mesh.triangles := Finset.mem_powerset.mp hT_mem
  let x : M.mesh.triangles → ℝ := fun t ↦ if (t : Finset V) ∈ T_opt then 1 else 0
  refine ⟨x, M.basisIndicator x, zOpt T_opt • I_phys T_opt, zOpt T_opt, ⟨?_, ?_⟩, ?_⟩
  · exact baseMIPFeasible_submesh M hT_sub (hzOpt_norm T_opt)
  · rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact hzOpt_cone T_opt
  · intro x' y' I' z' hBase' hCone'
    let T' := M.selectedTriangles x'
    have hT'_mem : T' ∈ M.mesh.triangles.powerset :=
      Finset.mem_powerset.mpr (M.selectedTriangles_subset x')
    have hI'_act : ∀ f : B, y' f = 1 → (M.Z *ᵥ I') f = z' * M.excitation f :=
      fun f hf ↦ (hBase'.active_eq f hf).trans (mul_comm _ _)
    have hI'_eq : I' = z' • I_phys T' :=
      eq_smul_submesh_current M hBase'.x_binary hBase'.y_eq_prod hI'_act hBase'.inactive_zero
    rw [hI'_eq, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hCone' ⊢
    exact (hzOpt_max T' z' hBase'.norm_z_le_one hCone').trans (hT_max T' hT'_mem)

/-- Global attainment of an optimal solution `(x, y, I, z)` for the linear-polarization MISOCP
over all binary submeshes `x ∈ {0, 1}^{T(ℳ)}` and complex phase-scaling factors `‖z‖ ≤ 1`. -/
theorem exists_isLinearPolMIPOptimal {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (e_x e_y : EuclideanSpace ℝ (Fin 3))
    (r : UnitSphere) (ε : ℝ) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      IsLinearPolMIPOptimal M e_x e_y r ε x y I z := by
  obtain ⟨x, y, I, z, ⟨hBase, hCone⟩, hMax⟩ :=
    exists_conePolMIPOptimal M (M.dirFarField e_x r) (M.dirFarField e_y r) ε
  refine ⟨x, y, I, z, ⟨hBase, ?_⟩, fun x' y' I' z' ⟨hB', hC'⟩ ↦ hMax x' y' I' z' hB' ?_⟩
  · simpa only [M.realVecDotComplex_farFieldVec] using hCone
  · simpa only [M.realVecDotComplex_farFieldVec] using hC'

/-- Global attainment of an optimal solution `(x, y, I, z)` for the circular-polarization MISOCP
over all binary submeshes `x ∈ {0, 1}^{T(ℳ)}` and complex phase-scaling factors `‖z‖ ≤ 1`. -/
theorem exists_isCircularPolMIPOptimal {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S) (θ φ ε : ℝ) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      IsCircularPolMIPOptimal M θ φ ε x y I z := by
  let c_co := M.dirFarField (polarUnit θ φ) (radialUnit θ φ)
  let c_err := M.dirFarField (polarUnit θ φ) (radialUnit θ φ) -
    Complex.I • M.dirFarField (azimuthalUnit φ) (radialUnit θ φ)
  have hPair : ∀ I' : B → ℂ,
      c_co ⬝ᵥ I' = realVecDotComplex (polarUnit θ φ) (M.farFieldVec I' (radialUnit θ φ)) ∧
      c_err ⬝ᵥ I' =
        realVecDotComplex (polarUnit θ φ) (M.farFieldVec I' (radialUnit θ φ)) -
          Complex.I * realVecDotComplex (azimuthalUnit φ) (M.farFieldVec I' (radialUnit θ φ)) := by
    intro I'
    refine ⟨(M.realVecDotComplex_farFieldVec (polarUnit θ φ) (radialUnit θ φ) I').symm, ?_⟩
    simp only [c_err, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      M.realVecDotComplex_farFieldVec]
  obtain ⟨x, y, I, z, ⟨hBase, hCone⟩, hMax⟩ := exists_conePolMIPOptimal M c_co c_err ε
  refine ⟨x, y, I, z, ⟨hBase, ?_⟩, fun x' y' I' z' ⟨hB', hC'⟩ ↦ hMax x' y' I' z' hB' ?_⟩
  · rw [← (hPair I).2, ← (hPair I).1]
    exact hCone
  · rw [(hPair I').1, (hPair I').2]
    exact hC'

/-- Unconditional existence of an optimal linear-polarization MISOCP solution `(x, y, I, z)`
having purely real nonnegative co-polar far-field projection and radiating an `ε`-pure linearly
polarized field (both for `I` and for the unscaled current `z⁻¹ • I`). -/
theorem exists_lem_polarization_linear {V B S : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]
    [MeasurableSpace S] (M : BEMDiscretization V B S) (e_x e_y : EuclideanSpace ℝ (Fin 3))
    (r : UnitSphere) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      IsLinearPolMIPOptimal M e_x e_y r ε x y I z ∧
        (M.dirFarField e_x r ⬝ᵥ I).im = 0 ∧
        0 ≤ (M.dirFarField e_x r ⬝ᵥ I).re ∧
        realVecDotComplex e_x (M.farFieldVec I r) =
          ((‖realVecDotComplex e_x (M.farFieldVec I r)‖ : ℝ) : ℂ) ∧
        IsPureLinearPolarized e_x e_y ε (M.farFieldVec I) r ∧
        IsPureLinearPolarized e_x e_y ε (M.farFieldVec (z⁻¹ • I)) r := by
  obtain ⟨x, y, I, z, hOpt⟩ := exists_isLinearPolMIPOptimal M e_x e_y r ε
  exact ⟨x, y, I, z, hOpt, lem_polarization_linear hε hOpt⟩

/-- Unconditional existence of an optimal linear-polarization MISOCP solution with `z ≠ 0`
whenever a strictly positive co-polar feasible solution exists, recovering exact `ε`-pure linear
polarization for the physical unscaled submesh current `(submatrixZ T')⁻¹ *ᵥ subvecV T'`. -/
theorem exists_lem_polarization_linear_submesh {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S)
    (e_x e_y : EuclideanSpace ℝ (Fin 3)) (r : UnitSphere) {ε : ℝ} (hε : 0 ≤ ε)
    (hPosFeas : ∃ (x₀ : M.mesh.triangles → ℝ) (y₀ : B → ℝ) (I₀ : B → ℂ) (z₀ : ℂ),
      LinearPolMIPFeasible M e_x e_y r ε x₀ y₀ I₀ z₀ ∧
        0 < (M.dirFarField e_x r ⬝ᵥ I₀).re) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      IsLinearPolMIPOptimal M e_x e_y r ε x y I z ∧
        z ≠ 0 ∧
        0 < (M.dirFarField e_x r ⬝ᵥ I).re ∧
        M.extendZero (M.selectedTriangles x)
            ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) =
          z⁻¹ • I ∧
        IsPureLinearPolarized e_x e_y ε
          (M.farFieldVec (M.extendZero (M.selectedTriangles x)
            ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ
              M.subvecV (M.selectedTriangles x)))) r := by
  obtain ⟨x, y, I, z, hOpt⟩ := exists_isLinearPolMIPOptimal M e_x e_y r ε
  rcases hPosFeas with ⟨x₀, y₀, I₀, z₀, hFeas₀, hPos₀⟩
  have hPos : 0 < (M.dirFarField e_x r ⬝ᵥ I).re :=
    lt_of_lt_of_le hPos₀ (hOpt.2 x₀ y₀ I₀ z₀ hFeas₀)
  have hz : z ≠ 0 := z_ne_zero_of_dirFarField_re_pos hOpt.1.1 hPos
  exact ⟨x, y, I, z, hOpt, hz, hPos, lem_polarization_linear_submesh hε hOpt hz⟩

/-- Unconditional existence of an optimal circular-polarization MISOCP solution `(x, y, I, z)`
having purely real nonnegative polar far-field projection and radiating an `ε`-pure circularly
polarized field (both for `I` and for the unscaled current `z⁻¹ • I`). -/
theorem exists_lem_polarization_circular {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S) (θ φ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      IsCircularPolMIPOptimal M θ φ ε x y I z ∧
        (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).im = 0 ∧
        0 ≤ (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).re ∧
        realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ)) =
          ((‖realVecDotComplex (polarUnit θ φ) (M.farFieldVec I (radialUnit θ φ))‖ : ℝ) : ℂ) ∧
        IsPureCircularPolarized θ φ ε (M.farFieldVec I) ∧
        IsPureCircularPolarized θ φ ε (M.farFieldVec (z⁻¹ • I)) := by
  obtain ⟨x, y, I, z, hOpt⟩ := exists_isCircularPolMIPOptimal M θ φ ε
  exact ⟨x, y, I, z, hOpt, lem_polarization_circular hε hOpt⟩

/-- Unconditional existence of an optimal circular-polarization MISOCP solution with `z ≠ 0`
whenever a strictly positive polar feasible solution exists, recovering exact `ε`-pure circular
polarization for the physical unscaled submesh current `(submatrixZ T')⁻¹ *ᵥ subvecV T'`. -/
theorem exists_lem_polarization_circular_submesh {V B S : Type*} [DecidableEq V] [Fintype B]
    [DecidableEq B] [MeasurableSpace S] (M : BEMDiscretization V B S) (θ φ : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hPosFeas : ∃ (x₀ : M.mesh.triangles → ℝ) (y₀ : B → ℝ) (I₀ : B → ℂ) (z₀ : ℂ),
      CircularPolMIPFeasible M θ φ ε x₀ y₀ I₀ z₀ ∧
        0 < (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I₀).re) :
    ∃ (x : M.mesh.triangles → ℝ) (y : B → ℝ) (I : B → ℂ) (z : ℂ),
      IsCircularPolMIPOptimal M θ φ ε x y I z ∧
        z ≠ 0 ∧
        0 < (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).re ∧
        M.extendZero (M.selectedTriangles x)
            ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)) =
          z⁻¹ • I ∧
        IsPureCircularPolarized θ φ ε
          (M.farFieldVec (M.extendZero (M.selectedTriangles x)
            ((M.submatrixZ (M.selectedTriangles x))⁻¹ *ᵥ M.subvecV (M.selectedTriangles x)))) := by
  obtain ⟨x, y, I, z, hOpt⟩ := exists_isCircularPolMIPOptimal M θ φ ε
  rcases hPosFeas with ⟨x₀, y₀, I₀, z₀, hFeas₀, hPos₀⟩
  have hPos : 0 < (M.dirFarField (polarUnit θ φ) (radialUnit θ φ) ⬝ᵥ I).re :=
    lt_of_lt_of_le hPos₀ (hOpt.2 x₀ y₀ I₀ z₀ hFeas₀)
  have hz : z ≠ 0 := z_ne_zero_of_dirFarField_re_pos hOpt.1.1 hPos
  exact ⟨x, y, I, z, hOpt, hz, hPos, lem_polarization_circular_submesh hε hOpt hz⟩

/-! ### Section 5.1: Reflection Coefficient, Accepted Power Fraction, and Return Loss -/

/-- Antenna reflection coefficient `Γ = (Z - Z_0) / (Z + Z_0)` relative to a real characteristic
feed-line impedance `Z_0`. -/
noncomputable def reflectionCoeff (Z : ℂ) (Z_0 : ℝ) : ℂ :=
  (Z - (Z_0 : ℂ)) / (Z + (Z_0 : ℂ))

lemma reflectionCoeff_def :
    reflectionCoeff = fun (Z : ℂ) (Z_0 : ℝ) ↦ (Z - (Z_0 : ℂ)) / (Z + (Z_0 : ℂ)) := by
  rfl

@[simp]
lemma reflectionCoeff_apply (Z : ℂ) (Z_0 : ℝ) :
    reflectionCoeff Z Z_0 = (Z - (Z_0 : ℂ)) / (Z + (Z_0 : ℂ)) := by
  rfl

/-- Exact algebraic identity `1 - ‖Γ‖ ^ 2 = 4 Z_0 Re(Z) / ‖Z + Z_0‖ ^ 2` for the accepted power
fraction of an antenna with input impedance `Z` connected to a feed line of impedance `Z_0`. -/
theorem one_sub_norm_sq_reflectionCoeff {Z : ℂ} {Z_0 : ℝ} (h : Z + (Z_0 : ℂ) ≠ 0) :
    1 - ‖reflectionCoeff Z Z_0‖ ^ 2 = 4 * Z_0 * Z.re / ‖Z + (Z_0 : ℂ)‖ ^ 2 := by
  have hpos : 0 < ‖Z + (Z_0 : ℂ)‖ := norm_pos_iff.mpr h
  have hsq_ne : ‖Z + (Z_0 : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  rw [reflectionCoeff_apply, norm_div, div_pow, one_sub_div hsq_ne]
  congr 1
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero, sub_zero]
  ring

/-- Passive impedance matching bound: when `0 ≤ Z_0` and `0 ≤ Re(Z)`, the reflection coefficient
has magnitude at most `1`. -/
theorem norm_reflectionCoeff_le_one {Z : ℂ} {Z_0 : ℝ} (hZ0 : 0 ≤ Z_0) (hZ : 0 ≤ Z.re) :
    ‖reflectionCoeff Z Z_0‖ ≤ 1 := by
  by_cases h : Z + (Z_0 : ℂ) = 0
  · simp [reflectionCoeff_apply, h]
  · have hId := one_sub_norm_sq_reflectionCoeff h
    have hNonneg : 0 ≤ 1 - ‖reflectionCoeff Z Z_0‖ ^ 2 := by
      rw [hId]
      exact div_nonneg (by positivity) (sq_nonneg _)
    nlinarith [norm_nonneg (reflectionCoeff Z Z_0)]

/-- Return loss `S_{11} = 20 log_{10} ‖Γ‖` in decibels relative to characteristic impedance
`Z_0`. -/
noncomputable def returnLossDB (Z : ℂ) (Z_0 : ℝ) : ℝ :=
  20 * Real.logb 10 ‖reflectionCoeff Z Z_0‖

lemma returnLossDB_def :
    returnLossDB = fun Z Z_0 ↦ 20 * Real.logb 10 ‖reflectionCoeff Z Z_0‖ := by
  rfl

@[simp]
lemma returnLossDB_apply (Z : ℂ) (Z_0 : ℝ) :
    returnLossDB Z Z_0 = 20 * Real.logb 10 ‖reflectionCoeff Z Z_0‖ := by
  rfl

/-- For any nonzero reflection coefficient `Γ ≠ 0`, the impedance-bandwidth threshold
`S_{11} ≤ -10 dB` is equivalent to `‖Γ‖ ^ 2 ≤ 1 / 10`. -/
theorem returnLossDB_le_neg_ten_iff {Z : ℂ} {Z_0 : ℝ} (hΓ : reflectionCoeff Z Z_0 ≠ 0) :
    returnLossDB Z Z_0 ≤ -10 ↔ ‖reflectionCoeff Z Z_0‖ ^ 2 ≤ 1 / 10 := by
  have hg : 0 < ‖reflectionCoeff Z Z_0‖ := norm_pos_iff.mpr hΓ
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h20 :
      20 * Real.logb 10 ‖reflectionCoeff Z Z_0‖ =
        10 * (Real.log (‖reflectionCoeff Z Z_0‖ ^ 2) / Real.log 10) := by
    rw [Real.logb, Real.log_pow]
    push_cast
    ring
  rw [returnLossDB_apply, h20]
  constructor
  · intro hle
    have hdiv : Real.log (‖reflectionCoeff Z Z_0‖ ^ 2) / Real.log 10 ≤ -1 := by linarith
    have hlog : Real.log (‖reflectionCoeff Z Z_0‖ ^ 2) ≤ Real.log (1 / 10) := by
      have h1 : Real.log (‖reflectionCoeff Z Z_0‖ ^ 2) ≤ -Real.log 10 := by
        have := (div_le_iff₀ hlog10).mp hdiv
        linarith
      rwa [one_div, Real.log_inv]
    exact (Real.log_le_log_iff (sq_pos_of_pos hg) (by norm_num)).mp hlog
  · intro hsq
    have hlog : Real.log (‖reflectionCoeff Z Z_0‖ ^ 2) ≤ -Real.log 10 := by
      have h1 := (Real.log_le_log_iff (sq_pos_of_pos hg) (by norm_num)).mpr hsq
      rwa [one_div, Real.log_inv] at h1
    have hdiv : Real.log (‖reflectionCoeff Z Z_0‖ ^ 2) / Real.log 10 ≤ -1 := by
      rw [div_le_iff₀ hlog10]
      linarith
    linarith

/-- Below the `-10 dB` return-loss threshold (`Γ ≠ 0`), at least `9 / 10` of the incident power is
accepted by the antenna. -/
theorem accepted_power_ge_nine_tenths_of_returnLossDB_le_neg_ten {Z : ℂ} {Z_0 : ℝ}
    (hΓ : reflectionCoeff Z Z_0 ≠ 0) (hle : returnLossDB Z Z_0 ≤ -10) :
    9 / 10 ≤ 1 - ‖reflectionCoeff Z Z_0‖ ^ 2 := by
  have hsq := (returnLossDB_le_neg_ten_iff hΓ).mp hle
  linarith

/-- Verification of the optimized `3 GHz` patch antenna impedance `Z = 50 - 3.9i Ω` relative to a
`50 Ω` feed line: the reflection coefficient is strictly positive, satisfies `S_{11} ≤ -10 dB`,
and yields accepted power fraction `1 - ‖Γ‖ ^ 2 = 1000000 / 1001521 > 0.998`. -/
theorem optimized_patch_impedance_metrics :
    let Z : ℂ := 50 - 3.9 * Complex.I
    0 < ‖reflectionCoeff Z 50‖ ∧
      ‖reflectionCoeff Z 50‖ ^ 2 = 1521 / 1001521 ∧
      returnLossDB Z 50 ≤ -10 ∧
      0.998 < 1 - ‖reflectionCoeff Z 50‖ ^ 2 := by
  dsimp only
  set Z : ℂ := 50 - 3.9 * Complex.I
  have hsum_ne : Z + ((50 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre : (Z + ((50 : ℝ) : ℂ)).re = 0 := by rw [h0, Complex.zero_re]
    simp [Z] at hre
  have hsq : ‖reflectionCoeff Z 50‖ ^ 2 = 1521 / 1001521 := by
    have h1 := one_sub_norm_sq_reflectionCoeff (Z := Z) (Z_0 := 50) hsum_ne
    have h2 : 4 * (50 : ℝ) * Z.re / ‖Z + ((50 : ℝ) : ℂ)‖ ^ 2 = 1000000 / 1001521 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Z, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      norm_num
    rw [h2] at h1
    linarith
  have hpos : 0 < ‖reflectionCoeff Z 50‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖reflectionCoeff Z 50‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hsq
    norm_num at hsq
  have hΓ_ne : reflectionCoeff Z 50 ≠ 0 := norm_pos_iff.mp hpos
  refine ⟨hpos, hsq, ?_, ?_⟩
  · rw [returnLossDB_le_neg_ten_iff hΓ_ne, hsq]
    norm_num
  · rw [hsq]
    norm_num

end Papers.arxiv_2610_28879
