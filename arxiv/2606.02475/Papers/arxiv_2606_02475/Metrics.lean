module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Kasumba, Ronald Katende,
   "Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers",
   arXiv:2606.02475, https://arxiv.org/abs/2606.02475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Error Metrics, Sobolev Norms, and Degree-of-Freedom Gain

Formalization of the continuous $L^2$, continuous $H^1$, space-time $L^2$, complex-field,
Navier--Stokes velocity/pressure error metrics, mesh degree-of-freedom (DOF) gain, uniform-grid
vertex counting conventions, discrete $\ell^2$ bridge, and reported arithmetic identities from
Henry Kasumba and Ronald Katende, *"Physics-Informed Residuals for Adaptive Mesh Refinement in
Finite-Difference PDE Solvers"* (`arXiv:2606.02475`).

## Main declarations

* **Continuous $L^2(\Omega)$ relative error**: `l2NormOn`, `relL2Error`, `l2NormOn_nonneg`,
  `l2NormOn_eq_sqrt_setIntegral`, `relL2Error_nonneg`, `relL2Error_self`, `relL2Error_zero_ref`,
  `relL2Error_eq_zero_iff`, `relL2Error_smul`, `relL2Error_triangle_le`.
* **Continuous $H^1(\Omega)$ relative error**: `relH1Error`, `relH1Error_nonneg`,
  `relH1Error_self`, `relH1Error_zero_ref`, `relH1Error_eq_zero_iff`, `relH1Error_smul`,
  `h1Norm_sq_eq`, `norm_value_le_h1Norm`.
* **Space-time relative $L^2$ error**: `spaceTimeL2Sq`, `spaceTimeRelL2Error`,
  `spaceTimeRelL2Error_nonneg`, `spaceTimeRelL2Error_self`, `spaceTimeRelL2Error_zero_ref`,
  `spaceTimeRelL2Error_const_time`.
* **Complex-field squared error & Navier--Stokes errors**: `complexSqError`,
  `complexSqError_eq_complex_normSq`, `complexSqError_eq_complex_norm_sq`,
  `complexSqError_eq_euclidean_norm_sq`, `nsVelocityRelError`, `nsPressureRelError`,
  `ns_noncollapse_separation_witness`.
* **DOF gain, discrete bridge & reported arithmetic identities**: `dofGain`, `one_lt_dofGain_iff`,
  `relL2Error_piecewiseConst_eq_relativeL2Error`, `uniformGridVertexCount`,
  `uniformGridVertexCount_nls_2d`, `uniformGridVertexCount_ns_3d`, `burgers_dofGain_eq`,
  `burgers_rel_error_reduction_vs_uniform192`, `burgers_matched_dof60_reduction`,
  `nls_rel_error_reduction_vs_random`, `metrics_nonvacuity_witness_unitSquare`.

## Source correspondence

`arxiv_final_copy.tex` (`arXiv:2606.02475`):
* `\eqref{eq:pinnamr_l2_error}` (§2.5): `l2NormOn`, `relL2Error`, and API lemmas.
* `\eqref{eq:pinnamr_h1_error}` (§2.5): `relH1Error`, `h1Norm_sq_eq`, `norm_value_le_h1Norm`.
* `\eqref{eq:pinnamr_space_time_error}` (§2.5): `spaceTimeL2Sq`, `spaceTimeRelL2Error`,
  `spaceTimeRelL2Error_const_time`.
* `\eqref{eq:pinnamr_complex_error}` (§2.5): `complexSqError` and norm-squared equivalences.
* `\eqref{eq:pinnamr_ns_errors}` (§2.5): `nsVelocityRelError`, `nsPressureRelError`,
  `ns_noncollapse_separation_witness`.
* `\eqref{eq:pinnamr_dof_gain}` (§2.5): `dofGain`, `one_lt_dofGain_iff`.
* §2.6–2.9: `uniformGridVertexCount` (`(n + 1) ^ d`) and discrete mesh-cell bridge
  `relL2Error_piecewiseConst_eq_relativeL2Error`.
* §3–5 (`tab:burgers_summary`, `tab:nls_summary`, `tab:ns_summary`):
  `uniformGridVertexCount_nls_2d`, `uniformGridVertexCount_ns_3d`, `burgers_dofGain_eq`,
  `burgers_rel_error_reduction_vs_uniform192`, `burgers_matched_dof60_reduction`,
  `nls_rel_error_reduction_vs_random`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02475

section ContinuousL2Error

/-- Continuous $L^2(\Omega)$ seminorm `(eLpNorm u 2 (volume.restrict Ω)).toReal` of a vector-valued
field `u` on a spatial domain `Ω ⊆ ℝ^d`. When `u` is not square-integrable on `Ω`, `eLpNorm` is
`⊤` and `.toReal` totalizes to `0`. -/
noncomputable def l2NormOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  (MeasureTheory.eLpNorm u 2 (MeasureTheory.volume.restrict Ω)).toReal

/-- Definitional expansion of `l2NormOn`. -/
theorem l2NormOn_def {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → E) :
    l2NormOn Ω u = (MeasureTheory.eLpNorm u 2 (MeasureTheory.volume.restrict Ω)).toReal :=
  rfl

/-- The continuous $L^2(\Omega)$ norm `l2NormOn Ω u` is always nonnegative. -/
theorem l2NormOn_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → E) :
    0 ≤ l2NormOn Ω u :=
  ENNReal.toReal_nonneg

/-- The zero field has zero $L^2(\Omega)$ norm. -/
@[simp, grind =]
theorem l2NormOn_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    l2NormOn Ω (0 : EuclideanSpace ℝ (Fin d) → E) = 0 := by
  rw [l2NormOn_def, MeasureTheory.eLpNorm_zero, ENNReal.toReal_zero]

/-- Sign invariance of `l2NormOn`. -/
@[simp, grind =]
theorem l2NormOn_neg {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → E) :
    l2NormOn Ω (-u) = l2NormOn Ω u := by
  rw [l2NormOn_def, l2NormOn_def, MeasureTheory.eLpNorm_neg]

/-- Positive homogeneity of `l2NormOn` under real scalar multiplication. -/
@[simp, grind =]
theorem l2NormOn_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → E) :
    l2NormOn Ω (c • u) = |c| * l2NormOn Ω u := by
  rw [l2NormOn_def, l2NormOn_def, MeasureTheory.toReal_eLpNorm, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_const_smul]
  simp [Real.norm_eq_abs]

/-- Integral representation of `l2NormOn` for a square-integrable field on `Ω`. -/
theorem l2NormOn_eq_sqrt_setIntegral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict Ω)) :
    l2NormOn Ω u = Real.sqrt (∫ x in Ω, ‖u x‖ ^ 2) := by
  rw [l2NormOn_def, ← MeasureTheory.Lp.norm_toLp u hu, ← Real.sqrt_sq (norm_nonneg _),
    MeasureTheory.MemLp.norm_toLp_sq hu]

/-- Squared integral identity for `l2NormOn` on a square-integrable field on `Ω`. -/
theorem l2NormOn_sq_eq_setIntegral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict Ω)) :
    l2NormOn Ω u ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
  rw [l2NormOn_def, ← MeasureTheory.Lp.norm_toLp u hu, MeasureTheory.MemLp.norm_toLp_sq hu]

/-- Continuous $L^2(\Omega)$ relative error `l2NormOn Ω (u_h - u_ref) / l2NormOn Ω u_ref`.
When `l2NormOn Ω u_ref = 0` (either because `u_ref` vanishes almost everywhere on `Ω` or because
`u_ref` fails to lie in $L^2(\Omega)$ so `ENNReal.toReal ⊤ = 0`), real division totalizes to
`0`. -/
noncomputable def relL2Error {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u_h u_ref : EuclideanSpace ℝ (Fin d) → E) : ℝ :=
  l2NormOn Ω (u_h - u_ref) / l2NormOn Ω u_ref

/-- Definitional expansion of `relL2Error`. -/
theorem relL2Error_def {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u_h u_ref : EuclideanSpace ℝ (Fin d) → E) :
    relL2Error Ω u_h u_ref = l2NormOn Ω (u_h - u_ref) / l2NormOn Ω u_ref :=
  rfl

/-- The continuous $L^2(\Omega)$ relative error is always nonnegative. -/
theorem relL2Error_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u_h u_ref : EuclideanSpace ℝ (Fin d) → E) :
    0 ≤ relL2Error Ω u_h u_ref :=
  div_nonneg (l2NormOn_nonneg Ω _) (l2NormOn_nonneg Ω _)

/-- Reflexivity: the relative $L^2(\Omega)$ error of a field against itself vanishes. -/
@[simp, grind =]
theorem relL2Error_self {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → E) :
    relL2Error Ω u u = 0 := by
  rw [relL2Error_def, sub_self, l2NormOn_zero, zero_div]

/-- Explicit totalized-division behavior when `l2NormOn Ω u_ref = 0` (covering both almost
everywhere zero references and non-$L^2$ references where `ENNReal.toReal ⊤ = 0`). -/
theorem relL2Error_zero_ref {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u_h u_ref : EuclideanSpace ℝ (Fin d) → E)
    (h0 : l2NormOn Ω u_ref = 0) :
    relL2Error Ω u_h u_ref = 0 := by
  rw [relL2Error_def, h0, div_zero]

/-- Simplification of `relL2Error` when the reference field is identically zero. -/
@[simp, grind =]
theorem relL2Error_zero_right {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u_h : EuclideanSpace ℝ (Fin d) → E) :
    relL2Error Ω u_h 0 = 0 :=
  relL2Error_zero_ref Ω u_h 0 (l2NormOn_zero Ω)

/-- Definiteness of `relL2Error` for square-integrable fields against a reference field of
strictly positive $L^2(\Omega)$ norm. -/
theorem relL2Error_eq_zero_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u_h u_ref : EuclideanSpace ℝ (Fin d) → E}
    (hu_h : MeasureTheory.MemLp u_h 2 (MeasureTheory.volume.restrict Ω))
    (hu_ref : MeasureTheory.MemLp u_ref 2 (MeasureTheory.volume.restrict Ω))
    (href_pos : 0 < l2NormOn Ω u_ref) :
    relL2Error Ω u_h u_ref = 0 ↔ u_h =ᵐ[MeasureTheory.volume.restrict Ω] u_ref := by
  have hdiff : MeasureTheory.MemLp (u_h - u_ref) 2 (MeasureTheory.volume.restrict Ω) :=
    hu_h.sub hu_ref
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left href_pos.ne', l2NormOn_def,
    MeasureTheory.toReal_eLpNorm, MeasureTheory.lpNorm_eq_zero hdiff (by norm_num)]
  exact ⟨fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mp hx, fun h ↦ h.mono fun _ hx ↦ sub_eq_zero.mpr hx⟩

/-- Scale invariance of `relL2Error` under nonzero scalar multiplication. -/
theorem relL2Error_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {c : ℝ} (hc : c ≠ 0)
    (u_h u_ref : EuclideanSpace ℝ (Fin d) → E) :
    relL2Error Ω (c • u_h) (c • u_ref) = relL2Error Ω u_h u_ref := by
  rw [relL2Error_def, ← smul_sub, l2NormOn_smul, l2NormOn_smul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← relL2Error_def]

/-- Triangle inequality for `relL2Error` relative to a fixed reference field `u_ref`, under $L^2$
integrability hypotheses. -/
theorem relL2Error_triangle_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u_h v_h u_ref : EuclideanSpace ℝ (Fin d) → E}
    (hu_h : MeasureTheory.MemLp u_h 2 (MeasureTheory.volume.restrict Ω))
    (hv_h : MeasureTheory.MemLp v_h 2 (MeasureTheory.volume.restrict Ω))
    (hu_ref : MeasureTheory.MemLp u_ref 2 (MeasureTheory.volume.restrict Ω)) :
    relL2Error Ω u_h u_ref ≤
      relL2Error Ω v_h u_ref + l2NormOn Ω (u_h - v_h) / l2NormOn Ω u_ref := by
  rw [relL2Error_def, relL2Error_def, add_comm, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (l2NormOn_nonneg Ω u_ref)
  have h1 := hu_h.sub hv_h
  have h2 := hv_h.sub hu_ref
  rw [l2NormOn_def, l2NormOn_def, l2NormOn_def,
    ← ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩) ?_
  calc MeasureTheory.eLpNorm (u_h - u_ref) 2 (MeasureTheory.volume.restrict Ω)
      = MeasureTheory.eLpNorm ((u_h - v_h) + (v_h - u_ref)) 2
          (MeasureTheory.volume.restrict Ω) := by
        congr 1; abel
    _ ≤ MeasureTheory.eLpNorm (u_h - v_h) 2 (MeasureTheory.volume.restrict Ω) +
          MeasureTheory.eLpNorm (v_h - u_ref) 2 (MeasureTheory.volume.restrict Ω) :=
        MeasureTheory.eLpNorm_add_le (by norm_num)

end ContinuousL2Error

section ContinuousH1Error

/-- Continuous $H^1(\Omega)$ relative error `‖u_h - u_ref‖ / ‖u_ref‖` on `TauCeti.W1p volume Ω 2`.
When `u_ref = 0`, real division totalizes to `0`. -/
noncomputable def relH1Error {d : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u_h u_ref : TauCeti.W1p MeasureTheory.volume Ω 2) : ℝ :=
  ‖u_h - u_ref‖ / ‖u_ref‖

/-- Definitional expansion of `relH1Error`. -/
theorem relH1Error_def {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u_h u_ref : TauCeti.W1p MeasureTheory.volume Ω 2) :
    relH1Error Ω u_h u_ref = ‖u_h - u_ref‖ / ‖u_ref‖ :=
  rfl

/-- The continuous $H^1(\Omega)$ relative error is always nonnegative. -/
theorem relH1Error_nonneg {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u_h u_ref : TauCeti.W1p MeasureTheory.volume Ω 2) :
    0 ≤ relH1Error Ω u_h u_ref :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Reflexivity: the relative $H^1(\Omega)$ error of a Sobolev function against itself vanishes. -/
@[simp, grind =]
theorem relH1Error_self {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.W1p MeasureTheory.volume Ω 2) :
    relH1Error Ω u u = 0 := by
  rw [relH1Error_def, sub_self, norm_zero, zero_div]

/-- Totalized-division behavior of `relH1Error` when `u_ref = 0`. -/
@[simp, grind =]
theorem relH1Error_zero_ref {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u_h : TauCeti.W1p MeasureTheory.volume Ω 2) :
    relH1Error Ω u_h 0 = 0 := by
  rw [relH1Error_def, norm_zero, div_zero]

/-- Definiteness of `relH1Error` against a nonzero reference element `u_ref ≠ 0`. -/
theorem relH1Error_eq_zero_iff {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {u_h u_ref : TauCeti.W1p MeasureTheory.volume Ω 2} (hu : u_ref ≠ 0) :
    relH1Error Ω u_h u_ref = 0 ↔ u_h = u_ref := by
  have hnorm : ‖u_ref‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [relH1Error_def, div_eq_zero_iff, or_iff_left hnorm, norm_eq_zero, sub_eq_zero]

/-- Scale invariance of `relH1Error` under nonzero real scalar multiplication. -/
theorem relH1Error_smul {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    {c : ℝ} (hc : c ≠ 0) (u_h u_ref : TauCeti.W1p MeasureTheory.volume Ω 2) :
    relH1Error Ω (c • u_h) (c • u_ref) = relH1Error Ω u_h u_ref := by
  rw [relH1Error_def, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), ← relH1Error_def]

/-- Hilbert graph-norm identity on `TauCeti.W1p volume Ω 2`: the squared $H^1(\Omega)$ norm equals
the sum of the squared $L^2(\Omega)$ norms of the value and weak gradient. -/
theorem h1Norm_sq_eq {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.W1p MeasureTheory.volume Ω 2) :
    ‖u‖ ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 := by
  rw [TauCeti.W1p.value_coe, TauCeti.W1p.gradient_coe]
  exact TauCeti.Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (u : TauCeti.Sobolev1JetLp MeasureTheory.volume Ω 2)

/-- The $L^2(\Omega)$ value norm of a Sobolev function is bounded by its $H^1(\Omega)$ norm. -/
theorem norm_value_le_h1Norm {d : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.W1p MeasureTheory.volume Ω 2) :
    ‖TauCeti.W1p.value u‖ ≤ ‖u‖ :=
  TauCeti.W1p.norm_value_le u

end ContinuousH1Error

section SpaceTimeL2Error

/-- Squared space-time $L^2$ integral `∫ t in 0..T, ∫ x in Ω, ‖u (x, t)‖ ^ 2` of a time-dependent
field `u` on `Ω × [0, T]`. -/
noncomputable def spaceTimeL2Sq {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖u (x, t)‖ ^ 2

/-- Definitional expansion of `spaceTimeL2Sq`. -/
theorem spaceTimeL2Sq_def {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) (u : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    spaceTimeL2Sq Ω T u = ∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖u (x, t)‖ ^ 2 :=
  rfl

/-- The squared space-time $L^2$ integral of the zero field vanishes. -/
@[simp, grind =]
theorem spaceTimeL2Sq_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    spaceTimeL2Sq Ω T (0 : EuclideanSpace ℝ (Fin d) × ℝ → E) = 0 := by
  simp [spaceTimeL2Sq_def]

/-- For `0 ≤ T`, the squared space-time $L^2$ integral is nonnegative. -/
theorem spaceTimeL2Sq_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ} (hT : 0 ≤ T)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    0 ≤ spaceTimeL2Sq Ω T u := by
  rw [spaceTimeL2Sq_def]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Space-time relative $L^2$ error
`Real.sqrt (spaceTimeL2Sq Ω T (u_h - u_ref) / spaceTimeL2Sq Ω T u_ref)`. Totalizes to `0` when the
denominator vanishes or when real division/square root totalizes. -/
noncomputable def spaceTimeRelL2Error {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u_h u_ref : EuclideanSpace ℝ (Fin d) × ℝ → E) : ℝ :=
  Real.sqrt (spaceTimeL2Sq Ω T (u_h - u_ref) / spaceTimeL2Sq Ω T u_ref)

/-- Definitional expansion of `spaceTimeRelL2Error`. -/
theorem spaceTimeRelL2Error_def {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u_h u_ref : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    spaceTimeRelL2Error Ω T u_h u_ref =
      Real.sqrt (spaceTimeL2Sq Ω T (u_h - u_ref) / spaceTimeL2Sq Ω T u_ref) :=
  rfl

/-- The space-time relative $L^2$ error is always nonnegative. -/
theorem spaceTimeRelL2Error_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u_h u_ref : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    0 ≤ spaceTimeRelL2Error Ω T u_h u_ref :=
  Real.sqrt_nonneg _

/-- Reflexivity: the space-time relative $L^2$ error of a field against itself vanishes. -/
@[simp, grind =]
theorem spaceTimeRelL2Error_self {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    spaceTimeRelL2Error Ω T u u = 0 := by
  rw [spaceTimeRelL2Error_def, sub_self, spaceTimeL2Sq_zero, zero_div, Real.sqrt_zero]

/-- Explicit totalized-division behavior of `spaceTimeRelL2Error` when
`spaceTimeL2Sq Ω T u_ref = 0`. -/
theorem spaceTimeRelL2Error_zero_ref {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u_h u_ref : EuclideanSpace ℝ (Fin d) × ℝ → E)
    (h0 : spaceTimeL2Sq Ω T u_ref = 0) :
    spaceTimeRelL2Error Ω T u_h u_ref = 0 := by
  rw [spaceTimeRelL2Error_def, h0, div_zero, Real.sqrt_zero]

/-- Simplification of `spaceTimeRelL2Error` when the reference field is identically zero. -/
@[simp, grind =]
theorem spaceTimeRelL2Error_zero_right {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u_h : EuclideanSpace ℝ (Fin d) × ℝ → E) :
    spaceTimeRelL2Error Ω T u_h 0 = 0 :=
  spaceTimeRelL2Error_zero_ref Ω T u_h 0 (spaceTimeL2Sq_zero Ω T)

/-- Time-independent reduction: for `0 < T` and time-independent $L^2(\Omega)$ fields `u_h, u_ref`
agreeing with `v_h, v_ref` with `0 < l2NormOn Ω v_ref`, `T` cancels and the space-time relative
$L^2$ error coincides with `relL2Error Ω v_h v_ref`. -/
theorem spaceTimeRelL2Error_const_time {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT : 0 < T)
    {u_h u_ref : EuclideanSpace ℝ (Fin d) × ℝ → E}
    {v_h v_ref : EuclideanSpace ℝ (Fin d) → E}
    (hu_h : ∀ x t, u_h (x, t) = v_h x) (hu_ref : ∀ x t, u_ref (x, t) = v_ref x)
    (hv_h : MeasureTheory.MemLp v_h 2 (MeasureTheory.volume.restrict Ω))
    (hv_ref : MeasureTheory.MemLp v_ref 2 (MeasureTheory.volume.restrict Ω))
    (href_pos : 0 < l2NormOn Ω v_ref) :
    spaceTimeRelL2Error Ω T u_h u_ref = relL2Error Ω v_h v_ref := by
  have hnum_sq :
      spaceTimeL2Sq Ω T (u_h - u_ref) = T * l2NormOn Ω (v_h - v_ref) ^ 2 := by
    rw [spaceTimeL2Sq_def]
    have heq : ∀ t : ℝ, (∫ x in Ω, ‖(u_h - u_ref) (x, t)‖ ^ 2) = l2NormOn Ω (v_h - v_ref) ^ 2 := by
      intro t
      rw [l2NormOn_sq_eq_setIntegral (hv_h.sub hv_ref)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [hu_h x t, hu_ref x t]
    simp_rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have href_sq :
      spaceTimeL2Sq Ω T u_ref = T * l2NormOn Ω v_ref ^ 2 := by
    rw [spaceTimeL2Sq_def]
    have heq : ∀ t : ℝ, (∫ x in Ω, ‖u_ref (x, t)‖ ^ 2) = l2NormOn Ω v_ref ^ 2 := by
      intro t
      rw [l2NormOn_sq_eq_setIntegral hv_ref]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [hu_ref x t]
    simp_rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [spaceTimeRelL2Error_def, hnum_sq, href_sq, mul_div_mul_left _ _ hT.ne', ← div_pow,
    Real.sqrt_sq (div_nonneg (l2NormOn_nonneg Ω _) href_pos.le), relL2Error_def]

end SpaceTimeL2Error

section ComplexAndNavierStokes

/-- Pointwise squared discrepancy `(p_h - p_ref) ^ 2 + (q_h - q_ref) ^ 2` between complex-valued
fields represented by their real and imaginary parts. -/
def complexSqError (p_h q_h p_ref q_ref : ℝ) : ℝ :=
  (p_h - p_ref) ^ 2 + (q_h - q_ref) ^ 2

/-- Definitional expansion of `complexSqError`. -/
theorem complexSqError_def (p_h q_h p_ref q_ref : ℝ) :
    complexSqError p_h q_h p_ref q_ref = (p_h - p_ref) ^ 2 + (q_h - q_ref) ^ 2 :=
  rfl

/-- `complexSqError` is always nonnegative. -/
theorem complexSqError_nonneg (p_h q_h p_ref q_ref : ℝ) :
    0 ≤ complexSqError p_h q_h p_ref q_ref :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `complexSqError` vanishes when approximation and reference components coincide. -/
@[simp, grind =]
theorem complexSqError_self (p q : ℝ) : complexSqError p q p q = 0 := by
  simp [complexSqError_def]

/-- `complexSqError` equals `Complex.normSq (⟨p_h, q_h⟩ - ⟨p_ref, q_ref⟩)`. -/
theorem complexSqError_eq_complex_normSq (p_h q_h p_ref q_ref : ℝ) :
    complexSqError p_h q_h p_ref q_ref =
      Complex.normSq ((⟨p_h, q_h⟩ : ℂ) - ⟨p_ref, q_ref⟩) := by
  rw [complexSqError_def, Complex.normSq_apply]
  simp [sq]

/-- `complexSqError` equals the squared norm `‖(⟨p_h, q_h⟩ : ℂ) - ⟨p_ref, q_ref⟩‖ ^ 2`. -/
theorem complexSqError_eq_complex_norm_sq (p_h q_h p_ref q_ref : ℝ) :
    complexSqError p_h q_h p_ref q_ref =
      ‖(⟨p_h, q_h⟩ : ℂ) - ⟨p_ref, q_ref⟩‖ ^ 2 := by
  rw [complexSqError_eq_complex_normSq, Complex.normSq_eq_norm_sq]

/-- `complexSqError` equals the squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem complexSqError_eq_euclidean_norm_sq (p_h q_h p_ref q_ref : ℝ) :
    complexSqError p_h q_h p_ref q_ref =
      ‖(WithLp.toLp 2 ![p_h, q_h] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![p_ref, q_ref]‖ ^ 2 := by
  rw [complexSqError_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply]

/-- Relative $L^2(\Omega)$ error of a 3D Navier--Stokes velocity approximation `v_h` against
`v_ref`. -/
noncomputable def nsVelocityRelError (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (v_h v_ref : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  relL2Error Ω v_h v_ref

/-- Definitional expansion of `nsVelocityRelError`. -/
theorem nsVelocityRelError_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (v_h v_ref : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    nsVelocityRelError Ω v_h v_ref = relL2Error Ω v_h v_ref :=
  rfl

/-- `nsVelocityRelError` is always nonnegative. -/
theorem nsVelocityRelError_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (v_h v_ref : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ nsVelocityRelError Ω v_h v_ref :=
  relL2Error_nonneg Ω v_h v_ref

/-- Reflexivity of `nsVelocityRelError`. -/
@[simp, grind =]
theorem nsVelocityRelError_self (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    nsVelocityRelError Ω v v = 0 :=
  relL2Error_self Ω v

/-- Simplification of `nsVelocityRelError` when the reference velocity is identically zero. -/
@[simp, grind =]
theorem nsVelocityRelError_zero_right (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (v_h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    nsVelocityRelError Ω v_h 0 = 0 :=
  relL2Error_zero_right Ω v_h

/-- Relative $L^2(\Omega)$ error of a 3D Navier--Stokes pressure approximation `p_h` against
`p_ref`. -/
noncomputable def nsPressureRelError (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (p_h p_ref : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  relL2Error Ω p_h p_ref

/-- Definitional expansion of `nsPressureRelError`. -/
theorem nsPressureRelError_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (p_h p_ref : EuclideanSpace ℝ (Fin 3) → ℝ) :
    nsPressureRelError Ω p_h p_ref = relL2Error Ω p_h p_ref :=
  rfl

/-- `nsPressureRelError` is always nonnegative. -/
theorem nsPressureRelError_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (p_h p_ref : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ nsPressureRelError Ω p_h p_ref :=
  relL2Error_nonneg Ω p_h p_ref

/-- Reflexivity of `nsPressureRelError`. -/
@[simp, grind =]
theorem nsPressureRelError_self (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) :
    nsPressureRelError Ω p p = 0 :=
  relL2Error_self Ω p

/-- Simplification of `nsPressureRelError` when the reference pressure is identically zero. -/
@[simp, grind =]
theorem nsPressureRelError_zero_right (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (p_h : EuclideanSpace ℝ (Fin 3) → ℝ) :
    nsPressureRelError Ω p_h 0 = 0 :=
  relL2Error_zero_right Ω p_h

private def unitOpenCubeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, 0 < x i ∧ x i < 1}

private theorem isOpen_unitOpenCubeSet (d : ℕ) : IsOpen (unitOpenCubeSet d) := by
  have heq :
      unitOpenCubeSet d = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 < x i ∧ x i < 1} := by
    ext x
    simp [unitOpenCubeSet]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  exact (isOpen_lt continuous_const hproj).inter (isOpen_lt hproj continuous_const)

private theorem nonempty_unitOpenCubeSet (d : ℕ) : (unitOpenCubeSet d).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ)), fun i ↦ ?_⟩
  norm_num

private theorem volume_unitOpenCubeSet_ne_zero (d : ℕ) :
    MeasureTheory.volume (unitOpenCubeSet d) ≠ 0 :=
  (isOpen_unitOpenCubeSet d).measure_ne_zero MeasureTheory.volume (nonempty_unitOpenCubeSet d)

private theorem volume_unitOpenCubeSet_lt_top (d : ℕ) :
    MeasureTheory.volume (unitOpenCubeSet d) < ⊤ := by
  have hsub : unitOpenCubeSet d ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (d + 1) := by
    intro x hx
    rw [EuclideanSpace.closedBall_zero_eq _ (by positivity)]
    have hle : ∑ i : Fin d, x i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi := hx i
      nlinarith
    calc ∑ i : Fin d, x i ^ 2 ≤ (d : ℝ) := by simpa using hle
      _ ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
  exact lt_of_le_of_lt (MeasureTheory.measure_mono hsub) MeasureTheory.measure_closedBall_lt_top

private theorem l2NormOn_const_pos {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : MeasureTheory.volume Ω ≠ 0) (hΩ_fin : MeasureTheory.volume Ω < ⊤)
    {c : E} (hc : c ≠ 0) :
    0 < l2NormOn Ω (fun _ ↦ c) := by
  have hμ_ne : MeasureTheory.volume.restrict Ω ≠ 0 := by
    intro h0
    apply hΩ_ne
    have h1 : (MeasureTheory.volume.restrict Ω) Set.univ = 0 := by simp [h0]
    simpa [MeasureTheory.Measure.restrict_apply_univ] using h1
  have hμ_pos : 0 < (MeasureTheory.volume.restrict Ω).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hΩ_ne hΩ_fin.ne
  rw [l2NormOn_def, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_const (by norm_num) hμ_ne c]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  positivity

/-- Non-collapse separation witness on the open unit cube `(0, 1)^3`: there exist explicit pairs
`(v_h, p_h)` and `(v_ref, p_ref)` where `nsVelocityRelError = 0 < nsPressureRelError`, and explicit
pairs where `nsPressureRelError = 0 < nsVelocityRelError`, demonstrating that the two metrics are
genuinely independent. -/
theorem ns_noncollapse_separation_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, 0 < x i ∧ x i < 1}
    (∃ v_h v_ref : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ∃ p_h p_ref : EuclideanSpace ℝ (Fin 3) → ℝ,
        0 < l2NormOn Ω v_ref ∧ 0 < l2NormOn Ω p_ref ∧
        nsVelocityRelError Ω v_h v_ref = 0 ∧
        nsPressureRelError Ω p_h p_ref = 1 ∧
        nsVelocityRelError Ω v_h v_ref < nsPressureRelError Ω p_h p_ref) ∧
    (∃ v_h v_ref : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ∃ p_h p_ref : EuclideanSpace ℝ (Fin 3) → ℝ,
        0 < l2NormOn Ω v_ref ∧ 0 < l2NormOn Ω p_ref ∧
        nsPressureRelError Ω p_h p_ref = 0 ∧
        nsVelocityRelError Ω v_h v_ref = 1 ∧
        nsPressureRelError Ω p_h p_ref < nsVelocityRelError Ω v_h v_ref) := by
  intro Ω
  have hΩ_eq : Ω = unitOpenCubeSet 3 := rfl
  have hv_const : (WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h0
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    simp at h0'
  have hv_pos : 0 < l2NormOn Ω (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))) := by
    rw [hΩ_eq]
    exact l2NormOn_const_pos (volume_unitOpenCubeSet_ne_zero 3)
      (volume_unitOpenCubeSet_lt_top 3) hv_const
  have hp_pos : 0 < l2NormOn Ω (fun _ ↦ (1 : ℝ)) := by
    rw [hΩ_eq]
    exact l2NormOn_const_pos (volume_unitOpenCubeSet_ne_zero 3)
      (volume_unitOpenCubeSet_lt_top 3) one_ne_zero
  have hp_rel : nsPressureRelError Ω (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [nsPressureRelError_def, relL2Error_def]
    have hsub : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (2 : ℝ)) - (fun _ ↦ (1 : ℝ)) =
        fun _ ↦ (1 : ℝ) := by
      ext x; norm_num
    rw [hsub, div_self hp_pos.ne']
  have hv_rel : nsVelocityRelError Ω (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ)))
      (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))) = 1 := by
    rw [nsVelocityRelError_def, relL2Error_def]
    have hsub : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ))) -
        (fun _ ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))) =
        fun _ ↦ WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) := by
      ext x i
      simp only [Pi.sub_apply, PiLp.sub_apply]
      norm_num
    rw [hsub, div_self hv_pos.ne']
  refine ⟨⟨_, _, _, _, hv_pos, hp_pos, nsVelocityRelError_self Ω _, hp_rel, ?_⟩,
    ⟨_, _, _, _, hv_pos, hp_pos, nsPressureRelError_self Ω _, hv_rel, ?_⟩⟩
  · rw [nsVelocityRelError_self, hp_rel]; norm_num
  · rw [nsPressureRelError_self, hv_rel]; norm_num

end ComplexAndNavierStokes

section DOFGainAndDiscreteBridge

/-- Degree-of-freedom gain `dofUniform / dofPinnAmr` of adaptive refinement over uniform
refinement. Real division totalizes to `0` if `dofPinnAmr = 0`. -/
noncomputable def dofGain (dofUniform dofPinnAmr : ℝ) : ℝ :=
  dofUniform / dofPinnAmr

/-- Definitional expansion of `dofGain`. -/
theorem dofGain_def (dofUniform dofPinnAmr : ℝ) :
    dofGain dofUniform dofPinnAmr = dofUniform / dofPinnAmr :=
  rfl

/-- `dofGain` is nonnegative whenever both degree-of-freedom counts are nonnegative. -/
theorem dofGain_nonneg {dofUniform dofPinnAmr : ℝ} (hu : 0 ≤ dofUniform) (ha : 0 ≤ dofPinnAmr) :
    0 ≤ dofGain dofUniform dofPinnAmr :=
  div_nonneg hu ha

/-- Totalized-division simplification when `dofUniform = 0`. -/
@[simp, grind =]
theorem dofGain_zero_left (dofPinnAmr : ℝ) : dofGain 0 dofPinnAmr = 0 := by
  rw [dofGain_def, zero_div]

/-- Totalized-division simplification when `dofPinnAmr = 0`. -/
@[simp, grind =]
theorem dofGain_zero_right (dofUniform : ℝ) : dofGain dofUniform 0 = 0 := by
  rw [dofGain_def, div_zero]

/-- Unit denominator simplification for `dofGain`. -/
@[simp, grind =]
theorem dofGain_one_right (dofUniform : ℝ) : dofGain dofUniform 1 = dofUniform := by
  rw [dofGain_def, div_one]

/-- For a strictly positive adaptive DOF count `0 < dofPinnAmr`, `dofGain > 1` holds if and only
if `dofPinnAmr < dofUniform`. -/
theorem one_lt_dofGain_iff {dofUniform dofPinnAmr : ℝ} (ha : 0 < dofPinnAmr) :
    1 < dofGain dofUniform dofPinnAmr ↔ dofPinnAmr < dofUniform := by
  rw [dofGain_def, one_lt_div ha]

private theorem l2NormOn_iUnion_piecewiseConst {n d : ℕ}
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Function.onFun Disjoint C))
    {h : ℝ} (hh : 0 < h) (hvol : ∀ i, MeasureTheory.volume (C i) = ENNReal.ofReal h)
    {c : Fin n → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ i, ∀ x ∈ C i, u x = c i) :
    l2NormOn (⋃ i, C i) u = Real.sqrt h * NumericalAnalysis.l2GridNorm c := by
  have hae_i : ∀ i, u =ᵐ[MeasureTheory.volume.restrict (C i)] fun _ ↦ c i := fun i ↦
    (MeasureTheory.ae_restrict_mem (hmeas i)).mono fun x hx ↦ hu i x hx
  have hmem_i : ∀ i, MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (C i)) := by
    intro i
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (C i)) :=
      ⟨by simp [hvol i]⟩
    exact (MeasureTheory.memLp_const (c i)).ae_eq (hae_i i).symm
  have hmem : MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (⋃ i, C i)) :=
    MeasureTheory.MemLp.restrict_of_subset_iUnion (Set.Subset.refl _) hmem_i
  have hint_i : ∀ i, MeasureTheory.IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (C i) MeasureTheory.volume :=
    fun i ↦ (hmem_i i).integrable_norm_pow two_ne_zero
  rw [l2NormOn_eq_sqrt_setIntegral hmem, MeasureTheory.integral_iUnion_fintype hmeas hdisj hint_i]
  have hcell : ∀ i, ∫ x in C i, ‖u x‖ ^ 2 = h * (c i) ^ 2 := by
    intro i
    have hsq :
        (fun x ↦ ‖u x‖ ^ 2) =ᵐ[MeasureTheory.volume.restrict (C i)] fun _ ↦ (c i) ^ 2 :=
      (hae_i i).mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs]
    rw [MeasureTheory.integral_congr_ae hsq, MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.measureReal_def, hvol i, ENNReal.toReal_ofReal hh.le]
  simp_rw [hcell, ← Finset.mul_sum]
  rw [Real.sqrt_mul hh.le, ← NumericalAnalysis.l2GridNorm_def]

/-- Exact discrete-to-continuous bridge: on a finite collection of `n` pairwise-disjoint measurable
cells `C i` of common positive finite volume `h > 0`, the continuous relative $L^2$ error on
`⋃ i, C i` between piecewise-constant fields taking values `a i` and `b i` on `C i` equals
`NumericalAnalysis.relativeL2Error b a`, with the cell volume `h` canceling. -/
theorem relL2Error_piecewiseConst_eq_relativeL2Error {n d : ℕ}
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (Function.onFun Disjoint C))
    {h : ℝ} (hh : 0 < h) (hvol : ∀ i, MeasureTheory.volume (C i) = ENNReal.ofReal h)
    (a b : Fin n → ℝ) (u_h u_ref : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_h : ∀ i, ∀ x ∈ C i, u_h x = a i) (hu_ref : ∀ i, ∀ x ∈ C i, u_ref x = b i) :
    relL2Error (⋃ i, C i) u_h u_ref = NumericalAnalysis.relativeL2Error b a := by
  have hdiff : ∀ i, ∀ x ∈ C i, (u_h - u_ref) x = (a - b) i := by
    intro i x hx
    simp [hu_h i x hx, hu_ref i x hx]
  have hnum := l2NormOn_iUnion_piecewiseConst hmeas hdisj hh hvol hdiff
  have href := l2NormOn_iUnion_piecewiseConst hmeas hdisj hh hvol hu_ref
  have hsqrt_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  rw [relL2Error_def, hnum, href, mul_div_mul_left _ _ hsqrt_ne,
    NumericalAnalysis.l2GridNorm_sub_comm a b, ← NumericalAnalysis.relativeL2Error_def]

/-- Number of unique grid vertices `(n + 1) ^ d` on a uniform `d`-dimensional structured mesh with
`n` cells along each coordinate axis. -/
def uniformGridVertexCount (d n : ℕ) : ℕ :=
  (n + 1) ^ d

/-- Definitional expansion of `uniformGridVertexCount`. -/
theorem uniformGridVertexCount_def (d n : ℕ) :
    uniformGridVertexCount d n = (n + 1) ^ d :=
  rfl

/-- Zero-dimensional uniform vertex count equals `1`. -/
@[simp, grind =]
theorem uniformGridVertexCount_zero_dim (n : ℕ) : uniformGridVertexCount 0 n = 1 := by
  simp [uniformGridVertexCount_def]

/-- Zero-cell uniform vertex count equals `1`. -/
@[simp, grind =]
theorem uniformGridVertexCount_zero_cells (d : ℕ) : uniformGridVertexCount d 0 = 1 := by
  simp [uniformGridVertexCount_def]

/-- Uniform 2D nonlinear Schrödinger grid vertex count (`48 × 48` cells -> `2401` vertices). -/
theorem uniformGridVertexCount_nls_2d : uniformGridVertexCount 2 48 = 2401 := by
  norm_num [uniformGridVertexCount_def]

/-- Uniform 3D Navier--Stokes grid vertex count (`8 × 8 × 8` cells -> `729` vertices). -/
theorem uniformGridVertexCount_ns_3d : uniformGridVertexCount 3 8 = 729 := by
  norm_num [uniformGridVertexCount_def]

/-- Reported Burgers DOF gain of PINN-threshold AMR (`60` DOF) over uniform refinement
(`192` DOF): `192 / 60 = 16 / 5 = 3.2`. -/
theorem burgers_dofGain_eq : dofGain 192 60 = 16 / 5 := by
  norm_num [dofGain_def]

/-- Reported Burgers relative $L^2$ error reduction of PINN-threshold AMR (`0.021067`) over
`192`-DOF uniform refinement (`0.022617`), approximately `6.85%`. -/
theorem burgers_rel_error_reduction_vs_uniform192 :
    (0.0685 : ℝ) < (0.022617 - 0.021067) / 0.022617 ∧
      (0.022617 - 0.021067) / 0.022617 < (0.0686 : ℝ) := by
  norm_num

/-- Reported Burgers relative $L^2$ error reduction of PINN-threshold AMR (`0.021067`) over
matched `60`-DOF uniform refinement (`0.064813`), approximately `67.5%`. -/
theorem burgers_matched_dof60_reduction :
    (0.6749 : ℝ) < (0.064813 - 0.021067) / 0.064813 ∧
      (0.064813 - 0.021067) / 0.064813 < (0.6750 : ℝ) := by
  norm_num

/-- Reported 2D nonlinear Schrödinger proxy error reduction of PINN-Dörfler AMR (`0.001592`)
over random refinement (`0.006742`), approximately `76.39%`. -/
theorem nls_rel_error_reduction_vs_random :
    (0.7638 : ℝ) < (0.006742 - 0.001592) / 0.006742 ∧
      (0.006742 - 0.001592) / 0.006742 < (0.7639 : ℝ) := by
  norm_num

/-- Non-vacuity witness on `(0, 1)^2`: explicit square-integrable and Sobolev
(`TauCeti.W1p.const`) fields attaining strictly positive nontrivial values `1 / 2` for `relL2Error`,
`relH1Error`, and `spaceTimeRelL2Error`. -/
theorem metrics_nonvacuity_witness_unitSquare :
    ∃ Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)),
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) = {x | ∀ i : Fin 2, 0 < x i ∧ x i < 1} ∧
      (∃ v_h v_ref : EuclideanSpace ℝ (Fin 2) → ℝ,
        relL2Error (Ω : Set (EuclideanSpace ℝ (Fin 2))) v_h v_ref = 1 / 2 ∧
        0 < relL2Error (Ω : Set (EuclideanSpace ℝ (Fin 2))) v_h v_ref) ∧
      (∃ u_h u_ref : TauCeti.W1p MeasureTheory.volume Ω 2,
        relH1Error Ω u_h u_ref = 1 / 2 ∧
        0 < relH1Error Ω u_h u_ref) ∧
      (∃ U_h U_ref : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
        spaceTimeRelL2Error (Ω : Set (EuclideanSpace ℝ (Fin 2))) 1 U_h U_ref = 1 / 2 ∧
        0 < spaceTimeRelL2Error (Ω : Set (EuclideanSpace ℝ (Fin 2))) 1 U_h U_ref) := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨unitOpenCubeSet 2, isOpen_unitOpenCubeSet 2⟩
  have hΩ_ne : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
    volume_unitOpenCubeSet_ne_zero 2
  have hΩ_fin : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
    volume_unitOpenCubeSet_lt_top 2
  have _ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa [MeasureTheory.Measure.restrict_apply_univ] using hΩ_fin⟩
  let v_h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (3 / 2 : ℝ)
  let v_ref : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (1 : ℝ)
  have hv_ref_pos : 0 < l2NormOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) v_ref :=
    l2NormOn_const_pos hΩ_ne hΩ_fin one_ne_zero
  have hv_rel : relL2Error (Ω : Set (EuclideanSpace ℝ (Fin 2))) v_h v_ref = 1 / 2 := by
    have hsub : v_h - v_ref = (1 / 2 : ℝ) • v_ref := by
      ext x
      simp [v_h, v_ref]
      norm_num
    rw [relL2Error_def, hsub, l2NormOn_smul, abs_of_pos (by norm_num),
      mul_div_cancel_right₀ _ hv_ref_pos.ne']
  let u_h : TauCeti.W1p MeasureTheory.volume Ω 2 := TauCeti.W1p.const (3 / 2 : ℝ)
  let u_ref : TauCeti.W1p MeasureTheory.volume Ω 2 := TauCeti.W1p.const (1 : ℝ)
  have hu_sub : u_h - u_ref = (1 / 2 : ℝ) • u_ref := by
    apply TauCeti.W1p.ext_value
    rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_sub, map_smul,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.value_const,
      TauCeti.W1p.value_const]
    apply MeasureTheory.Lp.ext
    refine (MeasureTheory.Lp.coeFn_sub _ _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (MeasureTheory.Lp.coeFn_smul _ _).symm
    filter_upwards [
      MeasureTheory.Lp.coeFn_const 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (3 / 2 : ℝ),
      MeasureTheory.Lp.coeFn_const 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)]
      with x h3 h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h3, h1, Function.const_apply]
    norm_num
  have hval_norm :
      ‖TauCeti.W1p.value u_ref‖ = l2NormOn (Ω : Set (EuclideanSpace ℝ (Fin 2))) v_ref := by
    rw [TauCeti.W1p.value_const, MeasureTheory.Lp.norm_def,
      MeasureTheory.eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_const _ _ _)]
    rfl
  have hu_ref_pos : 0 < ‖u_ref‖ :=
    lt_of_lt_of_le (hval_norm ▸ hv_ref_pos) (norm_value_le_h1Norm Ω u_ref)
  have hu_rel : relH1Error Ω u_h u_ref = 1 / 2 := by
    rw [relH1Error_def, hu_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      mul_div_cancel_right₀ _ hu_ref_pos.ne']
  let U_h : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ v_h p.1
  let U_ref : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ v_ref p.1
  have hU_rel :
      spaceTimeRelL2Error (Ω : Set (EuclideanSpace ℝ (Fin 2))) 1 U_h U_ref = 1 / 2 := by
    have hU_eq := spaceTimeRelL2Error_const_time (u_h := U_h) (u_ref := U_ref)
      (v_h := v_h) (v_ref := v_ref) (by norm_num : (0 : ℝ) < 1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (MeasureTheory.memLp_const _) (MeasureTheory.memLp_const _) hv_ref_pos
    rw [hU_eq, hv_rel]
  refine ⟨Ω, rfl,
    ⟨v_h, v_ref, hv_rel, by rw [hv_rel]; norm_num⟩,
    ⟨u_h, u_ref, hu_rel, by rw [hu_rel]; norm_num⟩,
    ⟨U_h, U_ref, hU_rel, by rw [hU_rel]; norm_num⟩⟩

end DOFGainAndDiscreteBridge

end Papers.arxiv_2606_02475
