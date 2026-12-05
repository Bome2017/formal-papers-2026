module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2605_11646.AnisotropicCharts

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Riemann-Type Stationary Surfaces of Type I (`arXiv:2605.11646`, Section 3, Theorem `\ref{t5}`)

Complete formalization of the non-rotational Type I stationary (`Λ = 0`) circle-foliated surfaces
`Σ_{λ,c}` and their periodic extensions `Σ̃_{λ,c}` from Section 3 (Theorem `\ref{t5}`,
`\eqref{rie1}`) of `arXiv:2605.11646`:

- Explicit horizontal-circle parametrization `typeIParam`, foliation `typeIFoliation`, surface
  `typeISurface`, and exact verification of `IsDirichletCAMC 0`.
- Exact implicit equation characterization of the periodic extension `typeIExtendedSurface`.
- All six items of Theorem `\ref{t5}`: (1) slab containment, (2) reflection symmetry across `y = 0`
  and `180°` rotation symmetry about the `y`-axis, (3) strict overlap and pairwise intersection of
  projected foliation circles, (4) exact closure intersections with `z = ±π / (2c)`, (5) periodic
  stationary extension with explicit harmonic local graphs across every non-vertical point of the
  boundary lines `L_k`, vertical-translation and Schwarz-reflection symmetries, and exact horizontal
  slice structure (lines vs. circles), and (6) planar ends as `s → ±π / (2c)`.
- Formal refutation of both typographical misprints in Theorem `\ref{t5}(5)`.

## Main declarations

- `typeIa`, `typeIr`, `typeIDomain`, `typeIParam`, `typeIParam_eq_rie1`, `typeIFoliation`,
  `typeISurface`, `isDirichletCAMC_typeIFoliation`, `typeIExtendedSurface`,
  `mem_typeIExtendedSurface_iff_implicit_eq`.
- `typeI_mem_slab`, `typeI_symm_plane_y`, `typeI_symm_rotY`, `typeI_circles_overlap`,
  `typeI_projected_circles_intersect`, `typeI_closure_inter_top`, `typeI_closure_inter_bot`.
- `typeILocalGraph`, `harmonicAt_typeILocalGraph`, `graphImmersion_typeILocalGraph_mem`,
  `dirichletAnisotropicMeanCurvature_typeILocalGraph`, `typeIShiftFoliation`,
  `isDirichletCAMC_typeIShiftFoliation`, `typeIExtendedSurface_symm_shift`,
  `typeIExtendedSurface_symm_schwarz`, `typeIExtendedSurface_slice_line`,
  `typeIExtendedSurface_slice_circle`.
- `typeI_erratum_translation_formula_false`, `typeI_erratum_line_plane_formula_false`.
- `typeI_asymptotic_plane_top`, `typeI_asymptotic_plane_bot`, `typeIExtended_asymptotic_planes`.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 3, Theorem `\ref{t5}` (`\eqref{rie1}`).

## Formalization notes

Two typographical misprints in Theorem `\ref{t5}` item (5) are formally refuted:
1. `typeI_erratum_translation_formula_false`: the printed map `(x, y, z) ↦ (x, y, (2k+1)π/(2c))`
   collapses `z` to a constant and does not map `Σ_{λ,c}` into `Σ̃_{λ,c}`; the intended vertical
   translations are `(x, y, z) ↦ (x, y, z + kπ/c)`.
2. `typeI_erratum_line_plane_formula_false`: the printed plane formula `z = (2k+1)kπ/(2c)` has an
   extraneous factor `k` (yielding `z = 0` at `k = 0`, where the slice is a circle, not a line);
   the straight lines lie at `z = (2k+1)π/(2c)`.
-/

public section

namespace Papers.arxiv_2605_11646

open Filter Function InnerProductSpace Laplacian Matrix ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Type I Profile Functions, Parametrization, Foliation, and Stationarity -/

/-- Horizontal center coordinate `a(s) = (c / lam) tan(cs)` of the Type I surface `Σ_{λ,c}`. -/
def typeIa (lam c s : ℝ) : ℝ :=
  (c / lam) * Real.tan (c * s)

/-- Defining formula for `typeIa`. -/
theorem typeIa_def (lam c : ℝ) : typeIa lam c = fun s ↦ (c / lam) * Real.tan (c * s) := by rfl

@[simp, grind =] theorem typeIa_apply (lam c s : ℝ) :
    typeIa lam c s = (c / lam) * Real.tan (c * s) := by rfl

/-- Circle radius `r(s) = c / (lam cos(cs))` of the Type I surface `Σ_{λ,c}`. -/
def typeIr (lam c s : ℝ) : ℝ :=
  c / (lam * Real.cos (c * s))

/-- Defining formula for `typeIr`. -/
theorem typeIr_def (lam c : ℝ) : typeIr lam c = fun s ↦ c / (lam * Real.cos (c * s)) := by rfl

@[simp, grind =] theorem typeIr_apply (lam c s : ℝ) :
    typeIr lam c s = c / (lam * Real.cos (c * s)) := by rfl

/-- Open slab interval `I = (-π / (2c), π / (2c))` for the Type I surface `Σ_{λ,c}`. -/
def typeIDomain (c : ℝ) : Set ℝ :=
  Set.Ioo (-(Real.pi / (2 * c))) (Real.pi / (2 * c))

/-- Defining formula for `typeIDomain`. -/
theorem typeIDomain_def (c : ℝ) :
    typeIDomain c = Set.Ioo (-(Real.pi / (2 * c))) (Real.pi / (2 * c)) := by rfl

@[simp, grind =] theorem mem_typeIDomain_iff (c s : ℝ) :
    s ∈ typeIDomain c ↔ -(Real.pi / (2 * c)) < s ∧ s < Real.pi / (2 * c) := Iff.rfl

/-- Horizontal-circle parametrization `X(s, θ)` of the Type I surface `Σ_{λ,c}`. -/
def typeIParam (lam c : ℝ) : ℝ² → ℝ³ :=
  horizCircleParam (typeIa lam c) (fun _ ↦ 0) (typeIr lam c)

/-- Defining formula for `typeIParam`. -/
theorem typeIParam_def (lam c : ℝ) :
    typeIParam lam c = horizCircleParam (typeIa lam c) (fun _ ↦ 0) (typeIr lam c) := by rfl

@[simp, grind =] theorem typeIParam_apply_zero (lam c : ℝ) (p : ℝ²) :
    typeIParam lam c p 0 = typeIa lam c (p 0) + typeIr lam c (p 0) * Real.cos (p 1) := by
  simp [typeIParam_def]

@[simp, grind =] theorem typeIParam_apply_one (lam c : ℝ) (p : ℝ²) :
    typeIParam lam c p 1 = typeIr lam c (p 0) * Real.sin (p 1) := by
  simp [typeIParam_def]

@[simp, grind =] theorem typeIParam_apply_two (lam c : ℝ) (p : ℝ²) :
    typeIParam lam c p 2 = p 0 := by
  simp [typeIParam_def]

/-- Explicit equation `\eqref{rie1}` for `typeIParam`. -/
theorem typeIParam_eq_rie1 (lam c s θ : ℝ) :
    typeIParam lam c (toLp 2 ![s, θ]) =
      toLp 2 ![(c / lam) * ((Real.sin (c * s) + Real.cos θ) / Real.cos (c * s)),
        (c / (lam * Real.cos (c * s))) * Real.sin θ, s] := by
  ext k; fin_cases k
  · simp [Real.tan_eq_sin_div_cos]; ring
  · simp
  · simp

private lemma mul_mem_Ioo_pi_div_two {c s : ℝ} (hc : 0 < c) (hs : s ∈ typeIDomain c) :
    -(Real.pi / 2) < c * s ∧ c * s < Real.pi / 2 := by
  rw [mem_typeIDomain_iff] at hs
  exact ⟨by rw [show -(Real.pi / 2) = c * -(Real.pi / (2 * c)) by field_simp [hc.ne']]
            exact mul_lt_mul_of_pos_left hs.1 hc,
    by rw [show Real.pi / 2 = c * (Real.pi / (2 * c)) by field_simp [hc.ne']]
       exact mul_lt_mul_of_pos_left hs.2 hc⟩

private lemma cos_mul_pos_of_mem_typeIDomain {c s : ℝ} (hc : 0 < c) (hs : s ∈ typeIDomain c) :
    0 < Real.cos (c * s) :=
  Real.cos_pos_of_mem_Ioo (mul_mem_Ioo_pi_div_two hc hs)

/-- Strict positivity of `typeIr lam c s` on `typeIDomain c` when `lam > 0` and `c > 0`. -/
theorem typeIr_pos {lam c s : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hs : s ∈ typeIDomain c) :
    0 < typeIr lam c s :=
  div_pos hc (mul_pos hlam (cos_mul_pos_of_mem_typeIDomain hc hs))

private lemma contDiffOn_typeIa (lam c : ℝ) (hc : 0 < c) :
    ContDiffOn ℝ ⊤ (typeIa lam c) (typeIDomain c) := by
  have heq : typeIa lam c = fun s ↦ (c / lam) * (Real.sin (c * s) / Real.cos (c * s)) := by
    funext s; simp [typeIa_apply, Real.tan_eq_sin_div_cos]
  rw [heq]
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ c * s) := contDiff_const.mul contDiff_id
  exact contDiffOn_const.mul
    ((Real.contDiff_sin.comp hlin).contDiffOn.div (Real.contDiff_cos.comp hlin).contDiffOn
      fun s hs ↦ (cos_mul_pos_of_mem_typeIDomain hc hs).ne')

private lemma contDiffOn_typeIr (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    ContDiffOn ℝ ⊤ (typeIr lam c) (typeIDomain c) := by
  rw [typeIr_def]
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ c * s) := contDiff_const.mul contDiff_id
  exact contDiffOn_const.div (contDiffOn_const.mul (Real.contDiff_cos.comp hlin).contDiffOn)
    fun s hs ↦ mul_ne_zero hlam.ne' (cos_mul_pos_of_mem_typeIDomain hc hs).ne'

private lemma isOpen_typeIDomain (c : ℝ) : IsOpen (typeIDomain c) := isOpen_Ioo

private lemma nonempty_typeIDomain {c : ℝ} (hc : 0 < c) : (typeIDomain c).Nonempty :=
  ⟨0, by rw [mem_typeIDomain_iff]; exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩⟩

private lemma isPreconnected_typeIDomain (c : ℝ) : IsPreconnected (typeIDomain c) :=
  isPreconnected_Ioo

/-- The Type I surface `Σ_{λ,c}` as a smooth horizontal-plane `CyclicFoliation`. -/
def typeIFoliation (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) : CyclicFoliation :=
  horizCircleFoliation (typeIDomain c) (typeIa lam c) (fun _ ↦ 0) (typeIr lam c)
    (isOpen_typeIDomain c) (nonempty_typeIDomain hc) (isPreconnected_typeIDomain c)
    (contDiffOn_typeIa lam c hc) contDiffOn_const (contDiffOn_typeIr lam c hlam hc)
    (fun _ hs ↦ typeIr_pos hlam hc hs)

@[simp, grind =] theorem typeIFoliation_domain (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    (typeIFoliation lam c hlam hc).domain = typeIDomain c := by
  rw [typeIFoliation, horizCircleFoliation_domain]

@[simp, grind =] theorem typeIFoliation_param (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    (typeIFoliation lam c hlam hc).param = typeIParam lam c := by
  rw [typeIFoliation, horizCircleFoliation_param, typeIParam_def]

/-- The geometric Type I surface `Σ_{λ,c} ⊆ ℝ³`. -/
def typeISurface (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) : Set ℝ³ :=
  (typeIFoliation lam c hlam hc).surface

/-- Defining formula for `typeISurface`. -/
theorem typeISurface_def (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeISurface lam c hlam hc = (typeIFoliation lam c hlam hc).surface := by rfl

/-- Membership characterization of `typeISurface`. -/
theorem mem_typeISurface_iff {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {x : ℝ³} :
    x ∈ typeISurface lam c hlam hc ↔
      ∃ s ∈ typeIDomain c, ∃ θ : ℝ, typeIParam lam c (toLp 2 ![s, θ]) = x := by
  rw [typeISurface_def, CyclicFoliation.mem_surface_iff, typeIFoliation_domain,
    typeIFoliation_param]

private lemma hasDerivAt_typeIa {lam c s : ℝ} (hlam : lam ≠ 0) (hcos : Real.cos (c * s) ≠ 0) :
    HasDerivAt (typeIa lam c) (c ^ 2 / (lam * Real.cos (c * s) ^ 2)) s := by
  have heq : typeIa lam c = fun t ↦ (c / lam) * (Real.sin (c * t) / Real.cos (c * t)) := by
    funext t; simp [typeIa_apply, Real.tan_eq_sin_div_cos]
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
  refine ((((Real.hasDerivAt_sin (c * s)).comp s hlin).div
    ((Real.hasDerivAt_cos (c * s)).comp s hlin) hcos).const_mul (c / lam)).congr_deriv ?_
  have hpyth := Real.cos_sq_add_sin_sq (c * s)
  simp only [Function.comp_apply]
  field_simp [hlam, hcos]; linear_combination c ^ 2 * hpyth

private lemma hasDerivAt_typeIr {lam c s : ℝ} (hlam : lam ≠ 0) (hcos : Real.cos (c * s) ≠ 0) :
    HasDerivAt (typeIr lam c) (c ^ 2 * Real.sin (c * s) / (lam * Real.cos (c * s) ^ 2)) s := by
  rw [typeIr_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
  refine ((hasDerivAt_const s c).div
    (((Real.hasDerivAt_cos (c * s)).comp s hlin).const_mul lam)
    (mul_ne_zero hlam hcos)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp [hlam, hcos]; ring

private lemma deriv_deriv_typeIa {lam c s : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hs : s ∈ typeIDomain c) :
    deriv (deriv (typeIa lam c)) s =
      2 * c ^ 3 * Real.sin (c * s) / (lam * Real.cos (c * s) ^ 3) := by
  have hev : deriv (typeIa lam c) =ᶠ[𝓝 s] fun t ↦ c ^ 2 / (lam * Real.cos (c * t) ^ 2) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
      (hasDerivAt_typeIa hlam.ne' (cos_mul_pos_of_mem_typeIDomain hc ht).ne').deriv
  have hcos : Real.cos (c * s) ≠ 0 := (cos_mul_pos_of_mem_typeIDomain hc hs).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
  have hden := (((Real.hasDerivAt_cos (c * s)).comp s hlin).pow 2).const_mul lam
  have hd : HasDerivAt (fun t ↦ c ^ 2 / (lam * Real.cos (c * t) ^ 2))
      (2 * c ^ 3 * Real.sin (c * s) / (lam * Real.cos (c * s) ^ 3)) s := by
    refine ((hasDerivAt_const s (c ^ 2)).div hden
      (mul_ne_zero hlam.ne' (pow_ne_zero 2 hcos))).congr_deriv ?_
    simp only [Function.comp_apply, Pi.pow_apply]
    field_simp [hlam.ne', hcos]; ring
  rw [hev.deriv_eq, hd.deriv]

private lemma deriv_deriv_typeIr {lam c s : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hs : s ∈ typeIDomain c) :
    deriv (deriv (typeIr lam c)) s =
      c ^ 3 * (1 + Real.sin (c * s) ^ 2) / (lam * Real.cos (c * s) ^ 3) := by
  have hev : deriv (typeIr lam c) =ᶠ[𝓝 s]
      fun t ↦ c ^ 2 * Real.sin (c * t) / (lam * Real.cos (c * t) ^ 2) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
      (hasDerivAt_typeIr hlam.ne' (cos_mul_pos_of_mem_typeIDomain hc ht).ne').deriv
  have hcos : Real.cos (c * s) ≠ 0 := (cos_mul_pos_of_mem_typeIDomain hc hs).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c s := by simpa using (hasDerivAt_id s).const_mul c
  have hnum := ((Real.hasDerivAt_sin (c * s)).comp s hlin).const_mul (c ^ 2)
  have hden := (((Real.hasDerivAt_cos (c * s)).comp s hlin).pow 2).const_mul lam
  have hd : HasDerivAt (fun t ↦ c ^ 2 * Real.sin (c * t) / (lam * Real.cos (c * t) ^ 2))
      (c ^ 3 * (1 + Real.sin (c * s) ^ 2) / (lam * Real.cos (c * s) ^ 3)) s := by
    refine (hnum.div hden (mul_ne_zero hlam.ne' (pow_ne_zero 2 hcos))).congr_deriv ?_
    have hpyth := Real.cos_sq_add_sin_sq (c * s)
    simp only [Function.comp_apply, Pi.pow_apply]
    field_simp [hlam.ne', hcos]; linear_combination Real.cos (c * s) * hpyth
  rw [hev.deriv_eq, hd.deriv]

/-- **Exact stationarity (`Λ = 0`) of the Type I foliation `typeIFoliation`.** -/
theorem isDirichletCAMC_typeIFoliation (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    (typeIFoliation lam c hlam hc).IsDirichletCAMC 0 := by
  rw [CyclicFoliation.isDirichletCAMC_iff]
  have hq_eq : ∀ s ∈ typeIDomain c, ∀ θ : ℝ,
      deriv (typeIr lam c) s + deriv (typeIa lam c) s * Real.cos θ +
        deriv (fun _ : ℝ ↦ (0 : ℝ)) s * Real.sin θ =
        c ^ 2 / (lam * Real.cos (c * s) ^ 2) * (Real.sin (c * s) + Real.cos θ) := by
    intro s hs θ
    have hcos := (cos_mul_pos_of_mem_typeIDomain hc hs).ne'
    rw [(hasDerivAt_typeIr hlam.ne' hcos).deriv, (hasDerivAt_typeIa hlam.ne' hcos).deriv,
      deriv_const]; ring
  refine ⟨fun s hs ↦ ?_, fun s hs θ hν ↦ ?_⟩
  · rw [typeIFoliation_domain] at hs
    have hcos_pos := cos_mul_pos_of_mem_typeIDomain hc hs
    have ha_d := (hasDerivAt_typeIa (lam := lam) hlam.ne' hcos_pos.ne').differentiableAt
    have hr_d := (hasDerivAt_typeIr (lam := lam) hlam.ne' hcos_pos.ne').differentiableAt
    have hr_pos := typeIr_pos hlam hc hs
    have hnc_ne := normalCross_horizCircleParam_ne_zero ha_d (differentiableAt_const 0) hr_d
      hr_pos.ne' 0
    have hsin_gt : -1 < Real.sin (c * s) := by
      have hsq : Real.sin (c * s) ^ 2 < 1 := by
        nlinarith [Real.cos_sq_add_sin_sq (c * s), hcos_pos]
      nlinarith [sq_nonneg (Real.sin (c * s) + 1)]
    refine ⟨0, ?_⟩
    rw [typeIFoliation_param, typeIParam_def, unitNormal_def, PiLp.smul_apply, smul_eq_mul]
    refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hnc_ne)) ?_
    rw [normalCross_horizCircleParam ha_d (differentiableAt_const 0) hr_d 0]
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
    rw [hq_eq s hs 0, Real.cos_zero]
    exact mul_ne_zero hr_pos.ne' (mul_ne_zero
      (div_ne_zero (pow_ne_zero 2 hc.ne') (mul_ne_zero hlam.ne' (pow_ne_zero 2 hcos_pos.ne')))
      (by linarith))
  · rw [typeIFoliation_domain] at hs
    rw [typeIFoliation_param, typeIParam_def] at hν ⊢
    have hcos := (cos_mul_pos_of_mem_typeIDomain hc hs).ne'
    have ha2 : ContDiffAt ℝ 2 (typeIa lam c) s :=
      ((contDiffOn_typeIa lam c hc).contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
    have hb2 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) s := contDiffAt_const
    have hr2 : ContDiffAt ℝ 2 (typeIr lam c) s :=
      ((contDiffOn_typeIr lam c hlam hc).contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)
    have hq_ne : deriv (typeIr lam c) s + deriv (typeIa lam c) s * Real.cos θ +
        deriv (fun _ : ℝ ↦ (0 : ℝ)) s * Real.sin θ ≠ 0 := by
      intro hq0; apply hν
      rw [unitNormal_def, PiLp.smul_apply, smul_eq_mul,
        normalCross_horizCircleParam (ha2.differentiableAt (by norm_num))
          (hb2.differentiableAt (by norm_num)) (hr2.differentiableAt (by norm_num)) θ]
      simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
      rw [hq0, mul_zero, mul_zero]
    refine (horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff ha2 hb2 hr2
      (typeIr_pos hlam hc hs) hq_ne).mpr ?_
    rw [hq_eq s hs θ, (hasDerivAt_typeIa hlam.ne' hcos).deriv,
      deriv_const, deriv_deriv_typeIa hlam hc hs, deriv_deriv_typeIr hlam hc hs,
      show deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) s = 0 from by
        rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from funext fun t ↦ deriv_const t 0,
          deriv_const],
      typeIr_apply]
    have hpyth := Real.cos_sq_add_sin_sq θ
    field_simp [hlam.ne', hcos]
    linear_combination -2 * c ^ 4 * lam ^ 2 * Real.cos (c * s) ^ 3 * hpyth

/-! ### 2. Periodic Extended Surface `Σ̃_{λ,c}` and Implicit Equation -/

/-- The periodically extended Type I stationary surface `Σ̃_{λ,c}`, obtained by vertical
translations `(x, y, z) ↦ (x, y, z + kπ / c)` (`k : ℤ`) of `Σ_{λ,c}` together with the horizontal
straight lines `L_k = {x = 0, z = (2k + 1)π / (2c)}`. -/
def typeIExtendedSurface (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) : Set ℝ³ :=
  (⋃ k : ℤ, (fun x : ℝ³ ↦ x + (k * Real.pi / c) • EuclideanSpace.single 2 1) ''
      typeISurface lam c hlam hc) ∪
    ⋃ k : ℤ, {x : ℝ³ | x 0 = 0 ∧ x 2 = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)}

/-- Defining formula for `typeIExtendedSurface`. -/
theorem typeIExtendedSurface_def (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeIExtendedSurface lam c hlam hc =
      (⋃ k : ℤ, (fun x : ℝ³ ↦ x + (k * Real.pi / c) • EuclideanSpace.single 2 1) ''
          typeISurface lam c hlam hc) ∪
        ⋃ k : ℤ, {x : ℝ³ | x 0 = 0 ∧ x 2 = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)} := by rfl

/-- `typeISurface lam c hlam hc` is contained in `typeIExtendedSurface lam c hlam hc`. -/
theorem typeISurface_subset_typeIExtendedSurface (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeISurface lam c hlam hc ⊆ typeIExtendedSurface lam c hlam hc := fun x hx ↦
  Or.inl (Set.mem_iUnion.mpr ⟨0, x, hx, by simp⟩)

/-- Implicit trigonometric-algebraic equation satisfied on `typeISurface lam c hlam hc`. -/
theorem typeISurface_implicit_eq {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {x : ℝ³}
    (hx : x ∈ typeISurface lam c hlam hc) :
    2 * (c / lam) * x 0 * Real.sin (c * x 2) =
      (x 0 ^ 2 + x 1 ^ 2 - (c / lam) ^ 2) * Real.cos (c * x 2) := by
  rw [mem_typeISurface_iff hlam hc] at hx
  rcases hx with ⟨s, hs, θ, rfl⟩
  have hcos := (cos_mul_pos_of_mem_typeIDomain hc hs).ne'
  simp only [typeIParam_apply_zero, typeIParam_apply_one, typeIParam_apply_two, typeIa_apply,
    typeIr_apply, Real.tan_eq_sin_div_cos, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_sq_add_sin_sq (c * s)
  field_simp [hlam.ne', hcos]
  linear_combination h2 - h1

private lemma sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    Real.sin (x + k * Real.pi) = (-1 : ℝ) ^ k * Real.sin x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) * Real.pi = (x + n * Real.pi) + Real.pi by ring,
      Real.sin_add_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  | pred n ih =>
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) * Real.pi = (x + -(n : ℝ) * Real.pi) - Real.pi by ring,
      Real.sin_sub_pi, ih, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

private lemma cos_add_int_mul_pi (x : ℝ) (k : ℤ) :
    Real.cos (x + k * Real.pi) = (-1 : ℝ) ^ k * Real.cos x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) * Real.pi = (x + n * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  | pred n ih =>
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) * Real.pi = (x + -(n : ℝ) * Real.pi) - Real.pi by ring,
      Real.cos_sub_pi, ih, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

private lemma exists_angle_of_sq_add_sq {u v r : ℝ} (hr : 0 < r) (huv : u ^ 2 + v ^ 2 = r ^ 2) :
    ∃ θ : ℝ, r * Real.cos θ = u ∧ r * Real.sin θ = v := by
  have h1 : -1 ≤ u / r ∧ u / r ≤ 1 := abs_le.mp <| by
    rw [abs_div, abs_of_pos hr, div_le_one hr, ← sq_le_sq₀ (abs_nonneg u) hr.le, sq_abs]
    nlinarith [sq_nonneg v]
  have hsin_sq : Real.sin (Real.arccos (u / r)) ^ 2 = (v / r) ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith [h1.1, h1.2])]
    field_simp [hr.ne']; linarith
  have hsin_nn : 0 ≤ Real.sin (Real.arccos (u / r)) := by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  by_cases hv : 0 ≤ v
  · exact ⟨Real.arccos (u / r), by rw [Real.cos_arccos h1.1 h1.2]; field_simp [hr.ne'],
      by rw [(sq_eq_sq₀ hsin_nn (div_nonneg hv hr.le)).mp hsin_sq]; field_simp [hr.ne']⟩
  · push Not at hv
    have hsr : Real.sin (Real.arccos (u / r)) = -(v / r) :=
      (sq_eq_sq₀ hsin_nn (by nlinarith [div_neg_of_neg_of_pos hv hr])).mp (by linarith)
    exact ⟨-Real.arccos (u / r),
      by rw [Real.cos_neg, Real.cos_arccos h1.1 h1.2]; field_simp [hr.ne'],
      by rw [Real.sin_neg, hsr]; field_simp [hr.ne']⟩

/-- **Exact implicit equation characterization of `typeIExtendedSurface`.** A point `x ∈ ℝ³` belongs
to `Σ̃_{λ,c}` if and only if `2 (c/lam) x₀ sin(c x₂) = (x₀² + x₁² - (c/lam)²) cos(c x₂)`. -/
theorem mem_typeIExtendedSurface_iff_implicit_eq {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (x : ℝ³) :
    x ∈ typeIExtendedSurface lam c hlam hc ↔
      2 * (c / lam) * x 0 * Real.sin (c * x 2) =
        (x 0 ^ 2 + x 1 ^ 2 - (c / lam) ^ 2) * Real.cos (c * x 2) := by
  constructor
  · intro hx
    rw [typeIExtendedSurface_def] at hx
    rcases hx with htr | hlin
    · rcases Set.mem_iUnion.mp htr with ⟨k, y, hy, rfl⟩
      have himp := typeISurface_implicit_eq hlam hc hy
      have hc0 : (y + (k * Real.pi / c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = y 0 := by
        simp
      have hc1 : (y + (k * Real.pi / c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = y 1 := by
        simp
      have hc2 : c * (y + (k * Real.pi / c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 =
          c * y 2 + k * Real.pi := by simp; field_simp [hc.ne']
      rw [hc0, hc1, hc2, sin_add_int_mul_pi, cos_add_int_mul_pi]
      linear_combination (-1 : ℝ) ^ k * himp
    · rcases Set.mem_iUnion.mp hlin with ⟨k, hx0, hx2⟩
      have hcos0 : Real.cos (c * x 2) = 0 := by
        rw [show c * x 2 = (2 * (k : ℝ) + 1) * Real.pi / 2 by
          rw [hx2]; push_cast; field_simp [hc.ne'], Real.cos_eq_zero_iff]
        exact ⟨k, by ring⟩
      rw [hx0, hcos0]; ring
  · intro himp
    rw [typeIExtendedSurface_def]
    by_cases hcos : Real.cos (c * x 2) = 0
    · right
      rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
      have hx2 : x 2 = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c) := by
        have h1 : c * x 2 = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 := by rw [hk]; push_cast; ring
        field_simp [hc.ne']; linarith
      have hsin_ne : Real.sin (c * x 2) ≠ 0 := fun hs0 ↦ by
        have h1 := Real.cos_sq_add_sin_sq (c * x 2); rw [hcos, hs0] at h1; norm_num at h1
      rw [hcos, mul_zero] at himp
      have hx0 : x 0 = 0 := (mul_eq_zero.mp (show (2 * (c / lam) * Real.sin (c * x 2)) * x 0 = 0
        by linarith)).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero (div_pos hc hlam).ne')
          hsin_ne)
      exact Set.mem_iUnion.mpr ⟨k, hx0, hx2⟩
    · left
      let k : ℤ := round (c * x 2 / Real.pi)
      let s : ℝ := x 2 - k * Real.pi / c
      have habs_lt : |c * x 2 / Real.pi - k| < 1 / 2 := by
        refine lt_of_le_of_ne (abs_sub_round _) fun heq ↦ hcos ?_
        rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
        · have := congrArg (· * Real.pi) hpos
          rw [show c * x 2 = (2 * (k : ℝ) + 1) * Real.pi / 2 by
            field_simp [Real.pi_ne_zero] at this; linarith, Real.cos_eq_zero_iff]
          exact ⟨k, by ring⟩
        · have := congrArg (· * Real.pi) hneg
          rw [show c * x 2 = (2 * ((k - 1 : ℤ) : ℝ) + 1) * Real.pi / 2 by
            push_cast; field_simp [Real.pi_ne_zero] at this; linarith, Real.cos_eq_zero_iff]
          exact ⟨k - 1, by push_cast; ring⟩
      have hcs_abs : |c * s| < Real.pi / 2 := by
        rw [show c * s = (c * x 2 / Real.pi - k) * Real.pi by
          dsimp [s]; field_simp [hc.ne', Real.pi_ne_zero], abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hs_mem : s ∈ typeIDomain c := by
        rw [mem_typeIDomain_iff]; rcases abs_lt.mp hcs_abs with ⟨hl, hr⟩
        exact ⟨by rw [neg_lt, lt_div_iff₀ (by positivity : 0 < 2 * c)]; linarith,
          by rw [lt_div_iff₀ (by positivity : 0 < 2 * c)]; linarith⟩
      rw [show c * x 2 = c * s + k * Real.pi by dsimp [s]; field_simp [hc.ne']; ring,
        sin_add_int_mul_pi, cos_add_int_mul_pi] at himp
      have himp_s : 2 * (c / lam) * x 0 * Real.sin (c * s) =
          (x 0 ^ 2 + x 1 ^ 2 - (c / lam) ^ 2) * Real.cos (c * s) :=
        sub_eq_zero.mp ((mul_eq_zero.mp (show (-1 : ℝ) ^ k * (2 * (c / lam) * x 0 *
          Real.sin (c * s) - (x 0 ^ 2 + x 1 ^ 2 - (c / lam) ^ 2) * Real.cos (c * s)) = 0 by
            linear_combination himp)).resolve_left (zpow_ne_zero k (by norm_num)))
      have hcos_s := (cos_mul_pos_of_mem_typeIDomain hc hs_mem).ne'
      have hcirc : (x 0 - typeIa lam c s) ^ 2 + x 1 ^ 2 = typeIr lam c s ^ 2 := by
        simp only [typeIa_apply, typeIr_apply, Real.tan_eq_sin_div_cos]
        have hpyth := Real.cos_sq_add_sin_sq (c * s)
        field_simp [hlam.ne', hcos_s] at himp_s ⊢
        linear_combination -Real.cos (c * s) * himp_s + c ^ 2 * hpyth
      rcases exists_angle_of_sq_add_sq (typeIr_pos hlam hc hs_mem) hcirc with ⟨θ, hθ0, hθ1⟩
      rw [typeIa_apply, typeIr_apply] at hθ0
      rw [typeIr_apply] at hθ1
      refine Set.mem_iUnion.mpr ⟨k, typeIParam lam c (toLp 2 ![s, θ]),
        (mem_typeISurface_iff hlam hc).mpr ⟨s, hs_mem, θ, rfl⟩, ?_⟩
      ext j; fin_cases j
      · simp; linarith
      · simp [hθ1]
      · simp [s]

/-- `typeIExtendedSurface lam c hlam hc` is closed in `ℝ³`. -/
theorem isClosed_typeIExtendedSurface (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    IsClosed (typeIExtendedSurface lam c hlam hc) := by
  rw [show typeIExtendedSurface lam c hlam hc =
      {x : ℝ³ | 2 * (c / lam) * x 0 * Real.sin (c * x 2) =
        (x 0 ^ 2 + x 1 ^ 2 - (c / lam) ^ 2) * Real.cos (c * x 2)} from
    Set.ext (mem_typeIExtendedSurface_iff_implicit_eq hlam hc)]
  have hp0 : Continuous fun x : ℝ³ ↦ x 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hp1 : Continuous fun x : ℝ³ ↦ x 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous
  have hp2 : Continuous fun x : ℝ³ ↦ x 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact isClosed_eq
    ((continuous_const.mul hp0).mul (Real.continuous_sin.comp (continuous_const.mul hp2)))
    ((((hp0.pow 2).add (hp1.pow 2)).sub continuous_const).mul
      (Real.continuous_cos.comp (continuous_const.mul hp2)))

/-! ### 3. Theorem `\ref{t5}`, Items (1)–(4): Slab, Symmetries, Overlaps, Boundary Lines -/

/-- **Theorem `\ref{t5}` (1) — Slab containment.** `Σ_{λ,c}` lies in the open horizontal slab
`-(π / (2c)) < z < π / (2c)`. -/
theorem typeI_mem_slab (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    typeISurface lam c hlam hc ⊆
      {x : ℝ³ | -(Real.pi / (2 * c)) < x 2 ∧ x 2 < Real.pi / (2 * c)} := by
  intro x hx; rw [mem_typeISurface_iff hlam hc] at hx
  rcases hx with ⟨s, hs, θ, rfl⟩; simpa using hs

/-- Reflection across the plane `y = 0` acts on `typeIParam` via `(s, θ) ↦ (s, -θ)`. -/
theorem typeIParam_symm_plane_y (lam c s θ : ℝ) :
    (toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0, -(typeIParam lam c (toLp 2 ![s, θ]) 1),
        typeIParam lam c (toLp 2 ![s, θ]) 2] : ℝ³) =
      typeIParam lam c (toLp 2 ![s, -θ]) := by
  ext k; fin_cases k <;> simp

/-- **Theorem `\ref{t5}` (2a) — Reflection symmetry about `y = 0`.** -/
theorem typeI_symm_plane_y (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) {x : ℝ³}
    (hx : x ∈ typeISurface lam c hlam hc) :
    (toLp 2 ![x 0, -x 1, x 2] : ℝ³) ∈ typeISurface lam c hlam hc := by
  rw [mem_typeISurface_iff hlam hc] at hx ⊢
  rcases hx with ⟨s, hs, θ, rfl⟩
  exact ⟨s, hs, -θ, (typeIParam_symm_plane_y lam c s θ).symm⟩

/-- Explicit coordinate formula for the `180°` rotation around the `y`-axis. -/
theorem rotateAroundAxis_yAxis_pi (x : ℝ³) :
    rotateAroundAxis 0 (EuclideanSpace.single 1 1) Real.pi x = toLp 2 ![-x 0, x 1, -x 2] := by
  ext k; fin_cases k <;>
    simp [rotateAroundAxis_def, EuclideanSpace.inner_single_right, cross_apply]

/-- The `180°` rotation `R(x, y, z) = (-x, y, -z)` around the `y`-axis satisfies
`R (X(s, θ)) = X(-s, π - θ)`. -/
theorem typeIParam_rotY (lam c s θ : ℝ) :
    rotateAroundAxis 0 (EuclideanSpace.single 1 1) Real.pi (typeIParam lam c (toLp 2 ![s, θ])) =
      typeIParam lam c (toLp 2 ![-s, Real.pi - θ]) := by
  rw [rotateAroundAxis_yAxis_pi]
  ext k; fin_cases k
  · simp; ring
  · simp
  · simp

/-- **Theorem `\ref{t5}` (2b) — `180°` rotational symmetry about the `y`-axis.** -/
theorem typeI_symm_rotY (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) {x : ℝ³}
    (hx : x ∈ typeISurface lam c hlam hc) :
    rotateAroundAxis 0 (EuclideanSpace.single 1 1) Real.pi x ∈ typeISurface lam c hlam hc := by
  rw [mem_typeISurface_iff hlam hc] at hx ⊢
  rcases hx with ⟨s, hs, θ, rfl⟩
  exact ⟨-s, by rw [mem_typeIDomain_iff] at hs ⊢; exact ⟨by linarith, by linarith⟩,
    Real.pi - θ, (typeIParam_rotY lam c s θ).symm⟩

/-- **Theorem `\ref{t5}` (3a) — Strict overlap inequality.** For any two circle heights
`s₁, s₂ ∈ (-π / (2c), π / (2c))`, `|a(s₁) - a(s₂)| < r(s₁) + r(s₂)`. -/
theorem typeI_circles_overlap {lam c s₁ s₂ : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hs₁ : s₁ ∈ typeIDomain c) (hs₂ : s₂ ∈ typeIDomain c) :
    |typeIa lam c s₁ - typeIa lam c s₂| < typeIr lam c s₁ + typeIr lam c s₂ := by
  have hc₁ := cos_mul_pos_of_mem_typeIDomain hc hs₁
  have hc₂ := cos_mul_pos_of_mem_typeIDomain hc hs₂
  have hsin₁ : |Real.sin (c * s₁)| < 1 := by
    have hsq : Real.sin (c * s₁) ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq (c * s₁), hc₁]
    nlinarith [sq_abs (Real.sin (c * s₁)), abs_nonneg (Real.sin (c * s₁))]
  have hsin₂ : |Real.sin (c * s₂)| < 1 := by
    have hsq : Real.sin (c * s₂) ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq (c * s₂), hc₂]
    nlinarith [sq_abs (Real.sin (c * s₂)), abs_nonneg (Real.sin (c * s₂))]
  have hdiff : typeIa lam c s₁ - typeIa lam c s₂ =
      (c / lam) * ((Real.sin (c * s₁) * Real.cos (c * s₂) -
        Real.cos (c * s₁) * Real.sin (c * s₂)) / (Real.cos (c * s₁) * Real.cos (c * s₂))) := by
    simp only [typeIa_apply, Real.tan_eq_sin_div_cos]; field_simp [hlam.ne', hc₁.ne', hc₂.ne']
  have hsum : typeIr lam c s₁ + typeIr lam c s₂ =
      (c / lam) * ((Real.cos (c * s₂) + Real.cos (c * s₁)) /
        (Real.cos (c * s₁) * Real.cos (c * s₂))) := by
    simp only [typeIr_apply]; field_simp [hlam.ne', hc₁.ne', hc₂.ne']
  rw [hdiff, hsum, abs_mul, abs_of_pos (div_pos hc hlam), abs_div, abs_of_pos (mul_pos hc₁ hc₂)]
  refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ (mul_pos hc₁ hc₂)) (div_pos hc hlam)
  calc |Real.sin (c * s₁) * Real.cos (c * s₂) - Real.cos (c * s₁) * Real.sin (c * s₂)|
      ≤ |Real.sin (c * s₁) * Real.cos (c * s₂)| + |Real.cos (c * s₁) * Real.sin (c * s₂)| :=
        abs_sub _ _
    _ = |Real.sin (c * s₁)| * Real.cos (c * s₂) + Real.cos (c * s₁) * |Real.sin (c * s₂)| := by
        rw [abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hc₂]
    _ < Real.cos (c * s₂) + Real.cos (c * s₁) := by nlinarith

/-- **Theorem `\ref{t5}` (3b) — Pairwise intersection of projected foliation circles.** For any
`s₁, s₂ ∈ (-π / (2c), π / (2c))`, the orthogonal projections onto the `xy`-plane of the `s₁`- and
`s₂`-circles of `Σ_{λ,c}` share a common point. -/
theorem typeI_projected_circles_intersect {lam c s₁ s₂ : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hs₁ : s₁ ∈ typeIDomain c) (hs₂ : s₂ ∈ typeIDomain c) :
    ∃ θ₁ θ₂ : ℝ,
      typeIParam lam c (toLp 2 ![s₁, θ₁]) 0 = typeIParam lam c (toLp 2 ![s₂, θ₂]) 0 ∧
        typeIParam lam c (toLp 2 ![s₁, θ₁]) 1 = typeIParam lam c (toLp 2 ![s₂, θ₂]) 1 := by
  by_cases hs : s₁ = s₂
  · subst hs; exact ⟨0, 0, rfl, rfl⟩
  · have hc₁ := cos_mul_pos_of_mem_typeIDomain hc hs₁
    have hc₂ := cos_mul_pos_of_mem_typeIDomain hc hs₂
    set a₁ := typeIa lam c s₁; set a₂ := typeIa lam c s₂
    set r₁ := typeIr lam c s₁; set r₂ := typeIr lam c s₂
    have ha_ne : a₂ - a₁ ≠ 0 := fun h0 ↦ by
      have htan : Real.tan (c * s₁) = Real.tan (c * s₂) := by
        have h1 : (c / lam) * (Real.tan (c * s₂) - Real.tan (c * s₁)) = 0 := by
          dsimp [a₁, a₂, typeIa] at h0; linarith
        linarith [(mul_eq_zero.mp h1).resolve_left (div_pos hc hlam).ne']
      exact hs (mul_left_cancel₀ hc.ne' (Real.strictMonoOn_tan.injOn
        (mul_mem_Ioo_pi_div_two hc hs₁) (mul_mem_Ioo_pi_div_two hc hs₂) htan))
    have hlt_sum : |a₁ - a₂| < r₁ + r₂ := typeI_circles_overlap hlam hc hs₁ hs₂
    have hge_diff : (r₁ - r₂) ^ 2 ≤ (a₁ - a₂) ^ 2 := by
      have hid : (a₁ - a₂) ^ 2 - (r₁ - r₂) ^ 2 =
          2 * (c / lam) ^ 2 * (1 - Real.cos (c * s₁ - c * s₂)) /
            (Real.cos (c * s₁) * Real.cos (c * s₂)) := by
        dsimp [a₁, a₂, r₁, r₂, typeIa, typeIr]
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.cos_sub]
        have h1 := Real.cos_sq_add_sin_sq (c * s₁); have h2 := Real.cos_sq_add_sin_sq (c * s₂)
        field_simp [hlam.ne', hc₁.ne', hc₂.ne']
        linear_combination Real.cos (c * s₂) ^ 2 * h1 + Real.cos (c * s₁) ^ 2 * h2
      have hnn : 0 ≤ (a₁ - a₂) ^ 2 - (r₁ - r₂) ^ 2 := by
        rw [hid]; exact div_nonneg (mul_nonneg (by positivity)
          (sub_nonneg.mpr (Real.cos_le_one _))) (mul_pos hc₁ hc₂).le
      linarith
    let x₀ : ℝ := (a₁ + a₂) / 2 - (r₂ ^ 2 - r₁ ^ 2) / (2 * (a₂ - a₁))
    have hrad_nn : 0 ≤ r₁ ^ 2 - (x₀ - a₁) ^ 2 := by
      have hfac : 4 * (a₂ - a₁) ^ 2 * (r₁ ^ 2 - (x₀ - a₁) ^ 2) =
          ((r₁ + r₂) ^ 2 - (a₁ - a₂) ^ 2) * ((a₁ - a₂) ^ 2 - (r₁ - r₂) ^ 2) := by
        dsimp [x₀]; field_simp [ha_ne]; ring
      have hf1 : 0 ≤ (r₁ + r₂) ^ 2 - (a₁ - a₂) ^ 2 := by
        have hsq : (a₁ - a₂) ^ 2 < (r₁ + r₂) ^ 2 := by
          rw [← sq_abs (a₁ - a₂)]; exact sq_lt_sq' (by linarith [abs_nonneg (a₁ - a₂)]) hlt_sum
        linarith
      exact nonneg_of_mul_nonneg_right (by rw [hfac]; exact mul_nonneg hf1 (by linarith))
        (by positivity)
    let y₀ : ℝ := Real.sqrt (r₁ ^ 2 - (x₀ - a₁) ^ 2)
    have hcirc₁ : (x₀ - a₁) ^ 2 + y₀ ^ 2 = r₁ ^ 2 := by dsimp [y₀]; rw [Real.sq_sqrt hrad_nn]; ring
    have hcirc₂ : (x₀ - a₂) ^ 2 + y₀ ^ 2 = r₂ ^ 2 := by
      have : (x₀ - a₂) ^ 2 - (x₀ - a₁) ^ 2 = r₂ ^ 2 - r₁ ^ 2 := by
        dsimp [x₀]; field_simp [ha_ne]; ring
      linarith
    rcases exists_angle_of_sq_add_sq (typeIr_pos hlam hc hs₁) hcirc₁ with ⟨θ₁, hθ₁0, hθ₁1⟩
    rcases exists_angle_of_sq_add_sq (typeIr_pos hlam hc hs₂) hcirc₂ with ⟨θ₂, hθ₂0, hθ₂1⟩
    refine ⟨θ₁, θ₂, ?_, ?_⟩
    · simp only [typeIParam_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      change a₁ + r₁ * Real.cos θ₁ = a₂ + r₂ * Real.cos θ₂; linarith
    · simp only [typeIParam_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      change r₁ * Real.sin θ₁ = r₂ * Real.sin θ₂; linarith

private lemma tendsto_typeIr_atTop_top {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    Tendsto (typeIr lam c) (𝓝[<] (Real.pi / (2 * c))) atTop := by
  have hcos_t : Tendsto (fun s ↦ lam * Real.cos (c * s)) (𝓝[<] (Real.pi / (2 * c))) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun s : ℝ ↦ lam * Real.cos (c * s)) :=
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      have hval : lam * Real.cos (c * (Real.pi / (2 * c))) = 0 := by
        rw [show c * (Real.pi / (2 * c)) = Real.pi / 2 by field_simp [hc.ne'],
          Real.cos_pi_div_two, mul_zero]
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hdom : typeIDomain c ∈ 𝓝[<] (Real.pi / (2 * c)) :=
        Ioo_mem_nhdsLT (neg_lt_self (by positivity))
      filter_upwards [hdom] with s hs
      exact mul_pos hlam (cos_mul_pos_of_mem_typeIDomain hc hs)
  simpa [typeIr_def, div_eq_mul_inv] using
    Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hcos_t)

/-- **Exact boundary limit from the paper (`\ref{t5}` (4)).** As `s → (π / (2c))⁻`,
`X(s, π - y / r(s)) → (0, y, π / (2c))` for every `y : ℝ`. -/
theorem tendsto_typeIParam_top_line {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (y : ℝ) :
    Tendsto (fun s ↦ typeIParam lam c (toLp 2 ![s, Real.pi - y / typeIr lam c s]))
      (𝓝[<] (Real.pi / (2 * c))) (𝓝 (toLp 2 ![0, y, Real.pi / (2 * c)])) := by
  have hr_top := tendsto_typeIr_atTop_top hlam hc
  have hdom : typeIDomain c ∈ 𝓝[<] (Real.pi / (2 * c)) :=
    Ioo_mem_nhdsLT (neg_lt_self (by positivity))
  have hcoord0 : Tendsto (fun s ↦ typeIParam lam c (toLp 2 ![s, Real.pi - y / typeIr lam c s]) 0)
      (𝓝[<] (Real.pi / (2 * c))) (𝓝 0) := by
    have ht1 : Tendsto (fun s ↦ -(c / lam) * Real.cos (c * s) / (1 + Real.sin (c * s)))
        (𝓝[<] (Real.pi / (2 * c))) (𝓝 0) := by
      have harg : c * (Real.pi / (2 * c)) = Real.pi / 2 := by field_simp [hc.ne']
      have hcont : ContinuousAt (fun s ↦ -(c / lam) * Real.cos (c * s) / (1 + Real.sin (c * s)))
          (Real.pi / (2 * c)) := ContinuousAt.div
        (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul continuousAt_id)))
        (continuousAt_const.add (Real.continuous_sin.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))) (by rw [harg, Real.sin_pi_div_two]; norm_num)
      have hval : -(c / lam) * Real.cos (c * (Real.pi / (2 * c))) /
          (1 + Real.sin (c * (Real.pi / (2 * c)))) = 0 := by
        rw [harg, Real.cos_pi_div_two, mul_zero, zero_div]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun s ↦ typeIr lam c s * (1 - Real.cos (y / typeIr lam c s)))
        (𝓝[<] (Real.pi / (2 * c))) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := y ^ 2)).div_atTop
          (Filter.Tendsto.const_mul_atTop two_pos hr_top)) ?_ ?_
      · filter_upwards [hdom] with s hs
        exact mul_nonneg (typeIr_pos hlam hc hs).le (sub_nonneg.mpr (Real.cos_le_one _))
      · filter_upwards [hdom] with s hs
        have hrp := typeIr_pos hlam hc hs
        have hhalf : 1 - Real.cos (y / typeIr lam c s) =
            2 * Real.sin (y / (2 * typeIr lam c s)) ^ 2 := by
          have h2 := Real.cos_two_mul (y / (2 * typeIr lam c s))
          rw [show 2 * (y / (2 * typeIr lam c s)) = y / typeIr lam c s by
            field_simp [hrp.ne']] at h2
          linarith [Real.cos_sq_add_sin_sq (y / (2 * typeIr lam c s))]
        have hsin_sq :
            Real.sin (y / (2 * typeIr lam c s)) ^ 2 ≤ (y / (2 * typeIr lam c s)) ^ 2 := by
          rw [← sq_abs (Real.sin _), ← sq_abs (y / (2 * typeIr lam c s))]
          exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        rw [hhalf]
        calc typeIr lam c s * (2 * Real.sin (y / (2 * typeIr lam c s)) ^ 2)
            ≤ typeIr lam c s * (2 * (y / (2 * typeIr lam c s)) ^ 2) := by nlinarith
          _ = y ^ 2 / (2 * typeIr lam c s) := by field_simp [hrp.ne']
    have hev : (fun s ↦ typeIParam lam c (toLp 2 ![s, Real.pi - y / typeIr lam c s]) 0) =ᶠ[
        𝓝[<] (Real.pi / (2 * c))]
        fun s ↦ -(c / lam) * Real.cos (c * s) / (1 + Real.sin (c * s)) +
          typeIr lam c s * (1 - Real.cos (y / typeIr lam c s)) := by
      filter_upwards [hdom] with s hs
      have hcos := cos_mul_pos_of_mem_typeIDomain hc hs
      have h1s : 1 + Real.sin (c * s) ≠ 0 := by
        have hsq : Real.sin (c * s) ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq (c * s), hcos]
        nlinarith [sq_nonneg (Real.sin (c * s) + 1)]
      simp only [typeIParam_apply_zero, typeIa_apply, typeIr_apply, Real.tan_eq_sin_div_cos,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_sub]
      have hpyth := Real.cos_sq_add_sin_sq (c * s)
      field_simp [hlam.ne', hcos.ne', h1s]; linear_combination hpyth
    simpa only [add_zero] using (ht1.add ht2).congr' hev.symm
  have hcoord1 : Tendsto (fun s ↦ typeIParam lam c (toLp 2 ![s, Real.pi - y / typeIr lam c s]) 1)
      (𝓝[<] (Real.pi / (2 * c))) (𝓝 y) := by
    by_cases hy : y = 0
    · subst hy
      rw [show (fun s ↦ typeIParam lam c (toLp 2 ![s, Real.pi - 0 / typeIr lam c s]) 1) =
        fun _ ↦ (0 : ℝ) from funext fun s ↦ by simp]
      exact tendsto_const_nhds
    · have hu_nhds : Tendsto (fun s ↦ y / typeIr lam c s) (𝓝[<] (Real.pi / (2 * c))) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hr_top, by
          filter_upwards [hdom] with s hs; exact div_ne_zero hy (typeIr_pos hlam hc hs).ne'⟩
      have hsin_div : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
        have hd := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
        have hslope : slope Real.sin 0 = fun t ↦ Real.sin t / t := by
          funext t; simp [slope_def_field]
        rw [hslope, Real.cos_zero] at hd; exact hd
      have hev : (fun s ↦ typeIParam lam c (toLp 2 ![s, Real.pi - y / typeIr lam c s]) 1) =ᶠ[
          𝓝[<] (Real.pi / (2 * c))]
          fun s ↦ y * (Real.sin (y / typeIr lam c s) / (y / typeIr lam c s)) := by
        filter_upwards [hdom] with s hs
        have hrne := (typeIr_pos hlam hc hs).ne'
        simp only [typeIParam_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_sub]
        field_simp [hy, hrne]
      simpa only [mul_one] using ((hsin_div.comp hu_nhds).const_mul y).congr' hev.symm
  have hcoord2 : Tendsto (fun s ↦ typeIParam lam c (toLp 2 ![s, Real.pi - y / typeIr lam c s]) 2)
      (𝓝[<] (Real.pi / (2 * c))) (𝓝 (Real.pi / (2 * c))) := by
    simp only [typeIParam_apply_two, Matrix.cons_val_zero]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hpi : Tendsto (fun s ↦ ofLp (typeIParam lam c (toLp 2 ![s, Real.pi - y / typeIr lam c s])))
      (𝓝[<] (Real.pi / (2 * c))) (𝓝 (![0, y, Real.pi / (2 * c)] : Fin 3 → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro k; fin_cases k
    · simpa using hcoord0
    · simpa using hcoord1
    · simpa using hcoord2
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp hpi

/-- **Theorem `\ref{t5}` (4a) — Top boundary straight line.** The intersection of the closure of
`Σ_{λ,c}` with `z = π / (2c)` equals the straight line `{x = 0, z = π / (2c)}`. -/
theorem typeI_closure_inter_top (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    closure (typeISurface lam c hlam hc) ∩ {x : ℝ³ | x 2 = Real.pi / (2 * c)} =
      {x : ℝ³ | x 0 = 0 ∧ x 2 = Real.pi / (2 * c)} := by
  ext x; constructor
  · rintro ⟨hx_cl, hx2⟩
    have himp := (mem_typeIExtendedSurface_iff_implicit_eq hlam hc x).mp
      ((isClosed_typeIExtendedSurface lam c hlam hc).closure_subset_iff.mpr
        (typeISurface_subset_typeIExtendedSurface lam c hlam hc) hx_cl)
    rw [show c * x 2 = Real.pi / 2 by rw [hx2]; field_simp [hc.ne'],
      Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero] at himp
    exact ⟨(mul_eq_zero.mp himp).resolve_left (mul_ne_zero two_ne_zero (div_pos hc hlam).ne'), hx2⟩
  · rintro ⟨hx0, hx2⟩
    refine ⟨?_, hx2⟩
    rw [show x = toLp 2 ![0, x 1, Real.pi / (2 * c)] by
      ext k; fin_cases k <;> simp [hx0, hx2]]
    refine mem_closure_of_tendsto (tendsto_typeIParam_top_line hlam hc (x 1)) ?_
    have hdom : typeIDomain c ∈ 𝓝[<] (Real.pi / (2 * c)) :=
      Ioo_mem_nhdsLT (neg_lt_self (by positivity))
    filter_upwards [hdom] with s hs
    exact (mem_typeISurface_iff hlam hc).mpr ⟨s, hs, Real.pi - x 1 / typeIr lam c s, rfl⟩

/-- **Theorem `\ref{t5}` (4b) — Bottom boundary straight line.** The intersection of the closure of
`Σ_{λ,c}` with `z = -(π / (2c))` equals the straight line `{x = 0, z = -(π / (2c))}`. -/
theorem typeI_closure_inter_bot (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    closure (typeISurface lam c hlam hc) ∩ {x : ℝ³ | x 2 = -(Real.pi / (2 * c))} =
      {x : ℝ³ | x 0 = 0 ∧ x 2 = -(Real.pi / (2 * c))} := by
  let R : ℝ³ → ℝ³ := rotateAroundAxis 0 (EuclideanSpace.single 1 1) Real.pi
  have hR_cont : Continuous R := by
    have heq : R = fun x : ℝ³ ↦ (-x 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (-x 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext x; rw [show R x = toLp 2 ![-x 0, x 1, -x 2] from rotateAroundAxis_yAxis_pi x]
      ext k; fin_cases k <;> simp
    rw [heq]
    exact (((EuclideanSpace.proj (0 : Fin 3)).continuous.neg.smul continuous_const).add
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.smul continuous_const)).add
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.neg.smul continuous_const)
  have hR_inv : ∀ x : ℝ³, R (R x) = x := fun x ↦ by
    simp only [R, rotateAroundAxis_yAxis_pi]; ext k; fin_cases k <;> simp
  have hR_cl : ∀ x ∈ closure (typeISurface lam c hlam hc),
      R x ∈ closure (typeISurface lam c hlam hc) := fun x hx ↦
    closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact typeI_symm_rotY lam c hlam hc hy)
      (image_closure_subset_closure_image hR_cont ⟨x, hx, rfl⟩)
  ext x; constructor
  · rintro ⟨hx_cl, hx2⟩
    have hx2' : x 2 = -(Real.pi / (2 * c)) := hx2
    have hRx : R x ∈ closure (typeISurface lam c hlam hc) ∩ {y : ℝ³ | y 2 = Real.pi / (2 * c)} :=
      ⟨hR_cl x hx_cl, by
        change R x 2 = Real.pi / (2 * c)
        simp [R, rotateAroundAxis_yAxis_pi, hx2']⟩
    rw [typeI_closure_inter_top lam c hlam hc] at hRx
    have h0 := hRx.1
    simp only [R, rotateAroundAxis_yAxis_pi, Matrix.cons_val_zero, neg_eq_zero] at h0
    exact ⟨h0, hx2⟩
  · rintro ⟨hx0, hx2⟩
    have hRx : R x ∈ {y : ℝ³ | y 0 = 0 ∧ y 2 = Real.pi / (2 * c)} := by
      simp [R, rotateAroundAxis_yAxis_pi, hx0, hx2]
    rw [← typeI_closure_inter_top lam c hlam hc] at hRx
    exact ⟨by simpa [hR_inv x] using hR_cl (R x) hRx.1, hx2⟩

/-! ### 4. Theorem `\ref{t5}`, Item (5): Harmonic Local Graphs, Periodicity, Slices, and Errata -/

/-- Explicit local harmonic graph height function `u_k(x, y)` of `Σ̃_{λ,c}` across the `k`-th
horizontal boundary line `L_k = {x = 0, z = (2k + 1)π / (2c)}`. -/
def typeILocalGraph (lam c : ℝ) (k : ℤ) : ℝ² → ℝ :=
  fun p ↦ ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c) -
    (1 / c) * Real.arctan (2 * (c / lam) * p 0 / (p 0 ^ 2 + p 1 ^ 2 - (c / lam) ^ 2))

/-- Defining formula for `typeILocalGraph`. -/
theorem typeILocalGraph_def (lam c : ℝ) (k : ℤ) :
    typeILocalGraph lam c k = fun p ↦ ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c) -
      (1 / c) * Real.arctan (2 * (c / lam) * p 0 / (p 0 ^ 2 + p 1 ^ 2 - (c / lam) ^ 2)) := by rfl

@[simp, grind =] theorem typeILocalGraph_apply (lam c : ℝ) (k : ℤ) (p : ℝ²) :
    typeILocalGraph lam c k p = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c) -
      (1 / c) * Real.arctan (2 * (c / lam) * p 0 / (p 0 ^ 2 + p 1 ^ 2 - (c / lam) ^ 2)) := by rfl

/-- On the line `x = 0`, `typeILocalGraph lam c k` equals the height `(2k + 1)π / (2c)` of `L_k`. -/
theorem typeILocalGraph_zero (lam c : ℝ) (k : ℤ) (y : ℝ) :
    typeILocalGraph lam c k (toLp 2 ![0, y]) = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c) := by
  simp [typeILocalGraph_apply]

/-- **Every point of the local graph `typeILocalGraph lam c k` lies on `Σ̃_{λ,c}`.** -/
theorem graphImmersion_typeILocalGraph_mem {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (k : ℤ)
    {p : ℝ²} (hp : p 0 ^ 2 + p 1 ^ 2 ≠ (c / lam) ^ 2) :
    TauCeti.graphImmersion (typeILocalGraph lam c k) p ∈ typeIExtendedSurface lam c hlam hc := by
  rw [mem_typeIExtendedSurface_iff_implicit_eq hlam hc]
  have h0 : TauCeti.graphImmersion (typeILocalGraph lam c k) p 0 = p 0 := by
    simpa using TauCeti.graphImmersion_castSucc (u := typeILocalGraph lam c k) (x := p) 0
  have h1 : TauCeti.graphImmersion (typeILocalGraph lam c k) p 1 = p 1 := by
    simpa using TauCeti.graphImmersion_castSucc (u := typeILocalGraph lam c k) (x := p) 1
  have h2 : TauCeti.graphImmersion (typeILocalGraph lam c k) p 2 = typeILocalGraph lam c k p := by
    simpa using TauCeti.graphImmersion_last (u := typeILocalGraph lam c k) (x := p)
  rw [h0, h1, h2, typeILocalGraph_apply]
  set f : ℝ := 2 * (c / lam) * p 0 / (p 0 ^ 2 + p 1 ^ 2 - (c / lam) ^ 2)
  rw [show c * (((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c) - (1 / c) * Real.arctan f) =
      (Real.pi / 2 - Real.arctan f) + k * Real.pi by push_cast; field_simp [hc.ne']; ring,
    sin_add_int_mul_pi, cos_add_int_mul_pi, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    Real.cos_arctan, Real.sin_arctan]
  have hden : p 0 ^ 2 + p 1 ^ 2 - (c / lam) ^ 2 ≠ 0 := sub_ne_zero.mpr hp
  have hden2 : lam ^ 2 * (p 0 ^ 2 + p 1 ^ 2) - c ^ 2 ≠ 0 := fun h0 ↦
    hden (by field_simp [hlam.ne']; linarith)
  have hsq_pos : 0 < Real.sqrt (1 + f ^ 2) := Real.sqrt_pos.mpr (by positivity)
  dsimp only [f]; field_simp [hlam.ne', hden, hden2, hsq_pos.ne']

private lemma hasFDerivAt_typeILocalGraph {lam c : ℝ} (hc : c ≠ 0) (k : ℤ) {p : ℝ²}
    (hp : p 0 ^ 2 + p 1 ^ 2 ≠ (c / lam) ^ 2) :
    let R := c / lam
    let D := (p 0 ^ 2 + p 1 ^ 2 - R ^ 2) ^ 2 + 4 * R ^ 2 * p 0 ^ 2
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (typeILocalGraph lam c k)
      ((-(1 / c) * (2 * R * (p 1 ^ 2 - p 0 ^ 2 - R ^ 2) / D)) • P₀ +
        (-(1 / c) * (-4 * R * p 0 * p 1 / D)) • P₁) p := by
  intro R D P₀ P₁
  have hden : p 0 ^ 2 + p 1 ^ 2 - R ^ 2 ≠ 0 := sub_ne_zero.mpr hp
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hP₀ : HasFDerivAt (fun q : ℝ² ↦ q 0) P₀ p := P₀.hasFDerivAt
  have hP₁ : HasFDerivAt (fun q : ℝ² ↦ q 1) P₁ p := P₁.hasFDerivAt
  have hQ : HasFDerivAt (fun q : ℝ² ↦ q 0 ^ 2 + q 1 ^ 2 - R ^ 2) _ p :=
    ((hP₀.pow 2).fun_add (hP₁.pow 2)).fun_sub (hasFDerivAt_const (R ^ 2) p)
  have hf_inv := (hasDerivAt_inv hden).hasFDerivAt.comp p hQ
  have hf_num : HasFDerivAt (fun q : ℝ² ↦ 2 * R * q 0) ((2 * R) • P₀) p := hP₀.const_mul (2 * R)
  have hf_mul := hf_num.fun_mul hf_inv
  have hf_eq : (fun q : ℝ² ↦ 2 * R * q 0 * (q 0 ^ 2 + q 1 ^ 2 - R ^ 2)⁻¹) =
      fun q : ℝ² ↦ 2 * R * q 0 / (q 0 ^ 2 + q 1 ^ 2 - R ^ 2) :=
    funext fun _ ↦ (div_eq_mul_inv _ _).symm
  have hf := hf_eq ▸ hf_mul
  have hu := (hasFDerivAt_const (((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)) p).fun_sub
    (((Real.hasDerivAt_arctan _).hasFDerivAt.comp p hf).const_mul (1 / c))
  rw [typeILocalGraph_def]
  refine hu.congr_fderiv ?_
  ext v
  simp [D]
  field_simp [hc, hden, hD_pos.ne']
  ring

private lemma contDiffAt_typeILocalGraph {lam c : ℝ} (k : ℤ) {p : ℝ²}
    (hp : p 0 ^ 2 + p 1 ^ 2 ≠ (c / lam) ^ 2) :
    ContDiffAt ℝ 2 (typeILocalGraph lam c k) p := by
  rw [typeILocalGraph_def]
  have hP₀ : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 0) p :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt
  have hP₁ : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 1) p :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.contDiffAt
  have hf : ContDiffAt ℝ 2
      (fun q : ℝ² ↦ 2 * (c / lam) * q 0 / (q 0 ^ 2 + q 1 ^ 2 - (c / lam) ^ 2)) p :=
    (contDiffAt_const.mul hP₀).div
      (((hP₀.pow 2).add (hP₁.pow 2)).sub contDiffAt_const) (sub_ne_zero.mpr hp)
  exact contDiffAt_const.sub
    (contDiffAt_const.mul ((Real.contDiff_arctan (n := 2)).contDiffAt.comp p hf))

private lemma laplacian_typeILocalGraph_eq_zero {lam c : ℝ} (hc : c ≠ 0) (k : ℤ) {p : ℝ²}
    (hp : p 0 ^ 2 + p 1 ^ 2 ≠ (c / lam) ^ 2) :
    Δ (typeILocalGraph lam c k) p = 0 := by
  let R := c / lam
  let U : Set ℝ² := {q : ℝ² | q 0 ^ 2 + q 1 ^ 2 ≠ R ^ 2}
  have hU_open : IsOpen U := isOpen_ne.preimage
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.pow 2))
  let D : ℝ² → ℝ := fun q ↦ (q 0 ^ 2 + q 1 ^ 2 - R ^ 2) ^ 2 + 4 * R ^ 2 * q 0 ^ 2
  let g₀ : ℝ² → ℝ := fun q ↦ -(1 / c) * (2 * R * (q 1 ^ 2 - q 0 ^ 2 - R ^ 2) / D q)
  let g₁ : ℝ² → ℝ := fun q ↦ -(1 / c) * (-4 * R * q 0 * q 1 / D q)
  let e₀ : ℝ² := EuclideanSpace.single 0 1; let e₁ : ℝ² := EuclideanSpace.single 1 1
  have hev₀ : (fun q ↦ fderiv ℝ (typeILocalGraph lam c k) q e₀) =ᶠ[𝓝 p] g₀ := by
    filter_upwards [hU_open.mem_nhds hp] with q hq
    rw [(hasFDerivAt_typeILocalGraph hc k hq).fderiv]; simp [g₀, D, R, e₀]
  have hev₁ : (fun q ↦ fderiv ℝ (typeILocalGraph lam c k) q e₁) =ᶠ[𝓝 p] g₁ := by
    filter_upwards [hU_open.mem_nhds hp] with q hq
    rw [(hasFDerivAt_typeILocalGraph hc k hq).fderiv]; simp [g₁, D, R, e₁]
  have hD_pos : 0 < D p := by dsimp [D]; positivity [sub_ne_zero.mpr hp]
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0; let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hP₀ : HasFDerivAt (fun q : ℝ² ↦ q 0) P₀ p := P₀.hasFDerivAt
  have hP₁ : HasFDerivAt (fun q : ℝ² ↦ q 1) P₁ p := P₁.hasFDerivAt
  have hQ := ((hP₀.pow 2).fun_add (hP₁.pow 2)).fun_sub (hasFDerivAt_const (R ^ 2) p)
  have hD_fd : HasFDerivAt D _ p := (hQ.pow 2).fun_add ((hP₀.pow 2).const_mul (4 * R ^ 2))
  have hD_inv := (hasDerivAt_inv hD_pos.ne').hasFDerivAt.comp p hD_fd
  have hnum₀ := (((hP₁.pow 2).fun_sub (hP₀.pow 2)).fun_sub
    (hasFDerivAt_const (R ^ 2) p)).const_mul (2 * R)
  have hnum₁_a : HasFDerivAt (fun q : ℝ² ↦ -4 * R * q 0) ((-4 * R) • P₀) p :=
    hP₀.const_mul (-4 * R)
  have hnum₁ := hnum₁_a.fun_mul hP₁
  have hg₀_eq : (fun q : ℝ² ↦ -(1 / c) * (2 * R * (q 1 ^ 2 - q 0 ^ 2 - R ^ 2) * (D q)⁻¹)) = g₀ :=
    funext fun _ ↦ by simp [g₀, div_eq_mul_inv]
  have hg₁_eq : (fun q : ℝ² ↦ -(1 / c) * (-4 * R * q 0 * q 1 * (D q)⁻¹)) = g₁ :=
    funext fun _ ↦ by simp [g₁, div_eq_mul_inv]
  have hg₀_fd := hg₀_eq ▸ (hnum₀.fun_mul hD_inv).const_mul (-(1 / c))
  have hg₁_fd := hg₁_eq ▸ (hnum₁.fun_mul hD_inv).const_mul (-(1 / c))
  have hu2 := contDiffAt_typeILocalGraph (lam := lam) (c := c) k hp
  have h20 : fderiv ℝ (fderiv ℝ (typeILocalGraph lam c k)) p e₀ e₀ = fderiv ℝ g₀ p e₀ := by
    have := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L e₀)
      ((hu2.hasFDerivAt_fderiv_apply le_rfl e₀).fderiv.symm.trans hev₀.fderiv_eq)
    simpa using this
  have h21 : fderiv ℝ (fderiv ℝ (typeILocalGraph lam c k)) p e₁ e₁ = fderiv ℝ g₁ p e₁ := by
    have := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L e₁)
      ((hu2.hasFDerivAt_fderiv_apply le_rfl e₁).fderiv.symm.trans hev₁.fderiv_eq)
    simpa using this
  have hL := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f := typeILocalGraph lam c k) (EuclideanSpace.basisFun (Fin 2) ℝ)) p
  rw [hL, Fin.sum_univ_two]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  change fderiv ℝ (fderiv ℝ (typeILocalGraph lam c k)) p e₀ e₀ +
      fderiv ℝ (fderiv ℝ (typeILocalGraph lam c k)) p e₁ e₁ = 0
  rw [h20, h21, hg₀_fd.fderiv, hg₁_fd.fderiv]
  simp [P₀, P₁, e₀, e₁]
  field_simp [hc, hD_pos.ne']
  dsimp only [D]; ring

/-- **Theorem `\ref{t5}` (5a) — Harmonicity of the local extension graphs.** At every point
`(x, y)` with `x² + y² ≠ (c / lam)²` (in particular, at every point `(0, y₀)` with `|y₀| ≠ c / lam`
on the straight line `L_k`), `typeILocalGraph lam c k` is harmonic. -/
theorem harmonicAt_typeILocalGraph {lam c : ℝ} (hc : c ≠ 0) (k : ℤ) {p : ℝ²}
    (hp : p 0 ^ 2 + p 1 ^ 2 ≠ (c / lam) ^ 2) :
    HarmonicAt (typeILocalGraph lam c k) p := by
  have hU_open : IsOpen {q : ℝ² | q 0 ^ 2 + q 1 ^ 2 ≠ (c / lam) ^ 2} := isOpen_ne.preimage
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.pow 2))
  exact ⟨contDiffAt_typeILocalGraph k hp, Filter.eventually_of_mem (hU_open.mem_nhds hp)
    fun _ hq ↦ laplacian_typeILocalGraph_eq_zero hc k hq⟩

/-- **Theorem `\ref{t5}` (5b) — Stationarity (`Λ = 0`) across the boundary lines.** Around every
non-vertical point of `L_k`, `TauCeti.graphImmersion (typeILocalGraph lam c k)` parametrizes
`Σ̃_{λ,c}` with vanishing Dirichlet anisotropic mean curvature. -/
theorem dirichletAnisotropicMeanCurvature_typeILocalGraph {lam c : ℝ} (hc : c ≠ 0) (k : ℤ)
    {p : ℝ²} (hp : p 0 ^ 2 + p 1 ^ 2 ≠ (c / lam) ^ 2) :
    dirichletAnisotropicMeanCurvature (TauCeti.graphImmersion (typeILocalGraph lam c k)) p = 0 :=
  dirichletAnisotropicMeanCurvature_graphImmersion_eq_zero_of_harmonicAt
    (harmonicAt_typeILocalGraph hc k hp)

/-- The `k`-th vertically shifted Type I foliation on `(kπ/c - π/(2c), kπ/c + π/(2c))`. -/
def typeIShiftFoliation (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) (k : ℤ) : CyclicFoliation :=
  horizCircleFoliation
    (Set.Ioo (k * Real.pi / c - Real.pi / (2 * c)) (k * Real.pi / c + Real.pi / (2 * c)))
    (fun s ↦ typeIa lam c (s - k * Real.pi / c)) (fun _ ↦ 0)
    (fun s ↦ typeIr lam c (s - k * Real.pi / c))
    isOpen_Ioo
    (Set.nonempty_Ioo.mpr (by linarith [show 0 < Real.pi / (2 * c) by positivity]))
    isPreconnected_Ioo
    ((contDiffOn_typeIa lam c hc).comp (contDiff_id.sub contDiff_const).contDiffOn
      fun s hs ↦ by rw [mem_typeIDomain_iff]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    contDiffOn_const
    ((contDiffOn_typeIr lam c hlam hc).comp (contDiff_id.sub contDiff_const).contDiffOn
      fun s hs ↦ by rw [mem_typeIDomain_iff]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s hs ↦ typeIr_pos hlam hc (by
      rw [mem_typeIDomain_iff]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))

@[simp, grind =] theorem typeIShiftFoliation_domain (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (k : ℤ) :
    (typeIShiftFoliation lam c hlam hc k).domain =
      Set.Ioo (k * Real.pi / c - Real.pi / (2 * c)) (k * Real.pi / c + Real.pi / (2 * c)) := by
  rw [typeIShiftFoliation, horizCircleFoliation_domain]

@[simp, grind =] theorem typeIShiftFoliation_param (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (k : ℤ) :
    (typeIShiftFoliation lam c hlam hc k).param =
      horizCircleParam (fun s ↦ typeIa lam c (s - k * Real.pi / c)) (fun _ ↦ 0)
        (fun s ↦ typeIr lam c (s - k * Real.pi / c)) := by
  rw [typeIShiftFoliation, horizCircleFoliation_param]

/-- The geometric surface of `typeIShiftFoliation lam c hlam hc k` is the `k`-th vertical translate
of `Σ_{λ,c}` inside `Σ̃_{λ,c}`. -/
theorem typeIShiftFoliation_surface (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) (k : ℤ) :
    (typeIShiftFoliation lam c hlam hc k).surface =
      (fun x : ℝ³ ↦ x + (k * Real.pi / c) • EuclideanSpace.single 2 1) ''
        typeISurface lam c hlam hc := by
  ext x
  rw [CyclicFoliation.mem_surface_iff, typeIShiftFoliation_domain, typeIShiftFoliation_param]
  simp only [Set.mem_image, mem_typeISurface_iff hlam hc]
  constructor
  · rintro ⟨s, hs, θ, rfl⟩
    refine ⟨typeIParam lam c (toLp 2 ![s - k * Real.pi / c, θ]),
      ⟨s - k * Real.pi / c, by
        rw [mem_typeIDomain_iff]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩, θ, rfl⟩, ?_⟩
    ext j; fin_cases j <;> simp
  · rintro ⟨_, ⟨t, ht, θ, rfl⟩, rfl⟩
    refine ⟨t + k * Real.pi / c, by
      rw [mem_typeIDomain_iff] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩, θ, ?_⟩
    ext j; fin_cases j <;> simp

/-- **Theorem `\ref{t5}` (5c) — Stationarity (`Λ = 0`) on every translated slab of `Σ̃_{λ,c}`.** -/
theorem isDirichletCAMC_typeIShiftFoliation (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) (k : ℤ) :
    (typeIShiftFoliation lam c hlam hc k).IsDirichletCAMC 0 := by
  let shift : ℝ → ℝ := fun s ↦ s - k * Real.pi / c
  have hsd : ∀ f : ℝ → ℝ, ∀ s : ℝ, deriv (fun t ↦ f (shift t)) s = deriv f (shift s) :=
    fun f s ↦ by simpa [shift] using deriv_comp_sub_const f (k * Real.pi / c) s
  have hsd2 : ∀ f : ℝ → ℝ, ∀ s : ℝ,
      deriv (deriv (fun t ↦ f (shift t))) s = deriv (deriv f) (shift s) := fun f s ↦ by
    rw [show deriv (fun t ↦ f (shift t)) = fun t ↦ deriv f (shift t) from funext (hsd f),
      hsd (deriv f) s]
  rw [CyclicFoliation.isDirichletCAMC_iff]
  have hbase := (CyclicFoliation.isDirichletCAMC_iff _ _).mp
    (isDirichletCAMC_typeIFoliation lam c hlam hc)
  have hnc : ∀ s, shift s ∈ typeIDomain c → ∀ θ,
      normalCross (typeIShiftFoliation lam c hlam hc k).param (toLp 2 ![s, θ]) =
        normalCross (typeIFoliation lam c hlam hc).param (toLp 2 ![shift s, θ]) := by
    intro s hsm θ
    have hcos := (cos_mul_pos_of_mem_typeIDomain hc hsm).ne'
    have ha_d := (hasDerivAt_typeIa (lam := lam) hlam.ne' hcos).differentiableAt
    have hr_d := (hasDerivAt_typeIr (lam := lam) hlam.ne' hcos).differentiableAt
    have ha_ds : DifferentiableAt ℝ (fun t ↦ typeIa lam c (t - k * Real.pi / c)) s :=
      ha_d.comp s (differentiableAt_id.sub (differentiableAt_const _))
    have hr_ds : DifferentiableAt ℝ (fun t ↦ typeIr lam c (t - k * Real.pi / c)) s :=
      hr_d.comp s (differentiableAt_id.sub (differentiableAt_const _))
    rw [typeIShiftFoliation_param, typeIFoliation_param, typeIParam_def]
    rw [normalCross_horizCircleParam ha_ds (differentiableAt_const 0) hr_ds θ,
      normalCross_horizCircleParam ha_d (differentiableAt_const 0) hr_d θ,
      hsd (typeIa lam c) s, hsd (typeIr lam c) s, deriv_const, deriv_const]
  refine ⟨fun s hs ↦ ?_, fun s hs θ hν ↦ ?_⟩
  · rw [typeIShiftFoliation_domain] at hs
    have hsm : shift s ∈ typeIDomain c := by
      rw [mem_typeIDomain_iff]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases hbase.1 (shift s) (by rw [typeIFoliation_domain]; exact hsm) with ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    rw [unitNormal_def] at hθ
    rw [unitNormal_def, hnc s hsm θ]; exact hθ
  · rw [typeIShiftFoliation_domain] at hs
    have hsm : shift s ∈ typeIDomain c := by
      rw [mem_typeIDomain_iff]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ha2 : ContDiffAt ℝ 2 (typeIa lam c) (shift s) :=
      ((contDiffOn_typeIa lam c hc).contDiffAt (isOpen_Ioo.mem_nhds hsm)).of_le (by simp)
    have hr2 : ContDiffAt ℝ 2 (typeIr lam c) (shift s) :=
      ((contDiffOn_typeIr lam c hlam hc).contDiffAt (isOpen_Ioo.mem_nhds hsm)).of_le (by simp)
    have hsh2 : ContDiffAt ℝ 2 shift s := contDiffAt_id.sub contDiffAt_const
    have ha2s : ContDiffAt ℝ 2 (fun t ↦ typeIa lam c (t - k * Real.pi / c)) s := ha2.comp s hsh2
    have hr2s : ContDiffAt ℝ 2 (fun t ↦ typeIr lam c (t - k * Real.pi / c)) s := hr2.comp s hsh2
    have hb2 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) (shift s) := contDiffAt_const
    have hb2s : ContDiffAt ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) s := contDiffAt_const
    have hν_base :
        unitNormal (typeIFoliation lam c hlam hc).param (toLp 2 ![shift s, θ]) 2 ≠ 0 := by
      rw [unitNormal_def] at hν
      rw [unitNormal_def, ← hnc s hsm θ]; exact hν
    have h0_base := hbase.2 (shift s) (by rw [typeIFoliation_domain]; exact hsm) θ hν_base
    have hq_ne : deriv (typeIr lam c) (shift s) + deriv (typeIa lam c) (shift s) * Real.cos θ +
        deriv (fun _ : ℝ ↦ (0 : ℝ)) (shift s) * Real.sin θ ≠ 0 := fun hq0 ↦ hν_base <| by
      rw [typeIFoliation_param, typeIParam_def, unitNormal_def, PiLp.smul_apply, smul_eq_mul,
        normalCross_horizCircleParam (ha2.differentiableAt (by norm_num))
          (differentiableAt_const 0) (hr2.differentiableAt (by norm_num)) θ]
      simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
      rw [hq0, mul_zero, mul_zero]
    have hqs_ne : deriv (fun t ↦ typeIr lam c (t - k * Real.pi / c)) s +
        deriv (fun t ↦ typeIa lam c (t - k * Real.pi / c)) s * Real.cos θ +
        deriv (fun _ : ℝ ↦ (0 : ℝ)) s * Real.sin θ ≠ 0 := by
      rw [hsd (typeIr lam c) s, hsd (typeIa lam c) s, deriv_const]
      simpa [deriv_const] using hq_ne
    have hhr := typeIr_pos hlam hc hsm
    rw [typeIFoliation_param, typeIParam_def] at h0_base
    have h0_eq := (horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff
      ha2 hb2 hr2 hhr hq_ne).mp h0_base
    rw [typeIShiftFoliation_param]
    refine (horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff
      ha2s hb2s hr2s hhr hqs_ne).mpr ?_
    have hdd0 : ∀ t : ℝ, deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) t = 0 := fun t ↦ by
      rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from funext fun u ↦ deriv_const u 0,
        deriv_const]
    rw [hsd (typeIr lam c) s, hsd (typeIa lam c) s, hsd2 (typeIr lam c) s,
      hsd2 (typeIa lam c) s, deriv_const, hdd0]
    rw [deriv_const, hdd0] at h0_eq
    exact h0_eq

/-- **Vertical translation invariance of `Σ̃_{λ,c}`** under `(x, y, z) ↦ (x, y, z + kπ / c)`. -/
theorem typeIExtendedSurface_symm_shift (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) (k : ℤ)
    {x : ℝ³} (hx : x ∈ typeIExtendedSurface lam c hlam hc) :
    x + (k * Real.pi / c) • EuclideanSpace.single 2 1 ∈ typeIExtendedSurface lam c hlam hc := by
  rw [mem_typeIExtendedSurface_iff_implicit_eq hlam hc] at hx ⊢
  have hc0 : (x + (k * Real.pi / c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = x 0 := by simp
  have hc1 : (x + (k * Real.pi / c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
  have hc2 : c * (x + (k * Real.pi / c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 =
      c * x 2 + k * Real.pi := by simp; field_simp [hc.ne']
  rw [hc0, hc1, hc2, sin_add_int_mul_pi, cos_add_int_mul_pi]
  linear_combination (-1 : ℝ) ^ k * hx

/-- **Schwarz reflection invariance of `Σ̃_{λ,c}`** under the `180°` rotation about every horizontal
straight line `L_k = {x = 0, z = (2k + 1)π / (2c)}`. -/
theorem typeIExtendedSurface_symm_schwarz (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) (k : ℤ)
    {x : ℝ³} (hx : x ∈ typeIExtendedSurface lam c hlam hc) :
    rotateAroundAxis ((((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)) • EuclideanSpace.single 2 1)
        (EuclideanSpace.single 1 1) Real.pi x ∈ typeIExtendedSurface lam c hlam hc := by
  have hrot : rotateAroundAxis
      ((((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)) • EuclideanSpace.single 2 1)
      (EuclideanSpace.single 1 1) Real.pi x =
      toLp 2 ![-x 0, x 1, ((2 * k + 1 : ℤ) : ℝ) * Real.pi / c - x 2] := by
    ext j; fin_cases j <;>
      simp [rotateAroundAxis_def, EuclideanSpace.inner_single_right, cross_apply]; ring
  rw [hrot, mem_typeIExtendedSurface_iff_implicit_eq hlam hc]
  rw [mem_typeIExtendedSurface_iff_implicit_eq hlam hc] at hx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
  rw [show c * (((2 * k + 1 : ℤ) : ℝ) * Real.pi / c - x 2) =
      -(c * x 2) + ((2 * k + 1 : ℤ) : ℝ) * Real.pi by push_cast; field_simp [hc.ne']; ring,
    sin_add_int_mul_pi, cos_add_int_mul_pi, Real.sin_neg, Real.cos_neg]
  linear_combination (-1 : ℝ) ^ (2 * k + 1 : ℤ) * hx

/-- **Theorem `\ref{t5}` (5d) — Horizontal straight-line slices of `Σ̃_{λ,c}`.** At every height
`z = (2k + 1)π / (2c)` (`k : ℤ`), the horizontal slice of `Σ̃_{λ,c}` is the straight line
`{x = 0, z = (2k + 1)π / (2c)}`. -/
theorem typeIExtendedSurface_slice_line (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) (k : ℤ) :
    typeIExtendedSurface lam c hlam hc ∩
        {x : ℝ³ | x 2 = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)} =
      {x : ℝ³ | x 0 = 0 ∧ x 2 = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)} := by
  ext x; constructor
  · rintro ⟨hx, hx2⟩
    rw [mem_typeIExtendedSurface_iff_implicit_eq hlam hc] at hx
    rw [show c * x 2 = Real.pi / 2 + k * Real.pi by
      rw [hx2]; push_cast; field_simp [hc.ne']; ring,
      sin_add_int_mul_pi, cos_add_int_mul_pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
      mul_one, mul_zero, mul_zero] at hx
    exact ⟨(mul_eq_zero.mp (show (2 * (c / lam) * (-1 : ℝ) ^ k) * x 0 = 0 by linarith)).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (div_pos hc hlam).ne') (zpow_ne_zero k (by norm_num))),
      hx2⟩
  · rintro ⟨hx0, hx2⟩
    exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨k, hx0, hx2⟩), hx2⟩

/-- **Theorem `\ref{t5}` (5e) — Horizontal circle slices of `Σ̃_{λ,c}`.** At every height `z` not of
the form `(2k + 1)π / (2c)` (`k : ℤ`), the horizontal slice of `Σ̃_{λ,c}` is the Euclidean circle of
positive radius `c / (lam |cos(cz)|)` centered at `((c / lam) tan(cz), 0, z)`. -/
theorem typeIExtendedSurface_slice_circle (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) {z : ℝ}
    (hz : ∀ k : ℤ, z ≠ ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)) :
    typeIExtendedSurface lam c hlam hc ∩ {x : ℝ³ | x 2 = z} =
      {x : ℝ³ | (x 0 - (c / lam) * Real.tan (c * z)) ^ 2 + x 1 ^ 2 =
        (c / (lam * |Real.cos (c * z)|)) ^ 2 ∧ x 2 = z} := by
  have hcos : Real.cos (c * z) ≠ 0 := by
    intro h0
    rcases Real.cos_eq_zero_iff.mp h0 with ⟨k, hk⟩
    have h1 : c * z = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / 2 := by rw [hk]; push_cast; ring
    exact hz k (by field_simp [hc.ne']; linarith)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_typeIExtendedSurface_iff_implicit_eq hlam hc]
  constructor
  · rintro ⟨himp, rfl⟩
    refine ⟨?_, rfl⟩
    rw [Real.tan_eq_sin_div_cos, div_pow, mul_pow, sq_abs]
    have hpyth := Real.cos_sq_add_sin_sq (c * x 2)
    field_simp [hlam.ne', hcos] at himp ⊢
    linear_combination -Real.cos (c * x 2) * himp + c ^ 2 * hpyth
  · rintro ⟨hcirc, rfl⟩
    refine ⟨?_, rfl⟩
    rw [Real.tan_eq_sin_div_cos, div_pow, mul_pow, sq_abs] at hcirc
    have hpyth := Real.cos_sq_add_sin_sq (c * x 2)
    have hmul : lam ^ 2 * Real.cos (c * x 2) ^ 2 *
        ((x 0 - c / lam * (Real.sin (c * x 2) / Real.cos (c * x 2))) ^ 2 + x 1 ^ 2 -
          c ^ 2 / (lam ^ 2 * Real.cos (c * x 2) ^ 2)) = 0 := by
      rw [sub_eq_zero.mpr hcirc, mul_zero]
    have h2 : lam ^ 2 * Real.cos (c * x 2) *
        (2 * (c / lam) * x 0 * Real.sin (c * x 2) -
          (x 0 ^ 2 + x 1 ^ 2 - (c / lam) ^ 2) * Real.cos (c * x 2)) = 0 := by
      field_simp [hlam.ne', hcos] at hmul ⊢
      linear_combination -hmul + c ^ 2 * hpyth
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hlam.ne') hcos))

/-- **Erratum refutation (Theorem `\ref{t5}` (5), vertical translation formula).** The printed map
`(x, y, z) ↦ (x, y, (2k + 1)π / (2c))` does not map `Σ_{λ,c}` into `Σ̃_{λ,c}`: it sends the point
`(c / lam, 0, 0) ∈ Σ_{λ,c}` to `(c / lam, 0, (2k + 1)π / (2c)) ∉ Σ̃_{λ,c}`. -/
theorem typeI_erratum_translation_formula_false (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    (k : ℤ) :
    (toLp 2 ![c / lam, 0, 0] : ℝ³) ∈ typeISurface lam c hlam hc ∧
      (toLp 2 ![c / lam, 0, ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)] : ℝ³) ∉
        typeIExtendedSurface lam c hlam hc := by
  constructor
  · rw [mem_typeISurface_iff hlam hc]
    refine ⟨0, ?_, 0, ?_⟩
    · rw [mem_typeIDomain_iff]
      exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
    · ext j; fin_cases j <;> simp [typeIa_apply, typeIr_apply]
  · intro hmem
    have hslice : (toLp 2 ![c / lam, 0, ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)] : ℝ³) ∈
        typeIExtendedSurface lam c hlam hc ∩
          {x : ℝ³ | x 2 = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c)} := ⟨hmem, rfl⟩
    rw [typeIExtendedSurface_slice_line lam c hlam hc k] at hslice
    exact (div_pos hc hlam).ne' hslice.1

/-- **Erratum refutation (Theorem `\ref{t5}` (5), line-plane formula).** The printed formula
`z = (2k + 1)kπ / (2c)` gives `z = 0` at `k = 0`, where the horizontal slice of `Σ̃_{λ,c}` is the
circle `x² + y² = (c / lam)²` rather than the straight line `{x = 0, z = 0}`:
`(0, 0, 0) ∉ Σ̃_{λ,c}`, whereas `(c / lam, 0, 0) ∈ Σ̃_{λ,c}`. -/
theorem typeI_erratum_line_plane_formula_false (lam c : ℝ) (hlam : 0 < lam) (hc : 0 < c) :
    ((2 * (0 : ℤ) + 1 : ℤ) : ℝ) * (0 : ℤ) * Real.pi / (2 * c) = 0 ∧
      (0 : ℝ³) ∉ typeIExtendedSurface lam c hlam hc ∧
      (toLp 2 ![c / lam, 0, 0] : ℝ³) ∈ typeIExtendedSurface lam c hlam hc := by
  refine ⟨by simp, fun h0 ↦ ?_, typeISurface_subset_typeIExtendedSurface lam c hlam hc
      (typeI_erratum_translation_formula_false lam c hlam hc 0).1⟩
  have himp := (mem_typeIExtendedSurface_iff_implicit_eq hlam hc 0).mp h0
  simp only [PiLp.zero_apply, mul_zero, Real.sin_zero, Real.cos_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_sub, mul_one] at himp
  linarith [sq_pos_of_pos (div_pos hc hlam)]

/-! ### 5. Theorem `\ref{t5}`, Item (6): Planar Ends -/

private lemma horiz_norm_sq_typeIParam (lam c s θ : ℝ) :
    ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
        typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖ ^ 2 =
      (c / lam) ^ 2 * (1 + Real.sin (c * s) ^ 2 + 2 * Real.sin (c * s) * Real.cos θ) /
        Real.cos (c * s) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [typeIParam_apply_zero, typeIParam_apply_one, typeIa_apply, typeIr_apply,
    Real.tan_eq_sin_div_cos, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hlam : lam = 0
  · simp [hlam]
  · by_cases hcos : Real.cos (c * s) = 0
    · simp [hcos]
    · have hpyth := Real.cos_sq_add_sin_sq θ
      field_simp [hlam, hcos]; linear_combination c ^ 2 * hpyth

/-- **Theorem `\ref{t5}` (6a) — Top planar end of `Σ_{λ,c}`.** For every `θ` with `cos θ ≠ -1`, as
`s → (π / (2c))⁻`, the horizontal distance `‖(X₀(s, θ), X₁(s, θ))‖ → +∞` while
`X₂(s, θ) → π / (2c)`. -/
theorem typeI_asymptotic_plane_top {lam c θ : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hθ : Real.cos θ ≠ -1) :
    Tendsto (fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
        typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖)
      (𝓝[<] (Real.pi / (2 * c))) atTop ∧
      Tendsto (fun s ↦ typeIParam lam c (toLp 2 ![s, θ]) 2)
        (𝓝[<] (Real.pi / (2 * c))) (𝓝 (Real.pi / (2 * c))) := by
  refine ⟨?_, ?_⟩
  · have hL_pos : 0 < (c / lam) ^ 2 * (2 + 2 * Real.cos θ) :=
      mul_pos (sq_pos_of_pos (div_pos hc hlam))
        (by linarith [lt_of_le_of_ne (Real.neg_one_le_cos θ) hθ.symm])
    have hnum : Tendsto (fun s ↦ (c / lam) ^ 2 * (1 + Real.sin (c * s) ^ 2 +
          2 * Real.sin (c * s) * Real.cos θ))
        (𝓝[<] (Real.pi / (2 * c))) (𝓝 ((c / lam) ^ 2 * (2 + 2 * Real.cos θ))) := by
      have hcont : Continuous fun s : ℝ ↦ (c / lam) ^ 2 * (1 + Real.sin (c * s) ^ 2 +
          2 * Real.sin (c * s) * Real.cos θ) :=
        continuous_const.mul ((continuous_const.add
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).add
            ((continuous_const.mul
              (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
              continuous_const))
      have hval : (c / lam) ^ 2 * (1 + Real.sin (c * (Real.pi / (2 * c))) ^ 2 +
          2 * Real.sin (c * (Real.pi / (2 * c))) * Real.cos θ) =
          (c / lam) ^ 2 * (2 + 2 * Real.cos θ) := by
        rw [show c * (Real.pi / (2 * c)) = Real.pi / 2 by field_simp [hc.ne'], Real.sin_pi_div_two]
        ring
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun s ↦ Real.cos (c * s) ^ 2) (𝓝[<] (Real.pi / (2 * c))) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous fun s : ℝ ↦ Real.cos (c * s) ^ 2 :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
        have hval : Real.cos (c * (Real.pi / (2 * c))) ^ 2 = 0 := by
          rw [show c * (Real.pi / (2 * c)) = Real.pi / 2 by field_simp [hc.ne'],
            Real.cos_pi_div_two]; norm_num
        rw [← hval]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · have hdom : typeIDomain c ∈ 𝓝[<] (Real.pi / (2 * c)) :=
          Ioo_mem_nhdsLT (neg_lt_self (by positivity))
        filter_upwards [hdom] with s hs
        exact sq_pos_of_pos (cos_mul_pos_of_mem_typeIDomain hc hs)
    have hsq : Tendsto (fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
          typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖ ^ 2)
        (𝓝[<] (Real.pi / (2 * c))) atTop := by
      have heq : (fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
            typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖ ^ 2) =
          fun s ↦ (c / lam) ^ 2 * (1 + Real.sin (c * s) ^ 2 + 2 * Real.sin (c * s) * Real.cos θ) *
            (Real.cos (c * s) ^ 2)⁻¹ :=
        funext fun s ↦ by rw [horiz_norm_sq_typeIParam, div_eq_mul_inv]
      rw [heq]
      exact Filter.Tendsto.pos_mul_atTop hL_pos hnum (tendsto_inv_nhdsGT_zero.comp hden)
    have hsqrt_eq : (fun s ↦ Real.sqrt (‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
          typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖ ^ 2)) =
        fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
          typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖ :=
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
    rw [← hsqrt_eq]
    exact Real.tendsto_sqrt_atTop.comp hsq
  · simp only [typeIParam_apply_two, Matrix.cons_val_zero]
    exact tendsto_id.mono_left nhdsWithin_le_nhds

/-- **Theorem `\ref{t5}` (6b) — Bottom planar end of `Σ_{λ,c}`.** For every `θ` with `cos θ ≠ 1`,
as `s → (-(π / (2c)))⁺`, the horizontal distance `‖(X₀(s, θ), X₁(s, θ))‖ → +∞` while
`X₂(s, θ) → -(π / (2c))`. -/
theorem typeI_asymptotic_plane_bot {lam c θ : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hθ : Real.cos θ ≠ 1) :
    Tendsto (fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
        typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖)
      (𝓝[>] (-(Real.pi / (2 * c)))) atTop ∧
      Tendsto (fun s ↦ typeIParam lam c (toLp 2 ![s, θ]) 2)
        (𝓝[>] (-(Real.pi / (2 * c)))) (𝓝 (-(Real.pi / (2 * c)))) := by
  have hneg_t : Tendsto (fun s : ℝ ↦ -s)
      (𝓝[>] (-(Real.pi / (2 * c)))) (𝓝[<] (Real.pi / (2 * c))) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (-(Real.pi / (2 * c)))) (𝓝 (-(-(Real.pi / (2 * c)))))),
       by filter_upwards [self_mem_nhdsWithin] with s hs; exact neg_lt.mp hs⟩
  have hθ' : Real.cos (Real.pi - θ) ≠ -1 := by rw [Real.cos_pi_sub]; intro h; apply hθ; linarith
  have htop := (typeI_asymptotic_plane_top hlam hc hθ').1.comp hneg_t
  refine ⟨?_, ?_⟩
  · have heq : (fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![-s, Real.pi - θ]) 0,
          typeIParam lam c (toLp 2 ![-s, Real.pi - θ]) 1] : ℝ²)‖) =
        fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
          typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖ := by
      funext s
      have hrot := typeIParam_rotY lam c s θ; rw [rotateAroundAxis_yAxis_pi] at hrot
      have h0 : typeIParam lam c (toLp 2 ![-s, Real.pi - θ]) 0 =
          -typeIParam lam c (toLp 2 ![s, θ]) 0 := by
        simpa using congrArg (fun v : ℝ³ ↦ v 0) hrot.symm
      have h1 : typeIParam lam c (toLp 2 ![-s, Real.pi - θ]) 1 =
          typeIParam lam c (toLp 2 ![s, θ]) 1 := by
        simp
      rw [h0, h1]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]; simp; ring
    rw [← heq]; exact htop
  · simp only [typeIParam_apply_two, Matrix.cons_val_zero]
    exact tendsto_id.mono_left nhdsWithin_le_nhds

/-- **Theorem `\ref{t5}` (6c) — Planar ends of the periodic extension `Σ̃_{λ,c}`.** For every
`k : ℤ` and every `θ` with `cos θ ≠ -1`, the `k`-th vertically translated curve
`s ↦ X(s, θ) + (kπ / c) e₂` stays inside `Σ̃_{λ,c}` for `s ∈ (-π / (2c), π / (2c))`, diverges
horizontally to `+∞`, and approaches the horizontal plane `z = (2k + 1)π / (2c)` as
`s → (π / (2c))⁻`. -/
theorem typeIExtended_asymptotic_planes {lam c θ : ℝ} (hlam : 0 < lam) (hc : 0 < c) (k : ℤ)
    (hθ : Real.cos θ ≠ -1) :
    let v : ℝ³ := (k * Real.pi / c) • EuclideanSpace.single 2 1
    (∀ s ∈ typeIDomain c,
        typeIParam lam c (toLp 2 ![s, θ]) + v ∈ typeIExtendedSurface lam c hlam hc) ∧
      Tendsto (fun s ↦ ‖(toLp 2 ![(typeIParam lam c (toLp 2 ![s, θ]) + v) 0,
          (typeIParam lam c (toLp 2 ![s, θ]) + v) 1] : ℝ²)‖)
        (𝓝[<] (Real.pi / (2 * c))) atTop ∧
      Tendsto (fun s ↦ (typeIParam lam c (toLp 2 ![s, θ]) + v) 2)
        (𝓝[<] (Real.pi / (2 * c))) (𝓝 (((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c))) := by
  intro v
  refine ⟨fun s hs ↦ typeIExtendedSurface_symm_shift lam c hlam hc k
      (typeISurface_subset_typeIExtendedSurface lam c hlam hc
        ((mem_typeISurface_iff hlam hc).mpr ⟨s, hs, θ, rfl⟩)),
    by
      have heq : (fun s ↦ ‖(toLp 2 ![(typeIParam lam c (toLp 2 ![s, θ]) + v) 0,
            (typeIParam lam c (toLp 2 ![s, θ]) + v) 1] : ℝ²)‖) =
          fun s ↦ ‖(toLp 2 ![typeIParam lam c (toLp 2 ![s, θ]) 0,
            typeIParam lam c (toLp 2 ![s, θ]) 1] : ℝ²)‖ := by
        funext s; simp [v]
      rw [heq]; exact (typeI_asymptotic_plane_top hlam hc hθ).1, ?_⟩
  have hlim : Tendsto (fun s : ℝ ↦ s + k * Real.pi / c) (𝓝[<] (Real.pi / (2 * c)))
      (𝓝 (Real.pi / (2 * c) + k * Real.pi / c)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  have heq : Real.pi / (2 * c) + k * Real.pi / c = ((2 * k + 1 : ℤ) : ℝ) * Real.pi / (2 * c) := by
    push_cast; field_simp [hc.ne']; ring
  rw [← heq]
  have hfun : (fun s ↦ (typeIParam lam c (toLp 2 ![s, θ]) + v) 2) =
      fun s ↦ s + k * Real.pi / c := by
    funext s; simp [v]
  rw [hfun]; exact hlim

end

end Papers.arxiv_2605_11646

end
