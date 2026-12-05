module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A necessary condition for
   cylindrical curves in terms of curvature and torsion", arXiv:2605.13022v1,
   https://arxiv.org/abs/2605.13022v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13022.Defs
public import Papers.arxiv_2605_13022.FrenetCharacterization
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix

import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
import Papers.arxiv_2605_13022.FrenetFrame
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant

/-!
# Plane-Reflection Symmetry and Spherical Curve Limiting Laws

This module proves the reflection corollary for `\eqref{p1}` / `\eqref{eq7}` / `\eqref{e1}`
(both algebraically for arbitrary curves with negated torsion and geometrically via the plane
reflection `reflectXY`) and the classical spherical curve limiting laws `\eqref{es}` and
`\eqref{es2}`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.13022».cylindricalPsiSignODE_neg_torsion_corollary`,
  `Papers.«arxiv-2605.13022».cylindrical_neg_torsion_curve_corollary`:
  negating $\tau$ preserves `\eqref{p1}`, `\eqref{eq7}`, and `\eqref{e1}`.
- `Papers.«arxiv-2605.13022».reflectXY`, `Papers.«arxiv-2605.13022».det_reflectXY`,
  `Papers.«arxiv-2605.13022».frenetCurvature_reflectXY`,
  `Papers.«arxiv-2605.13022».frenetTorsion_reflectXY`,
  `Papers.«arxiv-2605.13022».reflectXY_preserves_cylindricalPsiSignODE`,
  `Papers.«arxiv-2605.13022».reflectXY_preserves_cylindricalElimODE`:
  plane reflection preserves cylinder inclusion and differential invariants while negating $\tau$.
- `Papers.«arxiv-2605.13022».cylindricalPsiSqODE_one_iff`,
  `Papers.«arxiv-2605.13022».cylindricalPsiSqODE_one_iff_sphericalInvariant`,
  `Papers.«arxiv-2605.13022».sphericalInvariant_eq_of_mem_sphere`,
  `Papers.«arxiv-2605.13022».spherical_frenet_ode`:
  limiting $\psi \equiv 1$ reduction and classical spherical curve equations `\eqref{es}` and
  `\eqref{es2}`.

## Source correspondence

- Reflection Corollary (`cylindrical-curve-revised.tex:338-347`):
  `cylindricalPsiSignODE_neg_torsion_corollary`, `cylindrical_neg_torsion_curve_corollary`,
  `reflectXY`, `frenetCurvature_reflectXY`, `frenetTorsion_reflectXY`,
  `reflectXY_preserves_cylindricalPsiSignODE`, `reflectXY_preserves_cylindricalElimODE`.
- Classical necessary spherical conditions `\eqref{es}`–`\eqref{es2}` and Remark at lines
  363–369 (`cylindrical-curve-revised.tex:89-95, 363-369`):
  `cylindricalPsiSqODE_one_iff`, `cylindricalPsiSqODE_one_iff_sphericalInvariant`,
  `sphericalInvariant_eq_of_mem_sphere`, `spherical_frenet_ode`.
-/

public section

open InnerProductGeometry Set
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2605_13022

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Reflection Corollary and Geometric Reflection Symmetry -/

/-- Replacing $\tau$ by $-\tau$ preserves `cylindricalPsiSignODE`. -/
theorem cylindricalPsiSignODE_neg_torsion_corollary {ρ κ κ' τ ψ ψ' : ℝ}
    (h : cylindricalPsiSignODE ρ κ κ' τ ψ ψ') :
    cylindricalPsiSignODE ρ κ κ' (-τ) ψ ψ' :=
  (cylindricalPsiSignODE_neg_torsion ρ κ κ' τ ψ ψ').mpr h

/-- Curve-level reflection symmetry: if `r'` has the same curvature $\kappa$ as `r` and
negated torsion $-\tau$ on `(c, d)`, then every solution $\psi$ of the degree-$8$ compatibility
polynomial and signed first-order ODE for `r` also satisfies them for `r'`. -/
theorem cylindrical_neg_torsion_curve_corollary {r r' : ℝ → ℝ³} {ψ : ℝ → ℝ} {ρ c d : ℝ}
    (hκ_eq : ∀ t ∈ Ioo c d, frenetCurvature r' t = frenetCurvature r t)
    (hτ_eq : ∀ t ∈ Ioo c d, frenetTorsion r' t = -frenetTorsion r t)
    (hpoly : ∀ s ∈ Ioo c d,
      (cylindricalPoly ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (frenetTorsion r s)).eval (ψ s) = 0)
    (hode : ∀ s ∈ Ioo c d,
      cylindricalPsiSignODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
        (frenetTorsion r s) (ψ s) (deriv ψ s)) :
    ∀ s ∈ Ioo c d,
      (cylindricalPoly ρ (frenetCurvature r' s) (deriv (frenetCurvature r') s)
        (frenetTorsion r' s)).eval (ψ s) = 0 ∧
      cylindricalPsiSignODE ρ (frenetCurvature r' s) (deriv (frenetCurvature r') s)
        (frenetTorsion r' s) (ψ s) (deriv ψ s) := by
  intro s hs
  have hκ_ev : frenetCurvature r' =ᶠ[nhds s] frenetCurvature r :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hκ_eq
  rw [hκ_eq s hs, hκ_ev.deriv_eq, hτ_eq s hs]
  refine ⟨?_, cylindricalPsiSignODE_neg_torsion_corollary (hode s hs)⟩
  rw [cylindricalPoly_neg_torsion]
  exact hpoly s hs

/-- Orthogonal plane reflection $(x_0, x_1, x_2) \mapsto (x_0, x_1, -x_2)$ across $x_2 = 0$. -/
noncomputable def reflectXY : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun x := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, -x.ofLp 2]
  invFun x := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, -x.ofLp 2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

@[simp] lemma reflectXY_apply_zero (x : ℝ³) : (reflectXY x).ofLp 0 = x.ofLp 0 := by rfl
@[simp] lemma reflectXY_apply_one (x : ℝ³) : (reflectXY x).ofLp 1 = x.ofLp 1 := by rfl
@[simp] lemma reflectXY_apply_two (x : ℝ³) : (reflectXY x).ofLp 2 = -x.ofLp 2 := by rfl
@[simp] lemma reflectXY_symm : reflectXY.symm = reflectXY := by rfl

/-- The plane reflection `reflectXY` has determinant $-1$. -/
theorem det_reflectXY : reflectXY.toLinearMap.det = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b reflectXY.toLinearMap, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, b]

/-- `reflectXY` reverses the orientation of the cross product:
$\sigma(u) \times \sigma(v) = -\sigma(u \times v)$. -/
theorem cross3_reflectXY (u v : ℝ³) :
    cross3 (reflectXY u) (reflectXY v) = -(reflectXY (cross3 u v)) := by
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;> ring

private lemma deriv_reflectXY_comp {f : ℝ → ℝ³} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    deriv (fun t ↦ reflectXY (f t)) s = reflectXY (deriv f s) :=
  (reflectXY.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv

private lemma contDiffAt_cross3_symm {n : ℕ∞ω} {f g : ℝ → ℝ³} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hg : ContDiffAt ℝ n g s) :
    ContDiffAt ℝ n (fun t ↦ cross3 (f t) (g t)) s := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiffAt ℝ n (fun t ↦ (cross3 (f t) (g t)).ofLp 0) s
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cross3_apply_zero (f t) (g t))
  · change ContDiffAt ℝ n (fun t ↦ (cross3 (f t) (g t)).ofLp 1) s
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cross3_apply_one (f t) (g t))
  · change ContDiffAt ℝ n (fun t ↦ (cross3 (f t) (g t)).ofLp 2) s
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ cross3_apply_two (f t) (g t))

private lemma eventually_frenet_regular_symm {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) :
    ∀ᶠ t in nhds s, ContDiffAt ℝ 3 r t ∧ deriv r t ≠ 0 ∧ curveNormalAccel r t ≠ 0 := by
  have hd1 : ContDiffAt ℝ 2 (deriv r) s := hr.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv r)) s := hd1.derivWithin (m := 1) (by norm_num)
  have hW := (contDiffAt_cross3_symm (hd1.of_le (by norm_num)) hd2).continuousAt
  have hW0 : cross3 (deriv r s) (deriv (deriv r) s) ≠ 0 := by
    rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  filter_upwards [hr.eventually (by simp), hd1.continuousAt.eventually_ne hreg,
    hW.eventually_ne hW0] with t ht3 ht_reg ht_W
  refine ⟨ht3, ht_reg, (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero ht_reg).mpr ?_⟩
  rwa [← cross3_def]

/-- `reflectXY` preserves Frenet curvature $\kappa$. -/
theorem frenetCurvature_reflectXY {r : ℝ → ℝ³} {s : ℝ} (hr : ContDiffAt ℝ 2 r s) :
    frenetCurvature (fun t ↦ reflectXY (r t)) s = frenetCurvature r s := by
  simpa using frenetCurvature_rigidMotion reflectXY.toLinearIsometry 0 hr

/-- `reflectXY` negates Frenet torsion $\tau$. -/
theorem frenetTorsion_reflectXY {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 3 r s) (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) :
    frenetTorsion (fun t ↦ reflectXY (r t)) s = -frenetTorsion r s := by
  let r' : ℝ → ℝ³ := fun t ↦ reflectXY (r t)
  have hr' : ContDiffAt ℝ 3 r' s := reflectXY.toContinuousLinearMap.contDiff.contDiffAt.comp s hr
  have hd1_ev : deriv r' =ᶠ[nhds s] fun t ↦ reflectXY (deriv r t) := by
    filter_upwards [hr.eventually (by simp)] with t ht
    exact deriv_reflectXY_comp (ht.differentiableAt (by norm_num))
  have hd1 : deriv r' s = reflectXY (deriv r s) := hd1_ev.self_of_nhds
  have hd2_ev : deriv (deriv r') =ᶠ[nhds s] fun t ↦ reflectXY (deriv (deriv r) t) := by
    filter_upwards [(hr.derivWithin (m := 2) (by norm_num)).eventually (by simp),
      hd1_ev.eventually_nhds] with t ht h1
    rw [Filter.EventuallyEq.deriv_eq h1]
    exact deriv_reflectXY_comp (ht.differentiableAt (by norm_num))
  have hd2 : deriv (deriv r') s = reflectXY (deriv (deriv r) s) := hd2_ev.self_of_nhds
  have hd3 : deriv (deriv (deriv r')) s = reflectXY (deriv (deriv (deriv r)) s) := by
    have h2 : DifferentiableAt ℝ (deriv (deriv r)) s :=
      ((hr.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    rw [hd2_ev.deriv_eq]; exact deriv_reflectXY_comp h2
  have hreg' : deriv r' s ≠ 0 := by
    rw [hd1]
    exact (map_ne_zero_iff _ reflectXY.injective).mpr hreg
  have hacc' : curveNormalAccel r' s ≠ 0 := by
    have h := curveNormalAccel_rigidMotion reflectXY.toLinearIsometry 0 (hr.of_le (by norm_num))
    have h' : curveNormalAccel r' s = reflectXY (curveNormalAccel r s) := by simpa [r'] using h
    rw [h']; exact (map_ne_zero_iff _ reflectXY.injective).mpr hacc
  rw [frenetTorsion_eq_inner_crossProduct_div hr' hreg' hacc',
    frenetTorsion_eq_inner_crossProduct_div hr hreg hacc,
    ← cross3_def, ← cross3_def, hd1, hd2, hd3, cross3_reflectXY,
    inner_neg_left, reflectXY.inner_map_map, norm_neg, reflectXY.norm_map, neg_div]

/-- `reflectXY` maps `circularCylinderAt p₀ a ρ` to
`circularCylinderAt (reflectXY p₀) (reflectXY a) ρ`. -/
theorem mem_circularCylinderAt_reflectXY (p₀ a x : ℝ³) (ρ : ℝ) :
    reflectXY x ∈ circularCylinderAt (reflectXY p₀) (reflectXY a) ρ ↔
      x ∈ circularCylinderAt p₀ a ρ := by
  simp only [mem_circularCylinderAt_iff, ← map_sub, reflectXY.norm_map, reflectXY.inner_map_map]

/-- `reflectXY` preserves `cylindricalPsiSignODE` (with reflected axis and negated $\tau$). -/
theorem reflectXY_preserves_cylindricalPsiSignODE {r : ℝ → ℝ³} {p₀ a : ℝ³} {ρ c d s : ℝ}
    (ha : ‖a‖ = 1) (hs : s ∈ Ioo c d) (hcyl : ∀ t ∈ Ioo c d, r t ∈ circularCylinderAt p₀ a ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) :
    let r' := fun t ↦ reflectXY (r t)
    cylindricalPsiSignODE ρ (frenetCurvature r' s) (deriv (frenetCurvature r') s)
      (frenetTorsion r' s) (fundamentalPsi r' (reflectXY a) s)
      (deriv (fundamentalPsi r' (reflectXY a)) s) := by
  intro r'
  refine fundamentalPsi_sign_ode_of_mem_circularCylinderAt (p₀ := reflectXY p₀)
    (by simpa [reflectXY.norm_map] using ha) hs
    (fun t ht ↦ (mem_circularCylinderAt_reflectXY p₀ a (r t) ρ).mpr (hcyl t ht)) ?_ ?_ ?_
  · exact reflectXY.toContinuousLinearMap.contDiff.contDiffOn.comp hr (fun _ _ ↦ Set.mem_univ _)
  · intro t ht
    have hrt := (hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
    rw [deriv_reflectXY_comp hrt, reflectXY.norm_map, hunit t ht]
  · rw [frenetCurvature_reflectXY ((hr.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by norm_num))]
    exact hκ

/-- `reflectXY` preserves the eliminated resultant ODE `cylindricalElimODE = 0`. -/
theorem reflectXY_preserves_cylindricalElimODE {r : ℝ → ℝ³} {s : ℝ}
    (hr : ContDiffAt ℝ 4 r s) (hreg : deriv r s ≠ 0) (hacc : curveNormalAccel r s ≠ 0) (ρ : ℝ) :
    let r' := fun t ↦ reflectXY (r t)
    cylindricalElimODE ρ (frenetCurvature r' s) (deriv (frenetCurvature r') s)
      (deriv (deriv (frenetCurvature r')) s) (frenetTorsion r' s) (deriv (frenetTorsion r') s) =
    cylindricalElimODE ρ (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (deriv (deriv (frenetCurvature r)) s) (frenetTorsion r s) (deriv (frenetTorsion r) s) := by
  intro r'
  have hκ_ev : frenetCurvature r' =ᶠ[nhds s] frenetCurvature r := by
    filter_upwards [hr.eventually (by simp)] with t ht
    exact frenetCurvature_reflectXY (ht.of_le (by norm_num))
  have hτ_ev : frenetTorsion r' =ᶠ[nhds s] fun t ↦ -frenetTorsion r t := by
    filter_upwards [eventually_frenet_regular_symm (hr.of_le (by norm_num)) hreg hacc]
      with t ⟨ht3, ht_reg, ht_acc⟩
    exact frenetTorsion_reflectXY ht3 ht_reg ht_acc
  have hκ' : deriv (frenetCurvature r') =ᶠ[nhds s] deriv (frenetCurvature r) :=
    Filter.EventuallyEq.deriv hκ_ev
  have h_neg : deriv (fun t ↦ -frenetTorsion r t) s = -deriv (frenetTorsion r) s :=
    deriv.neg (f := frenetTorsion r)
  rw [hκ_ev.self_of_nhds, hκ_ev.deriv_eq, hκ'.deriv_eq, hτ_ev.self_of_nhds, hτ_ev.deriv_eq,
    h_neg, cylindricalElimODE_neg_torsion]

/-! ### Classical Spherical Curve Limit (`\eqref{es}` and `\eqref{es2}`) -/

/-- Limiting value $\psi \equiv 1$ in `cylindricalPsiSqODE` yields the spherical relation
$(\kappa')^2 = \kappa^2 \tau^2 (\rho^2 \kappa^2 - 1)$. -/
theorem cylindricalPsiSqODE_one_iff (ρ κ κ' τ : ℝ) :
    cylindricalPsiSqODE ρ κ κ' τ 1 0 ↔ κ' ^ 2 = κ ^ 2 * τ ^ 2 * (ρ ^ 2 * κ ^ 2 - 1) := by
  rw [cylindricalPsiSqODE_def]; constructor <;> intro h <;> linarith

/-- Equivalence between `cylindricalPsiSqODE ρ κ κ' τ 1 0` and `sphericalInvariant κ κ' τ = ρ ^ 2`
for $\kappa \neq 0, \tau \neq 0$. -/
theorem cylindricalPsiSqODE_one_iff_sphericalInvariant {ρ κ κ' τ : ℝ} (hκ : κ ≠ 0) (hτ : τ ≠ 0) :
    cylindricalPsiSqODE ρ κ κ' τ 1 0 ↔ sphericalInvariant κ κ' τ = ρ ^ 2 := by
  rw [cylindricalPsiSqODE_one_iff, sphericalInvariant_def]
  constructor <;> intro h
  · field_simp [hκ, hτ]; linarith
  · have h1 : (1 / κ ^ 2 + (κ' / (κ ^ 2 * τ)) ^ 2) * (κ ^ 4 * τ ^ 2) =
        ρ ^ 2 * (κ ^ 4 * τ ^ 2) := by rw [h]
    have h2 : (1 / κ ^ 2 + (κ' / (κ ^ 2 * τ)) ^ 2) * (κ ^ 4 * τ ^ 2) =
        κ ^ 2 * τ ^ 2 + κ' ^ 2 := by field_simp [hκ, hτ]
    linarith

private lemma mem_sphere_frenet_coeffs {r : ℝ → ℝ³} {c₀ : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hsph : ∀ t ∈ Ioo c d, ‖r t - c₀‖ = ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) (hτ : frenetTorsion r s ≠ 0) :
    ⟪r s - c₀, curveTangent r s⟫ = 0 ∧
      ⟪r s - c₀, principalNormal r s⟫ = -(1 / frenetCurvature r s) ∧
      ⟪r s - c₀, curveBinormal r s⟫ =
        deriv (frenetCurvature r) s / (frenetCurvature r s ^ 2 * frenetTorsion r s) := by
  have ht_orth : ∀ t ∈ Ioo c d, ⟪r t - c₀, curveTangent r t⟫ = 0 := fun t ht ↦ by
    have hrt : DifferentiableAt ℝ r t :=
      (hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
    have hsq := HasDerivAt.norm_sq (HasDerivAt.sub_const c₀ hrt.hasDerivAt)
    have hev : (fun u ↦ ‖r u - c₀‖ ^ 2) =ᶠ[nhds t] fun _ ↦ ρ ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu; rw [hsph u hu]
    have h0 := hsq.unique ((hasDerivAt_const t (ρ ^ 2)).congr_of_eventuallyEq hev)
    have hdt : deriv r t = curveTangent r t := by
      rw [curveTangent_def, hunit t ht, inv_one, one_smul]
    rw [hdt] at h0; linarith
  have hn_eq : ∀ t ∈ Ioo c d, 0 < frenetCurvature r t →
      ⟪r t - c₀, principalNormal r t⟫ = -(1 / frenetCurvature r t) := fun t ht hκt ↦ by
    have hrt : ContDiffAt ℝ 2 r t := (hr.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by norm_num)
    have hreg : deriv r t ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit t ht]; exact one_ne_zero)
    have h1 := HasDerivAt.inner ℝ
      (HasDerivAt.sub_const c₀ (hrt.differentiableAt (by norm_num)).hasDerivAt)
      (hasDerivAt_curveTangent hrt hreg)
    have hev : (fun u ↦ ⟪r u - c₀, curveTangent r u⟫) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu; exact ht_orth u hu
    have h0 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    have hdt : deriv r t = curveTangent r t := by
      rw [curveTangent_def, hunit t ht, inv_one, one_smul]
    rw [hdt, real_inner_self_eq_norm_sq, norm_curveTangent hreg, one_pow,
      real_inner_smul_right] at h0
    field_simp [hκt.ne']; linarith
  have hrs : ContDiffAt ℝ 3 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hus_ev : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hunit
  have hκ_has := hasDerivAt_frenetCurvature hrs hus_ev hκ
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hN := HasDerivAt.inner ℝ
    (HasDerivAt.sub_const c₀ (hrs.differentiableAt (by norm_num)).hasDerivAt)
    (hasDerivAt_principalNormal hrs hreg hacc)
  have hinv : HasDerivAt (fun t ↦ -(1 / frenetCurvature r t))
      (deriv (frenetCurvature r) s / frenetCurvature r s ^ 2) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).div hκ_has hκ.ne').neg.congr_deriv ?_
    ring
  have hev_n : (fun t ↦ ⟪r t - c₀, principalNormal r t⟫) =ᶠ[nhds s]
      fun t ↦ -(1 / frenetCurvature r t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs, hκ_has.continuousAt.eventually (lt_mem_nhds hκ)]
      with t ht hκt
    exact hn_eq t ht hκt
  have hderiv_n := (hN.congr_of_eventuallyEq hev_n.symm).unique hinv
  have hdt : deriv r s = curveTangent r s := by
    rw [curveTangent_def, hunit s hs, inv_one, one_smul]
  rw [hdt, inner_curveTangent_principalNormal, add_zero, norm_curveTangent hreg, one_mul, one_mul,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, ht_orth s hs,
    mul_zero, zero_add] at hderiv_n
  refine ⟨ht_orth s hs, hn_eq s hs hκ, ?_⟩
  field_simp [hκ.ne'] at hderiv_n
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hκ.ne') hτ)]
  linarith

/-- Classical spherical curve invariant: for a $C^3$ unit-speed curve on a sphere of radius
$\rho$ with $\kappa > 0$ and $\tau \neq 0$,
$\frac{1}{\kappa^2} + \left(\frac{\kappa'}{\kappa^2 \tau}\right)^2 = \rho^2$. -/
theorem sphericalInvariant_eq_of_mem_sphere {r : ℝ → ℝ³} {c₀ : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hsph : ∀ t ∈ Ioo c d, ‖r t - c₀‖ = ρ)
    (hr : ContDiffOn ℝ 3 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) (hτ : frenetTorsion r s ≠ 0) :
    sphericalInvariant (frenetCurvature r s) (deriv (frenetCurvature r) s)
      (frenetTorsion r s) = ρ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  obtain ⟨ht0, hn0, hb0⟩ := mem_sphere_frenet_coeffs hs hsph hr hunit hκ hτ
  have hexp := hf.eq_inner_smul_add (r s - c₀)
  rw [real_inner_comm] at ht0 hn0 hb0
  rw [ht0, hn0, hb0, zero_smul, zero_add] at hexp
  have hnorm : ‖r s - c₀‖ ^ 2 = ρ ^ 2 := by rw [hsph s hs]
  rw [← hnorm, hexp, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_n_n, hf.inner_b_b, hf.inner_n_b, hf.inner_b_n, sphericalInvariant_def]
  ring

/-- Classical spherical curve second-order ODE:
$\frac{\tau}{\kappa} - \left(\frac{\kappa'}{\kappa^2 \tau}\right)' = 0$. -/
theorem spherical_frenet_ode {r : ℝ → ℝ³} {c₀ : ℝ³} {ρ c d s : ℝ}
    (hs : s ∈ Ioo c d) (hsph : ∀ t ∈ Ioo c d, ‖r t - c₀‖ = ρ)
    (hr : ContDiffOn ℝ 4 r (Ioo c d)) (hunit : ∀ t ∈ Ioo c d, ‖deriv r t‖ = 1)
    (hκ : 0 < frenetCurvature r s) (hτ : frenetTorsion r s ≠ 0) :
    frenetTorsion r s / frenetCurvature r s -
      deriv (fun t ↦ deriv (frenetCurvature r) t /
        (frenetCurvature r t ^ 2 * frenetTorsion r t)) s = 0 := by
  have hrs : ContDiffAt ℝ 4 r s := hr.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hrs3 : ContDiffAt ℝ 3 r s := hrs.of_le (by norm_num)
  have hus_ev : ∀ᶠ t in nhds s, ‖deriv r t‖ = 1 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hunit
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hκ_cont := (hasDerivAt_frenetCurvature hrs3 hus_ev hκ).continuousAt
  have hτ_cont := continuousAt_frenetTorsion hrs3 hreg hacc
  obtain ⟨_, hn0, _⟩ := mem_sphere_frenet_coeffs hs hsph (hr.of_le (by norm_num)) hunit hκ hτ
  have hev : (fun t ↦ ⟪r t - c₀, curveBinormal r t⟫) =ᶠ[nhds s]
      fun t ↦ deriv (frenetCurvature r) t / (frenetCurvature r t ^ 2 * frenetTorsion r t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs, hκ_cont.eventually (lt_mem_nhds hκ),
      hτ_cont.eventually_ne hτ] with t ht hκt hτt
    exact (mem_sphere_frenet_coeffs ht hsph (hr.of_le (by norm_num)) hunit hκt hτt).2.2
  have hB := HasDerivAt.inner ℝ
    (HasDerivAt.sub_const c₀ (hrs.differentiableAt (by norm_num)).hasDerivAt)
    (hasDerivAt_curveBinormal hrs3 hreg hacc)
  have hdt : deriv r s = curveTangent r s := by
    rw [curveTangent_def, hunit s hs, inv_one, one_smul]
  have hderiv_val : HasDerivAt
      (fun t ↦ deriv (frenetCurvature r) t / (frenetCurvature r t ^ 2 * frenetTorsion r t))
      (frenetTorsion r s / frenetCurvature r s) s := by
    refine (hB.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [hdt, inner_curveTangent_curveBinormal, add_zero, norm_curveTangent hreg, one_mul,
      real_inner_smul_right, hn0]
    ring
  rw [hderiv_val.deriv, sub_self]

end Papers.arxiv_2605_13022
