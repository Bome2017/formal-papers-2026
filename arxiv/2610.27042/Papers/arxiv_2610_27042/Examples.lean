module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_27042.Algebra
public import Papers.arxiv_2610_27042.Hodograph
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.SimplyConnected

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalii Shpakivskyi, "Hypercomplex Method
   for Solving Nonlinear PDEs", arXiv:2610.27042, https://arxiv.org/abs/2610.27042. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_27042/README.md.
-/

/-!
# Concrete Examples and Non-Degenerate Domain Witnesses

This module formalizes Sections 5, 6, and 7 of Vitalii Shpakivskyi's paper *Hypercomplex Method
for Solving Nonlinear PDEs* (`arXiv:2610.27042`), together with explicit joint non-vacuity
witnesses for Theorems 2–5, the Remark after Theorem 2, and Corollary 1 on genuine non-degenerate
monogenic pairs and simply connected domains:

1. **Section 5 (Example 1, $A(u) = u, B(u) = 0$):**
   - Specialization of the nonlinear Cauchy–Riemann system ($u_y = u v_x$, $v_y = u_x$), the
     nonlinear PDE ($u u_{yy} = u^2 u_{xx} + u_y^2$), its normalized form, and the linear hodograph
     PDE ($y_{vv} = u y_{uu} + y_u$).
   - **Case 1.1:** $y(u, v) = \ln u$ on $\{u > 0\}$, potential $x(u, v) = v$, Jacobian
     $K = -1/u \neq 0$, explicit inverse $u(x, y) = e^y$, $v(x, y) = x$ solving both the
     nonlinear Cauchy–Riemann system and the normalized nonlinear PDE on all of $\mathbb{R}^2$.
   - **Case 1.2:** $y(u, v) = v^2 + 2u$, potential $x(u, v) = 2uv$, Jacobian
     $K = 4(v^2 - u)$, and the implicit cubic relation $v^3 - yv + x = 0$ when $v \neq 0$ and
     $u = x / (2v)$, together with existence of local monogenic/PDE-solving inverses on open
     simply connected domains avoiding $v^2 = u$.
2. **Section 6 (Example 2, $A(u) = 1, B(u) = u$):**
   - Specialization of the nonlinear PDE ($u_{yy} = u_{xx} + u u_{xy} + u_x u_y$) and linear
     hodograph PDE ($y_{vv} = y_{uu} + u y_{uv}$).
   - **Case 2.1:** $y(u, v) = u^2 + v^2$, potential $x(u, v) = 2uv - \frac{2}{3} u^3$, Jacobian
     $K = 4(v^2 - u^2 v - u^2)$, and the implicit equation $4 u^2 y = 4 u^4 + (x + \frac{2}{3}
     u^3)^2$, together with a local inverse witness at $(u_0, v_0) = (0, 1)$.
   - **Case 2.2:** $y(u, v) = u^3 - 6uv$, potential $x(u, v) = 3 u^2 v - 3 v^2 - \frac{3}{4} u^4
     - 3 u^2$, Jacobian $K = 9(u^4 + 4 u^2 - 4 v^2)$, and the implicit equation
     $12 u^2 x + 4 u^6 + 36 u^4 + 4 u^3 y + y^2 = 0$ for $u \neq 0$.
3. **Section 7 (Example 3, $A(u) = 1, B(u) = u^2$):**
   - Specialization of the nonlinear PDE ($u_{yy} = u_{xx} + u^2 u_{xy} + 2u u_x u_y$) and
     linear hodograph PDE ($y_{vv} = y_{uu} + u^2 y_{uv}$).
   - Solution $y(u, v) = uv - \frac{1}{12} u^4$, potential
     $x(u, v) = \frac{1}{2} v^2 - \frac{1}{3} u^3 v + \frac{1}{2} u^2 + \frac{1}{18} u^6$,
     Jacobian $K = u^2 - v^2 - \frac{1}{3} u^3 v + \frac{2}{9} u^6$, and the implicit octic
     $u^8 - 8 u^4 y + 16 u^4 + 16 y^2 - 32 u^2 x = 0$ for $u \neq 0$, plus a local inverse witness
     at $(u_0, v_0) = (1, 0)$.

## Main declarations

- `Papers.arxiv_2610_27042.example1_cr_and_pde_iff`: Example 1 system & PDE specializations.
- `Papers.arxiv_2610_27042.example1_case1_linearPde`,
  `Papers.arxiv_2610_27042.example1_case1_hodograph_and_monogenic`: Case 1.1 verification.
- `Papers.arxiv_2610_27042.example1_case2_hodograph_and_cubic`,
  `Papers.arxiv_2610_27042.example1_case2_local_monogenic`: Case 1.2 verification.
- `Papers.arxiv_2610_27042.example2_pde_iff`,
  `Papers.arxiv_2610_27042.example2_case1_hodograph_and_implicit`,
  `Papers.arxiv_2610_27042.example2_case1_local_monogenic`,
  `Papers.arxiv_2610_27042.example2_case2_hodograph_and_implicit`,
  `Papers.arxiv_2610_27042.example2_case2_local_monogenic`: Example 2 verifications.
- `Papers.arxiv_2610_27042.example3_pde_iff`,
  `Papers.arxiv_2610_27042.example3_hodograph_and_implicit`,
  `Papers.arxiv_2610_27042.example3_local_monogenic`: Example 3 verifications.
- `Papers.arxiv_2610_27042.nonvacuity_theorems_2_to_5_and_corollary1`: explicit non-degenerate
  witnesses inhabiting all hypotheses of Theorems 2–5, Remark, and Corollary 1.

## Source correspondence

- Section 5, Cases 1.1 & 1.2:
  `example1_cr_and_pde_iff`, `example1_case1_linearPde`,
  `example1_case1_hodograph_and_monogenic`, `example1_case2_hodograph_and_cubic`,
  `example1_case2_local_monogenic`.
- Section 6, Cases 2.1 & 2.2:
  `example2_pde_iff`, `example2_case1_hodograph_and_implicit`, `example2_case1_local_monogenic`,
  `example2_case2_hodograph_and_implicit`, `example2_case2_local_monogenic`.
- Section 7:
  `example3_pde_iff`, `example3_hodograph_and_implicit`, `example3_local_monogenic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27042

open Set
open scoped Topology

/-! ### Part 1: Private Derivative Computation Helpers for Polynomial & Logarithmic Examples -/

private lemma partialX_prod_fst (p : ℝ × ℝ) : partialX Prod.fst p = 1 := by
  rw [partialX_def, hasFDerivAt_fst.fderiv]
  rfl

private lemma partialY_prod_fst (p : ℝ × ℝ) : partialY Prod.fst p = 0 := by
  rw [partialY_def, hasFDerivAt_fst.fderiv]
  rfl

private lemma partialX_prod_snd (p : ℝ × ℝ) : partialX Prod.snd p = 0 := by
  rw [partialX_def, hasFDerivAt_snd.fderiv]
  rfl

private lemma partialY_prod_snd (p : ℝ × ℝ) : partialY Prod.snd p = 1 := by
  rw [partialY_def, hasFDerivAt_snd.fderiv]
  rfl

private lemma isSimplyConnected_halfPlane :
    IsSimplyConnected (Complex.equivRealProdCLM ⁻¹' {q : ℝ × ℝ | 0 < q.1}) := by
  have hconv : Convex ℝ (Complex.equivRealProdCLM ⁻¹' {q : ℝ × ℝ | 0 < q.1}) := by
    simpa [Set.preimage, Complex.equivRealProdCLM_apply] using convex_halfSpace_re_gt 0
  exact hconv.isSimplyConnected ⟨(1 : ℂ), by simp⟩

private lemma partialX_eq_at_of_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {u : ℝ → ℝ} {df : ℝ}
    (hf : DifferentiableAt ℝ f p) (hu : HasDerivAt u df p.1)
    (hfun : ∀ t : ℝ, f (t, p.2) = u t) :
    partialX f p = df := by
  rw [partialX_eq_deriv_slice hf,
    (hu.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)).deriv]

private lemma partialY_eq_at_of_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {u : ℝ → ℝ} {df : ℝ}
    (hf : DifferentiableAt ℝ f p) (hu : HasDerivAt u df p.2)
    (hfun : ∀ t : ℝ, f (p.1, t) = u t) :
    partialY f p = df := by
  rw [partialY_eq_deriv_slice hf,
    (hu.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)).deriv]

private lemma partialX_linear_fst (a : ℝ) (q : ℝ × ℝ) :
    partialX (fun r : ℝ × ℝ ↦ a * r.1) q = a := by
  have h : HasFDerivAt (fun r : ℝ × ℝ ↦ a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    simpa using hasFDerivAt_fst.const_mul a
  rw [partialX_def, h.fderiv]
  simp

private lemma partialY_linear_fst (a : ℝ) (q : ℝ × ℝ) :
    partialY (fun r : ℝ × ℝ ↦ a * r.1) q = 0 := by
  have h : HasFDerivAt (fun r : ℝ × ℝ ↦ a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    simpa using hasFDerivAt_fst.const_mul a
  rw [partialY_def, h.fderiv]
  simp

private lemma partialY_linear_snd (a : ℝ) (q : ℝ × ℝ) :
    partialY (fun r : ℝ × ℝ ↦ a * r.2) q = a := by
  have h : HasFDerivAt (fun r : ℝ × ℝ ↦ a * r.2) (a • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa using hasFDerivAt_snd.const_mul a
  rw [partialY_def, h.fderiv]
  simp

private lemma hasDerivAt_poly_sub {f g : ℝ → ℝ} {x df dg : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t ↦ f t - g t) (df - dg) x :=
  hf.sub hg

private lemma hasDerivAt_poly_add {f g : ℝ → ℝ} {x df dg : ℝ}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t ↦ f t + g t) (df + dg) x :=
  hf.add hg

/-! ### Part 2: Section 5 — Example 1 ($A(u) = u, B(u) = 0$) -/

section Example1

/-- Specialization of the nonlinear Cauchy–Riemann system, nonlinear PDE, normalized PDE, and
linear hodograph PDE when $A(u) = u$ and $B(u) = 0$. -/
theorem example1_cr_and_pde_iff (u v y : ℝ × ℝ → ℝ) (D Ω : Set (ℝ × ℝ)) :
    (IsMonogenicOn (fun t ↦ t) (fun _ ↦ 0) u v D ↔
      ContDiffOn ℝ 2 u D ∧ ContDiffOn ℝ 2 v D ∧
        ∀ p ∈ D, partialY u p = u p * partialX v p ∧ partialY v p = partialX u p) ∧
    (SolvesNonlinearPde (fun t ↦ t) (fun _ ↦ 0) u D ↔
      ∀ p ∈ D, u p * partialYY u p = (u p) ^ 2 * partialXX u p + (partialY u p) ^ 2) ∧
    (SolvesNormalizedNonlinearPde (fun t ↦ t) (fun _ ↦ 0) u D ↔
      ∀ p ∈ D, u p ≠ 0 ∧ partialYY u p = u p * partialXX u p + (partialY u p) ^ 2 / u p) ∧
    (SolvesLinearHodographPde (fun t ↦ t) (fun _ ↦ 0) y Ω ↔
      ∀ q ∈ Ω, partialYY y q = q.1 * partialXX y q + partialX y q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isMonogenicOn_iff_cauchyRiemann]
    simp
  · simp [solvesNonlinearPde_iff]
  · simp only [solvesNormalizedNonlinearPde_iff, deriv_id'', deriv_const', zero_mul, one_div]
    refine forall₂_congr fun p _ ↦ and_congr Iff.rfl ?_
    ring_nf
  · simp [solvesLinearHodographPde_iff]

/-- On $\Omega = \{(u, v) : u > 0\}$, the half-plane $\Omega$ is open and simply connected (as
a complex preimage under `Complex.equivRealProdCLM`), and $y(u, v) = \ln u$ is $C^2$ on $\Omega$
and solves `SolvesLinearHodographPde (fun t ↦ t) (fun _ ↦ 0) y Ω` ($y_{vv} = u y_{uu} + y_u$). -/
theorem example1_case1_linearPde :
    let Ω : Set (ℝ × ℝ) := {q | 0 < q.1}
    let y : ℝ × ℝ → ℝ := fun q ↦ Real.log q.1
    IsOpen Ω ∧
    IsSimplyConnected (Complex.equivRealProdCLM ⁻¹' Ω) ∧
    ContDiffOn ℝ 2 y Ω ∧
    SolvesLinearHodographPde (fun t ↦ t) (fun _ ↦ 0) y Ω := by
  intro Ω y
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_fst
  have hy_cd : ContDiffOn ℝ 2 y Ω := by
    have hfst : ContDiffOn ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) Ω := contDiff_fst.contDiffOn
    exact hfst.log fun q hq ↦ ne_of_gt hq
  refine ⟨hΩ, isSimplyConnected_halfPlane, hy_cd, fun q hq ↦ ?_⟩
  have hq0 : q.1 ≠ 0 := ne_of_gt hq
  have hy_at : ∀ r ∈ Ω, HasFDerivAt y ((r.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) r := by
    intro r hr
    exact (Real.hasDerivAt_log (ne_of_gt hr)).comp_hasFDerivAt r hasFDerivAt_fst
  have hyx_eq : EqOn (partialX y) (fun r ↦ (r.1)⁻¹) Ω := fun r hr ↦ by
    rw [partialX_def, (hy_at r hr).fderiv]
    simp
  have hyy_eq : EqOn (partialY y) (fun _ ↦ 0) Ω := fun r hr ↦ by
    rw [partialY_def, (hy_at r hr).fderiv]
    simp
  have hyx_val : partialX y q = (q.1)⁻¹ := hyx_eq hq
  have hyxx_val : partialXX y q = -(q.1 ^ 2)⁻¹ := by
    rw [partialXX_def, partialX_congr_on hΩ hyx_eq hq]
    have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      hasFDerivAt_fst
    have hinv : HasFDerivAt (fun r : ℝ × ℝ ↦ (r.1)⁻¹)
        ((-(q.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have hsub := (hasDerivAt_inv hq0).comp_hasFDerivAt q hfst
      simpa [Function.comp_def, div_eq_mul_inv] using hsub
    rw [partialX_def, hinv.fderiv]
    simp
  have hyyy_val : partialYY y q = 0 := by
    rw [partialYY_def, partialY_congr_on hΩ hyy_eq hq, partialY_def,
      (hasFDerivAt_const (0 : ℝ) q).fderiv]
    simp
  dsimp only
  rw [hyyy_val, hyxx_val, hyx_val, deriv_id'']
  field_simp [hq0]
  ring

/-- For $A(u) = u, B(u) = 0$ on $\Omega = \{u > 0\}$, taking $x(u, v) = v$ and $y(u, v) = \ln u$
solves `SolvesHodographCR`, has Jacobian $K = -1/u \neq 0$, and its global inverse
$u(x, y) = e^y$, $v(x, y) = x$ is monogenic on all of $\mathbb{R}^2$ and satisfies both
`SolvesNonlinearPde` and `SolvesNormalizedNonlinearPde`. -/
theorem example1_case1_hodograph_and_monogenic :
    let A : ℝ → ℝ := fun t ↦ t
    let B : ℝ → ℝ := fun _ ↦ 0
    let Ω : Set (ℝ × ℝ) := {q | 0 < q.1}
    let x : ℝ × ℝ → ℝ := fun q ↦ q.2
    let y : ℝ × ℝ → ℝ := fun q ↦ Real.log q.1
    let u : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.2
    let v : ℝ × ℝ → ℝ := fun p ↦ p.1
    SolvesHodographCR A B x y Ω ∧
    (∀ q ∈ Ω, jacobianDet x y q = -(q.1)⁻¹ ∧ jacobianDet x y q ≠ 0) ∧
    (∀ q ∈ Ω, u (x q, y q) = q.1 ∧ v (x q, y q) = q.2) ∧
    (∀ p : ℝ × ℝ, (u p, v p) ∈ Ω ∧ x (u p, v p) = p.1 ∧ y (u p, v p) = p.2) ∧
    IsMonogenicOn A B u v univ ∧
    SolvesNonlinearPde A B u univ ∧
    SolvesNormalizedNonlinearPde A B u univ := by
  intro A B Ω x y u v
  have hy_at : ∀ q ∈ Ω, HasFDerivAt y ((q.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    intro q hq
    exact (Real.hasDerivAt_log (ne_of_gt hq)).comp_hasFDerivAt q hasFDerivAt_fst
  have hhod : SolvesHodographCR A B x y Ω := fun q hq ↦ by
    have hpos : 0 < q.1 := hq
    rw [partialY_prod_snd, partialX_prod_snd, partialX_def, partialY_def, (hy_at q hq).fderiv]
    simp [A, B, mul_inv_cancel₀ (ne_of_gt hpos)]
  have hK : ∀ q ∈ Ω, jacobianDet x y q = -(q.1)⁻¹ ∧ jacobianDet x y q ≠ 0 := fun q hq ↦ by
    have hpos : 0 < q.1 := hq
    rw [jacobianDet_def, partialX_prod_snd, partialY_prod_snd, partialX_def, partialY_def,
      (hy_at q hq).fderiv]
    simp [ne_of_gt hpos]
  have hinv₁ : ∀ q ∈ Ω, u (x q, y q) = q.1 ∧ v (x q, y q) = q.2 := fun q hq ↦
    ⟨Real.exp_log hq, rfl⟩
  have hinv₂ : ∀ p : ℝ × ℝ, (u p, v p) ∈ Ω ∧ x (u p, v p) = p.1 ∧ y (u p, v p) = p.2 :=
    fun p ↦ ⟨Real.exp_pos p.2, rfl, Real.log_exp p.2⟩
  have hu2 : ContDiffOn ℝ 2 u univ := (by fun_prop : ContDiff ℝ 2 u).contDiffOn
  have hv2 : ContDiffOn ℝ 2 v univ := (by fun_prop : ContDiff ℝ 2 v).contDiffOn
  have hmon : IsMonogenicOn A B u v univ := by
    rw [isMonogenicOn_iff_cauchyRiemann]
    refine ⟨hu2, hv2, fun p _ ↦ ?_⟩
    have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have hdu : HasFDerivAt u (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h := (Real.hasDerivAt_exp p.2).comp_hasFDerivAt p hsnd
      simpa [Function.comp_def, u] using h
    have hdv : HasFDerivAt v (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p)
    rw [partialY_def, partialY_def, partialX_def, partialX_def, hdu.fderiv, hdv.fderiv]
    simp [A, B, u, mul_comm]
  have hA : ContDiffOn ℝ 1 A univ := contDiff_id.contDiffOn
  have hB : ContDiffOn ℝ 1 B univ := contDiff_const.contDiffOn
  have hpde : SolvesNonlinearPde A B u univ :=
    solvesNonlinearPde_of_isMonogenicOn isOpen_univ isOpen_univ hA hB (mapsTo_univ u univ) hmon
  have hpde_n : SolvesNormalizedNonlinearPde A B u univ :=
    solvesNormalizedNonlinearPde_of_isMonogenicOn isOpen_univ isOpen_univ hA hB
      (mapsTo_univ u univ) hmon fun p _ ↦ by simp [A, u, Real.exp_ne_zero]
  exact ⟨hhod, hK, hinv₁, hinv₂, hmon, hpde, hpde_n⟩

/-- For $A(u) = u, B(u) = 0$, $y(u, v) = v^2 + 2u$, and $x(u, v) = 2uv$:
1. $y$ is $C^2$ and satisfies `SolvesLinearHodographPde` on $\mathbb{R}^2$,
2. $(x, y)$ satisfies `SolvesHodographCR A B x y univ`,
3. the Jacobian is $K(u, v) = 4(v^2 - u)$,
4. eliminating $u = x/(2v)$ when $v \neq 0$ produces the cubic equation $v^3 - yv + x = 0$. -/
theorem example1_case2_hodograph_and_cubic :
    let A : ℝ → ℝ := fun t ↦ t
    let B : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ × ℝ → ℝ := fun q ↦ 2 * q.1 * q.2
    let y : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 + 2 * q.1
    ContDiffOn ℝ 2 y univ ∧
    SolvesLinearHodographPde A B y univ ∧
    SolvesHodographCR A B x y univ ∧
    (∀ q : ℝ × ℝ, jacobianDet x y q = 4 * (q.2 ^ 2 - q.1)) ∧
    (∀ u v x₀ y₀ : ℝ, x₀ = 2 * u * v → y₀ = v ^ 2 + 2 * u → v ≠ 0 →
      u = x₀ / (2 * v) ∧ v ^ 3 - y₀ * v + x₀ = 0) := by
  intro A B x y
  have hy_cd : ContDiffOn ℝ 2 y univ := (by fun_prop : ContDiff ℝ 2 y).contDiffOn
  have hyx_eq : partialX y = fun _ ↦ 2 := funext fun q ↦ by
    rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_add (hasDerivAt_const q.1 (q.2 ^ 2)) ((hasDerivAt_id q.1).const_mul 2))
      (fun _ ↦ rfl)]
    ring
  have hyy_eq : partialY y = fun q ↦ 2 * q.2 := funext fun q ↦ by
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_add (hasDerivAt_pow 2 q.2) (hasDerivAt_const q.2 (2 * q.1)))
      (fun _ ↦ rfl)]
    ring
  have hxx_eq : partialX x = fun q ↦ 2 * q.2 := funext fun q ↦ by
    rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
      (((hasDerivAt_id q.1).const_mul 2).mul_const q.2) (fun _ ↦ rfl)]
    ring
  have hxy_eq : partialY x = fun q ↦ 2 * q.1 := funext fun q ↦ by
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
      ((hasDerivAt_id q.2).const_mul (2 * q.1)) (fun _ ↦ rfl)]
    ring
  have hpde : SolvesLinearHodographPde A B y univ := fun q _ ↦ by
    rw [partialYY_def, partialXX_def, hyy_eq, hyx_eq, partialX_def,
      (hasFDerivAt_const (2 : ℝ) q).fderiv, partialY_linear_snd, deriv_id'']
    simp [A, B]
  have hhod : SolvesHodographCR A B x y univ := fun q _ ↦ by
    rw [hxy_eq, hxx_eq, hyx_eq, hyy_eq]
    simp [A, B, mul_comm]
  have hK : ∀ q : ℝ × ℝ, jacobianDet x y q = 4 * (q.2 ^ 2 - q.1) := fun q ↦ by
    rw [jacobianDet_def, hxx_eq, hxy_eq, hyx_eq, hyy_eq]
    ring
  have hcubic : ∀ u v x₀ y₀ : ℝ, x₀ = 2 * u * v → y₀ = v ^ 2 + 2 * u → v ≠ 0 →
      u = x₀ / (2 * v) ∧ v ^ 3 - y₀ * v + x₀ = 0 := by
    intro u v x₀ y₀ hx hy hv
    refine ⟨?_, ?_⟩
    · field_simp [hv]; linarith
    · subst hx hy; ring
  exact ⟨hy_cd, hpde, hhod, hK, hcubic⟩

private lemma local_monogenic_and_pde_of_hodographCR
    {A B : ℝ → ℝ} {x y : ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ}
    (hA : ContDiffOn ℝ 1 A univ) (hB : ContDiffOn ℝ 1 B univ)
    (hx : ContDiffOn ℝ 2 x univ) (hy : ContDiffOn ℝ 2 y univ)
    (hhod : SolvesHodographCR A B x y univ)
    (hK0 : jacobianDet x y q₀ ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Ψ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (x q, y q)) ∧
      q₀ ∈ Ψ.source ∧
      ContDiffOn ℝ 2 Ψ.symm Ψ.target ∧
      IsMonogenicOn A B (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
      SolvesNonlinearPde A B (fun p ↦ (Ψ.symm p).1) Ψ.target := by
  obtain ⟨Ψ, hΨ_eq, hq₀_src, _, hsymm_cd, hK_src, hpart⟩ :=
    exists_c2_inverse_and_partial_eq isOpen_univ (mem_univ q₀) hx hy hK0
  let u : ℝ × ℝ → ℝ := fun p ↦ (Ψ.symm p).1
  let v : ℝ × ℝ → ℝ := fun p ↦ (Ψ.symm p).2
  have hu2 : ContDiffOn ℝ 2 u Ψ.target := contDiff_fst.comp_contDiffOn hsymm_cd
  have hv2 : ContDiffOn ℝ 2 v Ψ.target := contDiff_snd.comp_contDiffOn hsymm_cd
  have hcr : ∀ p ∈ Ψ.target, partialY u p = A (u p) * partialX v p ∧
      partialY v p = partialX u p + B (u p) * partialX v p := by
    intro p hp
    let r := Ψ.symm p
    have hr : r ∈ Ψ.source := Ψ.map_target hp
    have hKr : jacobianDet x y r ≠ 0 := hK_src r hr
    have hr_fst : u p = r.1 := rfl
    rcases hpart p hp with ⟨hux, huy, hvx, hvy⟩
    rcases hhod r (mem_univ r) with ⟨hxv, hxu⟩
    refine ⟨?_, ?_⟩
    · rw [huy, hvx, hxv, hr_fst]
      field_simp [hKr]
      ring
    · rw [hvy, hux, hvx, hxu, hr_fst]
      field_simp [hKr]
      ring
  have hmon : IsMonogenicOn A B u v Ψ.target :=
    isMonogenicOn_iff_cauchyRiemann.mpr ⟨hu2, hv2, hcr⟩
  have hpde_nl : SolvesNonlinearPde A B u Ψ.target :=
    solvesNonlinearPde_of_isMonogenicOn Ψ.open_target isOpen_univ hA hB (mapsTo_univ u _) hmon
  exact ⟨Ψ, hΨ_eq, hq₀_src, hsymm_cd, hmon, hpde_nl⟩

/-- Near any point $q_0 = (u_0, v_0)$ with $v_0^2 \neq u_0$, the hodograph map
$(u, v) \mapsto (2uv, v^2 + 2u)$ admits a $C^2$ local inverse $(u, v)$ solving the nonlinear
Cauchy–Riemann system (`IsMonogenicOn`) and nonlinear PDE `SolvesNonlinearPde` for
$A(u) = u, B(u) = 0$. -/
theorem example1_case2_local_monogenic {q₀ : ℝ × ℝ} (hq₀ : q₀.2 ^ 2 ≠ q₀.1) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Ψ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (2 * q.1 * q.2, q.2 ^ 2 + 2 * q.1)) ∧
      q₀ ∈ Ψ.source ∧
      ContDiffOn ℝ 2 Ψ.symm Ψ.target ∧
      IsMonogenicOn (fun t ↦ t) (fun _ ↦ 0)
        (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
      SolvesNonlinearPde (fun t ↦ t) (fun _ ↦ 0) (fun p ↦ (Ψ.symm p).1) Ψ.target := by
  obtain ⟨hy_cd, _, hhod, hK, _⟩ := example1_case2_hodograph_and_cubic
  have hK0 : jacobianDet (fun q ↦ 2 * q.1 * q.2) (fun q ↦ q.2 ^ 2 + 2 * q.1) q₀ ≠ 0 := by
    rw [hK q₀]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hq₀)
  have hx_cd : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ 2 * q.1 * q.2) univ := by fun_prop
  exact local_monogenic_and_pde_of_hodographCR
    contDiff_id.contDiffOn contDiff_const.contDiffOn hx_cd hy_cd hhod hK0

end Example1

/-! ### Part 3: Section 6 — Example 2 ($A(u) = 1, B(u) = u$) -/

section Example2

/-- Specialization of the normalized nonlinear PDE and linear hodograph PDE for
$A(u) = 1, B(u) = u$. -/
theorem example2_pde_iff (u y : ℝ × ℝ → ℝ) (D Ω : Set (ℝ × ℝ)) :
    (SolvesNonlinearPde (fun _ ↦ 1) (fun t ↦ t) u D ↔
      ∀ p ∈ D, partialYY u p = partialXX u p + u p * partialXY u p + partialX u p * partialY u p) ∧
    (SolvesNormalizedNonlinearPde (fun _ ↦ 1) (fun t ↦ t) u D ↔
      ∀ p ∈ D, partialYY u p = partialXX u p + u p * partialXY u p + partialX u p * partialY u p) ∧
    (SolvesLinearHodographPde (fun _ ↦ 1) (fun t ↦ t) y Ω ↔
      ∀ q ∈ Ω, partialYY y q = partialXX y q + q.1 * partialXY y q) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [solvesNonlinearPde_iff]
  · simp [solvesNormalizedNonlinearPde_iff]
  · simp [solvesLinearHodographPde_iff]

/-- For $A(u) = 1, B(u) = u$:
1. $y(u, v) = u^2 + v^2$ is $C^2$ and solves the linear PDE $y_{vv} = y_{uu} + u y_{uv}$ on
   $\mathbb{R}^2$,
2. $x(u, v) = 2uv - \frac{2}{3} u^3$ solves `SolvesHodographCR`,
3. the Jacobian is $K(u, v) = 4(v^2 - u^2 v - u^2)$,
4. eliminating $v$ produces the implicit equation $4 u^2 y = 4 u^4 + (x + \frac{2}{3} u^3)^2$. -/
theorem example2_case1_hodograph_and_implicit :
    let A : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → ℝ := fun t ↦ t
    let x : ℝ × ℝ → ℝ := fun q ↦ 2 * q.1 * q.2 - (2 / 3 : ℝ) * q.1 ^ 3
    let y : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2 + q.2 ^ 2
    ContDiffOn ℝ 2 y univ ∧
    SolvesLinearHodographPde A B y univ ∧
    SolvesHodographCR A B x y univ ∧
    (∀ q : ℝ × ℝ, jacobianDet x y q = 4 * (q.2 ^ 2 - q.1 ^ 2 * q.2 - q.1 ^ 2)) ∧
    (∀ u v x₀ y₀ : ℝ, x₀ = 2 * u * v - (2 / 3 : ℝ) * u ^ 3 → y₀ = u ^ 2 + v ^ 2 →
      4 * u ^ 2 * y₀ = 4 * u ^ 4 + (x₀ + (2 / 3 : ℝ) * u ^ 3) ^ 2) := by
  intro A B x y
  have hy_cd : ContDiffOn ℝ 2 y univ := (by fun_prop : ContDiff ℝ 2 y).contDiffOn
  have hyx_eq : partialX y = fun q ↦ 2 * q.1 := funext fun q ↦ by
    rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_add (hasDerivAt_pow 2 q.1) (hasDerivAt_const q.1 (q.2 ^ 2)))
      (fun _ ↦ rfl)]
    ring
  have hyy_eq : partialY y = fun q ↦ 2 * q.2 := funext fun q ↦ by
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_add (hasDerivAt_const q.2 (q.1 ^ 2)) (hasDerivAt_pow 2 q.2))
      (fun _ ↦ rfl)]
    ring
  have hxx_eq : partialX x = fun q ↦ 2 * q.2 - 2 * q.1 ^ 2 := funext fun q ↦ by
    rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
      (hasDerivAt_poly_sub (((hasDerivAt_id q.1).const_mul 2).mul_const q.2)
        ((hasDerivAt_pow 3 q.1).const_mul (2 / 3 : ℝ)))
      (fun _ ↦ rfl)]
    ring
  have hxy_eq : partialY x = fun q ↦ 2 * q.1 := funext fun q ↦ by
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
      (hasDerivAt_poly_sub ((hasDerivAt_id q.2).const_mul (2 * q.1))
        (hasDerivAt_const q.2 ((2 / 3 : ℝ) * q.1 ^ 3)))
      (fun _ ↦ rfl)]
    ring
  have hpde : SolvesLinearHodographPde A B y univ := fun q _ ↦ by
    rw [partialYY_def, partialXX_def, partialXY_def, hyy_eq, hyx_eq,
      partialX_linear_fst, partialY_linear_fst, partialY_linear_snd, deriv_const']
    simp [A, B]
  have hhod : SolvesHodographCR A B x y univ := fun q _ ↦ by
    rw [hxy_eq, hxx_eq, hyx_eq, hyy_eq]
    refine ⟨?_, ?_⟩ <;> dsimp only [A, B] <;> ring
  have hK : ∀ q : ℝ × ℝ, jacobianDet x y q = 4 * (q.2 ^ 2 - q.1 ^ 2 * q.2 - q.1 ^ 2) := fun q ↦ by
    rw [jacobianDet_def, hxx_eq, hxy_eq, hyx_eq, hyy_eq]
    ring
  have himpl : ∀ u v x₀ y₀ : ℝ, x₀ = 2 * u * v - (2 / 3 : ℝ) * u ^ 3 → y₀ = u ^ 2 + v ^ 2 →
      4 * u ^ 2 * y₀ = 4 * u ^ 4 + (x₀ + (2 / 3 : ℝ) * u ^ 3) ^ 2 := by
    intro u v x₀ y₀ hx hy
    subst hx hy
    ring
  exact ⟨hy_cd, hpde, hhod, hK, himpl⟩

/-- Near any $(u_0, v_0)$ with $v_0^2 - u_0^2 v_0 - u_0^2 \neq 0$, the hodograph map
$(u, v) \mapsto (2uv - \frac{2}{3} u^3, u^2 + v^2)$ inverts locally to a monogenic solution of
$u_{yy} = u_{xx} + u u_{xy} + u_x u_y$. -/
theorem example2_case1_local_monogenic {q₀ : ℝ × ℝ}
    (hq₀ : q₀.2 ^ 2 - q₀.1 ^ 2 * q₀.2 - q₀.1 ^ 2 ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Ψ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (2 * q.1 * q.2 - (2 / 3 : ℝ) * q.1 ^ 3, q.1 ^ 2 + q.2 ^ 2)) ∧
      q₀ ∈ Ψ.source ∧
      ContDiffOn ℝ 2 Ψ.symm Ψ.target ∧
      IsMonogenicOn (fun _ ↦ 1) (fun t ↦ t)
        (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
      SolvesNonlinearPde (fun _ ↦ 1) (fun t ↦ t) (fun p ↦ (Ψ.symm p).1) Ψ.target := by
  obtain ⟨hy_cd, _, hhod, hK, _⟩ := example2_case1_hodograph_and_implicit
  have hK0 : jacobianDet (fun q ↦ 2 * q.1 * q.2 - (2 / 3 : ℝ) * q.1 ^ 3)
      (fun q ↦ q.1 ^ 2 + q.2 ^ 2) q₀ ≠ 0 := by
    rw [hK q₀]
    exact mul_ne_zero (by norm_num) hq₀
  have hx_cd : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ 2 * q.1 * q.2 - (2 / 3 : ℝ) * q.1 ^ 3) univ := by
    fun_prop
  exact local_monogenic_and_pde_of_hodographCR
    contDiff_const.contDiffOn contDiff_id.contDiffOn hx_cd hy_cd hhod hK0

/-- For $A(u) = 1, B(u) = u$:
1. $y(u, v) = u^3 - 6uv$ is $C^2$ and solves the linear PDE $y_{vv} = y_{uu} + u y_{uv}$ on
   $\mathbb{R}^2$,
2. $x(u, v) = 3u^2 v - 3v^2 - \frac{3}{4} u^4 - 3u^2$ solves `SolvesHodographCR`,
3. the Jacobian is $K(u, v) = 9(u^4 + 4u^2 - 4v^2)$,
4. eliminating $v = (u^3 - y) / (6u)$ for $u \neq 0$ produces
   $12 u^2 x + 4 u^6 + 36 u^4 + 4 u^3 y + y^2 = 0$. -/
theorem example2_case2_hodograph_and_implicit :
    let A : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → ℝ := fun t ↦ t
    let x : ℝ × ℝ → ℝ := fun q ↦
      3 * q.1 ^ 2 * q.2 - 3 * q.2 ^ 2 - (3 / 4 : ℝ) * q.1 ^ 4 - 3 * q.1 ^ 2
    let y : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 3 - 6 * q.1 * q.2
    ContDiffOn ℝ 2 y univ ∧
    SolvesLinearHodographPde A B y univ ∧
    SolvesHodographCR A B x y univ ∧
    (∀ q : ℝ × ℝ, jacobianDet x y q = 9 * (q.1 ^ 4 + 4 * q.1 ^ 2 - 4 * q.2 ^ 2)) ∧
    (∀ u v x₀ y₀ : ℝ,
      x₀ = 3 * u ^ 2 * v - 3 * v ^ 2 - (3 / 4 : ℝ) * u ^ 4 - 3 * u ^ 2 →
      y₀ = u ^ 3 - 6 * u * v → u ≠ 0 →
      v = (u ^ 3 - y₀) / (6 * u) ∧
        12 * u ^ 2 * x₀ + 4 * u ^ 6 + 36 * u ^ 4 + 4 * u ^ 3 * y₀ + y₀ ^ 2 = 0) := by
  intro A B x y
  have hy_cd : ContDiffOn ℝ 2 y univ := (by fun_prop : ContDiff ℝ 2 y).contDiffOn
  have hyx_eq : partialX y = fun q ↦ 3 * q.1 ^ 2 - 6 * q.2 := funext fun q ↦ by
    rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_sub (hasDerivAt_pow 3 q.1)
        (((hasDerivAt_id q.1).const_mul 6).mul_const q.2))
      (fun _ ↦ rfl)]
    ring
  have hyy_eq : partialY y = fun q ↦ -6 * q.1 := funext fun q ↦ by
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_sub (hasDerivAt_const q.2 (q.1 ^ 3))
        ((hasDerivAt_id q.2).const_mul (6 * q.1)))
      (fun _ ↦ rfl)]
    ring
  have hxx_eq : partialX x = fun q ↦ 6 * q.1 * q.2 - 3 * q.1 ^ 3 - 6 * q.1 := funext fun q ↦ by
    let h1 := ((hasDerivAt_pow 2 q.1).const_mul 3).mul_const q.2
    let h2 := hasDerivAt_const q.1 (3 * q.2 ^ 2)
    let h3 := (hasDerivAt_pow 4 q.1).const_mul (3 / 4 : ℝ)
    let h4 := (hasDerivAt_pow 2 q.1).const_mul 3
    rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
      (hasDerivAt_poly_sub (hasDerivAt_poly_sub (hasDerivAt_poly_sub h1 h2) h3) h4)
      (fun _ ↦ rfl)]
    ring
  have hxy_eq : partialY x = fun q ↦ 3 * q.1 ^ 2 - 6 * q.2 := funext fun q ↦ by
    let h1 := (hasDerivAt_id q.2).const_mul (3 * q.1 ^ 2)
    let h2 := (hasDerivAt_pow 2 q.2).const_mul 3
    let h3 := hasDerivAt_const q.2 ((3 / 4 : ℝ) * q.1 ^ 4)
    let h4 := hasDerivAt_const q.2 (3 * q.1 ^ 2)
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
      (hasDerivAt_poly_sub (hasDerivAt_poly_sub (hasDerivAt_poly_sub h1 h2) h3) h4)
      (fun _ ↦ rfl)]
    ring
  have hy_sub_x : partialX (fun r : ℝ × ℝ ↦ 3 * r.1 ^ 2 - 6 * r.2) = fun r ↦ 6 * r.1 :=
    funext fun r ↦ by
      rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ _) r)
        (hasDerivAt_poly_sub ((hasDerivAt_pow 2 r.1).const_mul 3)
          (hasDerivAt_const r.1 (6 * r.2)))
        (fun _ ↦ rfl)]
      ring
  have hy_sub_y : partialY (fun r : ℝ × ℝ ↦ 3 * r.1 ^ 2 - 6 * r.2) = fun _ ↦ -6 :=
    funext fun r ↦ by
      rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ _) r)
        (hasDerivAt_poly_sub (hasDerivAt_const r.2 (3 * r.1 ^ 2))
          ((hasDerivAt_id r.2).const_mul 6))
        (fun _ ↦ rfl)]
      ring
  have hpde : SolvesLinearHodographPde A B y univ := fun q _ ↦ by
    rw [partialYY_def, partialXX_def, partialXY_def, hyy_eq, hyx_eq,
      hy_sub_x, hy_sub_y, partialY_linear_fst, deriv_const']
    simp [A, B]
    ring
  have hhod : SolvesHodographCR A B x y univ := fun q _ ↦ by
    rw [hxy_eq, hxx_eq, hyx_eq, hyy_eq]
    refine ⟨?_, ?_⟩ <;> dsimp only [A, B] <;> ring
  have hK : ∀ q : ℝ × ℝ, jacobianDet x y q = 9 * (q.1 ^ 4 + 4 * q.1 ^ 2 - 4 * q.2 ^ 2) := fun q ↦ by
    rw [jacobianDet_def, hxx_eq, hxy_eq, hyx_eq, hyy_eq]
    ring
  have himpl : ∀ u v x₀ y₀ : ℝ,
      x₀ = 3 * u ^ 2 * v - 3 * v ^ 2 - (3 / 4 : ℝ) * u ^ 4 - 3 * u ^ 2 →
      y₀ = u ^ 3 - 6 * u * v → u ≠ 0 →
      v = (u ^ 3 - y₀) / (6 * u) ∧
        12 * u ^ 2 * x₀ + 4 * u ^ 6 + 36 * u ^ 4 + 4 * u ^ 3 * y₀ + y₀ ^ 2 = 0 := by
    intro u v x₀ y₀ hx hy hu
    refine ⟨?_, ?_⟩
    · field_simp [hu]; linarith
    · subst hx hy; ring
  exact ⟨hy_cd, hpde, hhod, hK, himpl⟩

/-- Near any $(u_0, v_0)$ with $u_0^4 + 4 u_0^2 - 4 v_0^2 \neq 0$, the hodograph map
$(u, v) \mapsto (3u^2 v - 3v^2 - \frac{3}{4}u^4 - 3u^2, u^3 - 6uv)$ inverts locally to a
monogenic solution of $u_{yy} = u_{xx} + u u_{xy} + u_x u_y$. -/
theorem example2_case2_local_monogenic {q₀ : ℝ × ℝ}
    (hq₀ : q₀.1 ^ 4 + 4 * q₀.1 ^ 2 - 4 * q₀.2 ^ 2 ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Ψ : ℝ × ℝ → ℝ × ℝ) =
        (fun q ↦ (3 * q.1 ^ 2 * q.2 - 3 * q.2 ^ 2 - (3 / 4 : ℝ) * q.1 ^ 4 - 3 * q.1 ^ 2,
          q.1 ^ 3 - 6 * q.1 * q.2)) ∧
      q₀ ∈ Ψ.source ∧
      ContDiffOn ℝ 2 Ψ.symm Ψ.target ∧
      IsMonogenicOn (fun _ ↦ 1) (fun t ↦ t)
        (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
      SolvesNonlinearPde (fun _ ↦ 1) (fun t ↦ t) (fun p ↦ (Ψ.symm p).1) Ψ.target := by
  obtain ⟨hy_cd, _, hhod, hK, _⟩ := example2_case2_hodograph_and_implicit
  have hK0 : jacobianDet
      (fun q ↦ 3 * q.1 ^ 2 * q.2 - 3 * q.2 ^ 2 - (3 / 4 : ℝ) * q.1 ^ 4 - 3 * q.1 ^ 2)
      (fun q ↦ q.1 ^ 3 - 6 * q.1 * q.2) q₀ ≠ 0 := by
    rw [hK q₀]
    exact mul_ne_zero (by norm_num) hq₀
  have hx_cd : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ 3 * q.1 ^ 2 * q.2 - 3 * q.2 ^ 2 - (3 / 4 : ℝ) * q.1 ^ 4 - 3 * q.1 ^ 2)
      univ := by fun_prop
  exact local_monogenic_and_pde_of_hodographCR
    contDiff_const.contDiffOn contDiff_id.contDiffOn hx_cd hy_cd hhod hK0

end Example2

/-! ### Part 4: Section 7 — Example 3 ($A(u) = 1, B(u) = u^2$) -/

section Example3

/-- Specialization of the nonlinear PDE and linear hodograph PDE for $A(u) = 1, B(u) = u^2$. -/
theorem example3_pde_iff (u y : ℝ × ℝ → ℝ) (D Ω : Set (ℝ × ℝ)) :
    (SolvesNonlinearPde (fun _ ↦ 1) (fun t ↦ t ^ 2) u D ↔
      ∀ p ∈ D,
        partialYY u p =
          partialXX u p + u p ^ 2 * partialXY u p + 2 * u p * partialX u p * partialY u p) ∧
    (SolvesNormalizedNonlinearPde (fun _ ↦ 1) (fun t ↦ t ^ 2) u D ↔
      ∀ p ∈ D,
        partialYY u p =
          partialXX u p + u p ^ 2 * partialXY u p + 2 * u p * partialX u p * partialY u p) ∧
    (SolvesLinearHodographPde (fun _ ↦ 1) (fun t ↦ t ^ 2) y Ω ↔
      ∀ q ∈ Ω, partialYY y q = partialXX y q + q.1 ^ 2 * partialXY y q) := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := fun t ↦ by
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp [solvesNonlinearPde_iff, hderiv]
  · simp [solvesNormalizedNonlinearPde_iff, hderiv]
  · simp [solvesLinearHodographPde_iff]

/-- For $A(u) = 1, B(u) = u^2$:
1. $y(u, v) = uv - \frac{1}{12} u^4$ is $C^2$ and solves the linear PDE
   $y_{vv} = y_{uu} + u^2 y_{uv}$ on $\mathbb{R}^2$,
2. $x(u, v) = \frac{1}{2} v^2 - \frac{1}{3} u^3 v + \frac{1}{2} u^2 + \frac{1}{18} u^6$ solves
   `SolvesHodographCR`,
3. the Jacobian is $K(u, v) = u^2 - v^2 - \frac{1}{3} u^3 v + \frac{2}{9} u^6$,
4. eliminating $v = y/u + \frac{1}{12} u^3$ for $u \neq 0$ yields the implicit octic
   $u^8 - 8 u^4 y + 16 u^4 + 16 y^2 - 32 u^2 x = 0$. -/
theorem example3_hodograph_and_implicit :
    let A : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → ℝ := fun t ↦ t ^ 2
    let x : ℝ × ℝ → ℝ := fun q ↦
      (1 / 2 : ℝ) * q.2 ^ 2 - (1 / 3 : ℝ) * q.1 ^ 3 * q.2 +
        (1 / 2 : ℝ) * q.1 ^ 2 + (1 / 18 : ℝ) * q.1 ^ 6
    let y : ℝ × ℝ → ℝ := fun q ↦ q.1 * q.2 - (1 / 12 : ℝ) * q.1 ^ 4
    ContDiffOn ℝ 2 y univ ∧
    SolvesLinearHodographPde A B y univ ∧
    SolvesHodographCR A B x y univ ∧
    (∀ q : ℝ × ℝ,
      jacobianDet x y q = q.1 ^ 2 - q.2 ^ 2 - (1 / 3 : ℝ) * q.1 ^ 3 * q.2 + (2 / 9 : ℝ) * q.1 ^ 6) ∧
    (∀ u v x₀ y₀ : ℝ,
      x₀ = (1 / 2 : ℝ) * v ^ 2 - (1 / 3 : ℝ) * u ^ 3 * v +
        (1 / 2 : ℝ) * u ^ 2 + (1 / 18 : ℝ) * u ^ 6 →
      y₀ = u * v - (1 / 12 : ℝ) * u ^ 4 → u ≠ 0 →
      v = y₀ / u + (1 / 12 : ℝ) * u ^ 3 ∧
        u ^ 8 - 8 * u ^ 4 * y₀ + 16 * u ^ 4 + 16 * y₀ ^ 2 - 32 * u ^ 2 * x₀ = 0) := by
  intro A B x y
  have hy_cd : ContDiffOn ℝ 2 y univ := (by fun_prop : ContDiff ℝ 2 y).contDiffOn
  have hyx_eq : partialX y = fun q ↦ q.2 - (1 / 3 : ℝ) * q.1 ^ 3 := funext fun q ↦ by
    rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_sub ((hasDerivAt_id q.1).mul_const q.2)
        ((hasDerivAt_pow 4 q.1).const_mul (1 / 12 : ℝ)))
      (fun _ ↦ rfl)]
    ring
  have hyy_eq : partialY y = fun q ↦ q.1 := funext fun q ↦ by
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ y) q)
      (hasDerivAt_poly_sub ((hasDerivAt_id q.2).const_mul q.1)
        (hasDerivAt_const q.2 ((1 / 12 : ℝ) * q.1 ^ 4)))
      (fun _ ↦ rfl)]
    ring
  have hxx_eq : partialX x = fun q ↦ q.1 - q.1 ^ 2 * q.2 + (1 / 3 : ℝ) * q.1 ^ 5 :=
    funext fun q ↦ by
      let h1 := hasDerivAt_const q.1 ((1 / 2 : ℝ) * q.2 ^ 2)
      let h2 := ((hasDerivAt_pow 3 q.1).const_mul (1 / 3 : ℝ)).mul_const q.2
      let h3 := (hasDerivAt_pow 2 q.1).const_mul (1 / 2 : ℝ)
      let h4 := (hasDerivAt_pow 6 q.1).const_mul (1 / 18 : ℝ)
      rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
        (hasDerivAt_poly_add (hasDerivAt_poly_add (hasDerivAt_poly_sub h1 h2) h3) h4)
        (fun _ ↦ rfl)]
      ring
  have hxy_eq : partialY x = fun q ↦ q.2 - (1 / 3 : ℝ) * q.1 ^ 3 := funext fun q ↦ by
    let h1 := (hasDerivAt_pow 2 q.2).const_mul (1 / 2 : ℝ)
    let h2 := (hasDerivAt_id q.2).const_mul ((1 / 3 : ℝ) * q.1 ^ 3)
    let h3 := hasDerivAt_const q.2 ((1 / 2 : ℝ) * q.1 ^ 2)
    let h4 := hasDerivAt_const q.2 ((1 / 18 : ℝ) * q.1 ^ 6)
    rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ x) q)
      (hasDerivAt_poly_add (hasDerivAt_poly_add (hasDerivAt_poly_sub h1 h2) h3) h4)
      (fun _ ↦ rfl)]
    ring
  have hy_sub_x : partialX (fun r : ℝ × ℝ ↦ r.2 - (1 / 3 : ℝ) * r.1 ^ 3) = fun r ↦ -(r.1 ^ 2) :=
    funext fun r ↦ by
      rw [partialX_eq_at_of_slice ((by fun_prop : Differentiable ℝ _) r)
        (hasDerivAt_poly_sub (hasDerivAt_const r.1 r.2)
          ((hasDerivAt_pow 3 r.1).const_mul (1 / 3 : ℝ)))
        (fun _ ↦ rfl)]
      ring
  have hy_sub_y : partialY (fun r : ℝ × ℝ ↦ r.2 - (1 / 3 : ℝ) * r.1 ^ 3) = fun _ ↦ 1 :=
    funext fun r ↦ by
      rw [partialY_eq_at_of_slice ((by fun_prop : Differentiable ℝ _) r)
        (hasDerivAt_poly_sub (hasDerivAt_id r.2)
          (hasDerivAt_const r.2 ((1 / 3 : ℝ) * r.1 ^ 3)))
        (fun _ ↦ rfl)]
      ring
  have hpde : SolvesLinearHodographPde A B y univ := fun q _ ↦ by
    rw [partialYY_def, partialXX_def, partialXY_def, hyy_eq, hyx_eq,
      hy_sub_x, hy_sub_y, partialY_prod_fst, deriv_const']
    simp [A, B]
  have hhod : SolvesHodographCR A B x y univ := fun q _ ↦ by
    rw [hxy_eq, hxx_eq, hyx_eq, hyy_eq]
    refine ⟨?_, ?_⟩ <;> dsimp only [A, B] <;> ring
  have hK : ∀ q : ℝ × ℝ,
      jacobianDet x y q = q.1 ^ 2 - q.2 ^ 2 - (1 / 3 : ℝ) * q.1 ^ 3 * q.2 + (2 / 9 : ℝ) * q.1 ^ 6 :=
    fun q ↦ by
      rw [jacobianDet_def, hxx_eq, hxy_eq, hyx_eq, hyy_eq]
      ring
  have himpl : ∀ u v x₀ y₀ : ℝ,
      x₀ = (1 / 2 : ℝ) * v ^ 2 - (1 / 3 : ℝ) * u ^ 3 * v +
        (1 / 2 : ℝ) * u ^ 2 + (1 / 18 : ℝ) * u ^ 6 →
      y₀ = u * v - (1 / 12 : ℝ) * u ^ 4 → u ≠ 0 →
      v = y₀ / u + (1 / 12 : ℝ) * u ^ 3 ∧
        u ^ 8 - 8 * u ^ 4 * y₀ + 16 * u ^ 4 + 16 * y₀ ^ 2 - 32 * u ^ 2 * x₀ = 0 := by
    intro u v x₀ y₀ hx hy hu
    refine ⟨?_, ?_⟩
    · field_simp [hu]; linarith
    · subst hx hy; ring
  exact ⟨hy_cd, hpde, hhod, hK, himpl⟩

/-- Near any $(u_0, v_0)$ where $u_0^2 - v_0^2 - \frac{1}{3} u_0^3 v_0 + \frac{2}{9} u_0^6 \neq 0$,
the hodograph map $(u, v) \mapsto (\frac{1}{2}v^2 - \frac{1}{3}u^3 v + \frac{1}{2}u^2 +
\frac{1}{18}u^6, uv - \frac{1}{12}u^4)$ inverts locally to a monogenic solution of
$u_{yy} = u_{xx} + u^2 u_{xy} + 2u u_x u_y$. -/
theorem example3_local_monogenic {q₀ : ℝ × ℝ}
    (hq₀ : q₀.1 ^ 2 - q₀.2 ^ 2 - (1 / 3 : ℝ) * q₀.1 ^ 3 * q₀.2 + (2 / 9 : ℝ) * q₀.1 ^ 6 ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Ψ : ℝ × ℝ → ℝ × ℝ) =
        (fun q ↦
          ((1 / 2 : ℝ) * q.2 ^ 2 - (1 / 3 : ℝ) * q.1 ^ 3 * q.2 +
            (1 / 2 : ℝ) * q.1 ^ 2 + (1 / 18 : ℝ) * q.1 ^ 6,
           q.1 * q.2 - (1 / 12 : ℝ) * q.1 ^ 4)) ∧
      q₀ ∈ Ψ.source ∧
      ContDiffOn ℝ 2 Ψ.symm Ψ.target ∧
      IsMonogenicOn (fun _ ↦ 1) (fun t ↦ t ^ 2)
        (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
      SolvesNonlinearPde (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun p ↦ (Ψ.symm p).1) Ψ.target := by
  obtain ⟨_, _, hhod, hK, _⟩ := example3_hodograph_and_implicit
  have hK0 : jacobianDet
      (fun q ↦
        (1 / 2 : ℝ) * q.2 ^ 2 - (1 / 3 : ℝ) * q.1 ^ 3 * q.2 +
          (1 / 2 : ℝ) * q.1 ^ 2 + (1 / 18 : ℝ) * q.1 ^ 6)
      (fun q ↦ q.1 * q.2 - (1 / 12 : ℝ) * q.1 ^ 4) q₀ ≠ 0 := by
    rw [hK q₀]; exact hq₀
  have hB : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ 2) univ := by fun_prop
  have hx : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦
        (1 / 2 : ℝ) * q.2 ^ 2 - (1 / 3 : ℝ) * q.1 ^ 3 * q.2 +
          (1 / 2 : ℝ) * q.1 ^ 2 + (1 / 18 : ℝ) * q.1 ^ 6)
      univ := by fun_prop
  have hy : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.1 * q.2 - (1 / 12 : ℝ) * q.1 ^ 4) univ := by fun_prop
  exact local_monogenic_and_pde_of_hodographCR contDiff_const.contDiffOn hB hx hy hhod hK0

end Example3

/-! ### Part 5: Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness on genuine non-degenerate solutions:
1. For $A(u) = u, B(u) = 0$ with $u(x, y) = e^y, v(x, y) = x$ on $D = \mathbb{R}^2$, the forward
   hodograph map $(x, y) \mapsto (e^y, x)$ yields an `OpenPartialHomeomorph` around $(0, 0)$ whose
   inverse satisfies `SolvesHodographCR` and `SolvesLinearHodographPde`.
2. For $A(u) = u, B(u) = 0$ and $y(u, v) = \ln u$ on $\Omega = \{u > 0\}$, a $C^2$ potential $x$
   satisfies `SolvesHodographCR` and admits local $C^2$ monogenic nonlinear-PDE inverses near
   every non-degenerate point.
3. For $A(u) = 1, B(u) = u^2$ at $(u_0, v_0) = (1, 0)$, there exists an explicit $C^2$ local
   monogenic and nonlinear-PDE inverse with both $A$ and $B$ non-trivial. -/
theorem nonvacuity_theorems_2_to_5_and_corollary1 :
    (∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Φ : ℝ × ℝ → ℝ × ℝ) = (fun p ↦ (Real.exp p.2, p.1)) ∧
      ((0, 0) : ℝ × ℝ) ∈ Φ.source ∧
      ContDiffOn ℝ 2 Φ.symm Φ.target ∧
      SolvesHodographCR (fun t ↦ t) (fun _ ↦ 0) (fun q ↦ (Φ.symm q).1) (fun q ↦ (Φ.symm q).2)
        Φ.target ∧
      SolvesLinearHodographPde (fun t ↦ t) (fun _ ↦ 0) (fun q ↦ (Φ.symm q).2) Φ.target) ∧
    (∃ x : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 x {q : ℝ × ℝ | 0 < q.1} ∧
      SolvesHodographCR (fun t ↦ t) (fun _ ↦ 0) x (fun q ↦ Real.log q.1) {q : ℝ × ℝ | 0 < q.1} ∧
      ∀ q₀ ∈ ({q : ℝ × ℝ | 0 < q.1} : Set (ℝ × ℝ)), jacobianDet x (fun q ↦ Real.log q.1) q₀ ≠ 0 →
        ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
          (Ψ : ℝ × ℝ → ℝ × ℝ) = (fun q ↦ (x q, Real.log q.1)) ∧
          q₀ ∈ Ψ.source ∧ Ψ.source ⊆ {q : ℝ × ℝ | 0 < q.1} ∧
          IsMonogenicOn (fun t ↦ t) (fun _ ↦ 0)
            (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
          SolvesNonlinearPde (fun t ↦ t) (fun _ ↦ 0) (fun p ↦ (Ψ.symm p).1) Ψ.target) ∧
    (∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      ((1, 0) : ℝ × ℝ) ∈ Ψ.source ∧
      IsMonogenicOn (fun _ ↦ 1) (fun t ↦ t ^ 2)
        (fun p ↦ (Ψ.symm p).1) (fun p ↦ (Ψ.symm p).2) Ψ.target ∧
      SolvesNonlinearPde (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun p ↦ (Ψ.symm p).1) Ψ.target) := by
  obtain ⟨_, _, _, _, hmon, _, _⟩ := example1_case1_hodograph_and_monogenic
  have hA : ContDiffOn ℝ 1 (fun t : ℝ ↦ t) univ := contDiff_id.contDiffOn
  have hB : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) univ := contDiff_const.contDiffOn
  have hJ : ∀ r ∈ (univ : Set (ℝ × ℝ)),
      jacobianDet (fun p : ℝ × ℝ ↦ Real.exp p.2) (fun p : ℝ × ℝ ↦ p.1) r ≠ 0 := by
    intro r _
    have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) r :=
      hasFDerivAt_snd
    have hdu : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp q.2)
        (Real.exp r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
      have h := (Real.hasDerivAt_exp r.2).comp_hasFDerivAt r hsnd
      simpa [Function.comp_def] using h
    have hdv : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) r :=
      (hasFDerivAt_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) r)
    rw [jacobianDet_def, partialX_def, partialY_def, partialX_def, partialY_def,
      hdu.fderiv, hdv.fderiv]
    simp [Real.exp_ne_zero]
  obtain ⟨Φ, hΦ_eq, h0_src, _, hsymm_cd, hhod, hpde⟩ :=
    solvesLinearHodographPde_of_isMonogenicOn isOpen_univ isOpen_univ (mem_univ (0, 0))
      hA hB (mapsTo_univ _ _) hmon hJ
  obtain ⟨hΩ, hsc, hy_cd, hlin_pde⟩ := example1_case1_linearPde
  obtain ⟨x, hx_cd2, hhod₅, hinv₅⟩ :=
    exists_hodographPotential_and_local_monogenic_of_solvesLinearPde
      hΩ hsc isOpen_univ hA hB (mapsTo_univ _ _) hy_cd hlin_pde
  obtain ⟨Ψ₃, _, hq₀_src₃, _, hmon₃, hpde₃⟩ :=
    example3_local_monogenic (q₀ := (1, 0)) (by norm_num)
  refine ⟨⟨Φ, hΦ_eq, h0_src, hsymm_cd, hhod, hpde⟩, ⟨x, hx_cd2, hhod₅, ?_⟩,
    ⟨Ψ₃, hq₀_src₃, hmon₃, hpde₃⟩⟩
  intro q₀ hq₀ hK₀
  obtain ⟨Ψ, hΨ_eq, hq₀_src, hsrc_sub, _, _, _, hmonΨ, hpdeΨ⟩ := hinv₅ q₀ hq₀ hK₀
  exact ⟨Ψ, hΨ_eq, hq₀_src, hsrc_sub, hmonΨ, hpdeΨ⟩

end NonVacuity

end Papers.arxiv_2610_27042

end
