module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_06872.KoopmanSemiflow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Koopman Linearization, Resonant Saddle Obstruction, and Concrete Nonlinear Systems

Formalization of Koopman linearization over `[RCLike 𝕜]` via the homological equation and `C¹` local
conjugacy, a 3D resonant hyperbolic saddle counterexample justifying the `C¹` conjugacy hypothesis,
a 2D complex-eigenvalue hyperbolic focus witness, and the 1D and 2D nonlinear benchmark systems of
Hamzi, Owhadi, and Vaidya (`arXiv:2603.06872v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_06872.koopmanPDE_iff_homological`,
  `Papers.arxiv_2603_06872.koopmanLinearization_of_conjugacy`,
  `Papers.arxiv_2603_06872.koopmanLinearization_globalFlow_of_conjugacy`.
- `Papers.arxiv_2603_06872.fResonant3D`, `Papers.arxiv_2603_06872.sResonant3D`,
  `Papers.arxiv_2603_06872.resonant3D_fderiv_zero_of_contDiffOn_koopmanPDE`,
  `Papers.arxiv_2603_06872.koopmanLinearization_resonant3D_counterexample`.
- `Papers.arxiv_2603_06872.cubic_koopmanPDE`, `Papers.arxiv_2603_06872.poly2d_linearization`,
  `Papers.arxiv_2603_06872.fSpiral2d`, `Papers.arxiv_2603_06872.spiralFocus2d`.

## Source correspondence

Corresponds to `main_koopman.tex` (`arXiv:2603.06872v1`):
- Section 3.2 (`\label{thm:KoopmanLinear}`, lines 712-726) and Appendix B.2
  (`\label{sys_decompose}`,
  lines 2186-2216): `koopmanPDE_iff_homological`, `homological_at_zero_of_eq_zero`,
  `koopmanLinearization_of_conjugacy`, `koopmanLinearization_globalFlow_of_conjugacy`,
  `fResonant3D`, `sResonant3D`, `EResonant3D`, `resonant3D_fderiv_zero_of_contDiffOn_koopmanPDE`,
  `koopmanLinearization_resonant3D_counterexample`, `fSpiral2d`, `spiralFocus2d`.
- Section 4.1 (lines 919-929): `fCubic`, `φCubic`, `hasDerivAt_φCubic`, `cubic_koopmanPDE`,
  `not_integrableOn_φCubic_sq`, `integrableOn_φCubic_sq_Icc`.
- Section 4.2 (lines 1051-1062): `f2d`, `φ2d₁`, `φ2d₂`, `hasFDerivAt_φ2d₁`, `hasFDerivAt_φ2d₂`,
  `φ2d₁_koopmanPDE`, `φ2d₂_koopmanPDE`, `χ2d`, `χ2dInv`, `s2d`, `E2d`, `hasFDerivAt_f2d_zero`,
  `poly2d_linearization`.

## Formalization Notes

- In `\label{thm:KoopmanLinear}` (`arXiv:2603.06872v1`, lines 712-726), Hartman-Grobman yields only
  a $C^0$ conjugacy under resonances: for $\dot{x} = (x_1, -2x_2, -x_3 + x_1 x_2)$ (`fResonant3D`),
  every $C^1$ local eigenfunction with $\lambda = -1$ satisfies $D\varphi(0) = 0$
  (`resonant3D_fderiv_zero_of_contDiffOn_koopmanPDE`), ruling out $C^1$ homological solutions with
  $Dh(0) = 0$ for $w = e_3^*$ and $C^1$ local conjugacies with $D\chi(0) = \mathrm{id}$
  (`koopmanLinearization_resonant3D_counterexample`). The repaired theorem
  (`koopmanLinearization_of_conjugacy`) takes the $C^1$ local conjugacy explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2603_06872

open Dynamics.Semigroup Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

/-! ### 1. Homological equation and `C¹` conjugacy linearization -/

section KoopmanLinear
variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]

/-- **Homological equation equivalence**: over `[RCLike 𝕜]`, for `w ∘ E_lin = lam • w` and `h`
`ℝ`-differentiable on open `U`, `φ := w + h` solves `fderiv ℝ φ x (f x) = lam * φ x` on `U` iff
`fderiv ℝ h x (f x) - lam * h x + w (f x - E_lin x) = 0` on `U`. -/
theorem koopmanPDE_iff_homological {f : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] 𝕜} {lam : 𝕜}
    {h : E → 𝕜} {U : Set E} (hU : IsOpen U) (hw : w.comp E_lin = lam • w)
    (hh : DifferentiableOn ℝ h U) :
    (∀ x ∈ U, fderiv ℝ (fun y ↦ w y + h y) x (f x) = lam * (w x + h x)) ↔
      ∀ x ∈ U, fderiv ℝ h x (f x) - lam * h x + w (f x - E_lin x) = 0 := by
  have hpt : ∀ x ∈ U, fderiv ℝ (fun y ↦ w y + h y) x (f x) - lam * (w x + h x) =
      fderiv ℝ h x (f x) - lam * h x + w (f x - E_lin x) := fun x hx ↦ by
    have hφ : HasFDerivAt (fun y ↦ w y + h y) (w + fderiv ℝ h x) x :=
      w.hasFDerivAt.add (hh.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hwE : w (E_lin x) = lam * w x := by simpa [smul_eq_mul] using DFunLike.congr_fun hw x
    rw [hφ.fderiv, add_apply, map_sub, hwE]; ring
  exact ⟨fun hkp x hx ↦ by rw [← hpt x hx, hkp x hx, sub_self],
    fun hhom x hx ↦ sub_eq_zero.mp (by rw [hpt x hx, hhom x hx])⟩

/-- At an equilibrium `f 0 = 0` with `0 ∈ U`, the homological equation gives `lam * h 0 = 0`. -/
theorem homological_at_zero_of_eq_zero {f : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] 𝕜} {lam : 𝕜}
    {h : E → 𝕜} {U : Set E} (hf0 : f 0 = 0) (h0U : (0 : E) ∈ U)
    (hhom : ∀ x ∈ U, fderiv ℝ h x (f x) - lam * h x + w (f x - E_lin x) = 0) :
    lam * h 0 = 0 := by
  have h0 := hhom 0 h0U; simp only [hf0, map_zero, sub_self, add_zero, zero_sub, neg_eq_zero] at h0
  exact h0

/-- **Koopman linearization from a `C¹` local conjugacy**: over `[RCLike 𝕜]`, given `χ` on open
`U ∋ 0` with `χ 0 = 0`, `Dχ 0 = id`, and `χ (s t x) = exp (t • E_lin) (χ x)` near `t = 0`, where
`s` solves `f` at `t = 0` on `U` and `w ∘ E_lin = lam • w`, `φ x := w (χ x)` decomposes as
`w x + h x` with `h 0 = 0`, `fderiv ℝ h 0 = 0`, `DifferentiableOn ℝ h U`, solving the Koopman PDE
and homological equation on `U`. -/
theorem koopmanLinearization_of_conjugacy [CompleteSpace E] {f : E → E} {s : ℝ → E → E}
    {E_lin : E →L[ℝ] E} {w : E →L[ℝ] 𝕜} {lam : 𝕜} {χ : E → E} {Dχ : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (h0U : (0 : E) ∈ U) (hw : w.comp E_lin = lam • w)
    (hs0 : ∀ x ∈ U, s 0 x = x) (hs_ode : ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ s t x) (f x) 0)
    (hχ_diff : ∀ x ∈ U, HasFDerivAt χ (Dχ x) x)
    (hDχ0 : Dχ 0 = ContinuousLinearMap.id ℝ E) (hχ0 : χ 0 = 0)
    (hconj : ∀ x ∈ U, ∀ᶠ t in 𝓝 (0 : ℝ), χ (s t x) = NormedSpace.exp (t • E_lin) (χ x)) :
    let φ : E → 𝕜 := fun x ↦ w (χ x)
    let h : E → 𝕜 := fun x ↦ w (χ x) - w x
    (∀ x : E, φ x = w x + h x) ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧ DifferentiableOn ℝ h U ∧
      (∀ x ∈ U, fderiv ℝ φ x (f x) = lam * φ x) ∧
      (∀ x ∈ U, fderiv ℝ h x (f x) - lam * h x + w (f x - E_lin x) = 0) := by
  intro φ h
  have hdecomp : ∀ x : E, φ x = w x + h x := fun x ↦ by simp [φ, h]
  have hh_at : ∀ x ∈ U, HasFDerivAt h (w.comp (Dχ x) - w) x := fun x hx ↦
    (w.hasFDerivAt.comp x (hχ_diff x hx)).sub w.hasFDerivAt
  have hh_d0 : fderiv ℝ h 0 = 0 := by
    have h0 := hh_at 0 h0U; rw [hDχ0, ContinuousLinearMap.comp_id, sub_self] at h0; exact h0.fderiv
  have hh_diff : DifferentiableOn ℝ h U := fun x hx ↦
    (hh_at x hx).differentiableAt.differentiableWithinAt
  have hpde : ∀ x ∈ U, fderiv ℝ φ x (f x) = lam * φ x := fun x hx ↦ by
    have hφx : HasFDerivAt φ (w.comp (Dχ x)) x := w.hasFDerivAt.comp x (hχ_diff x hx)
    have hL : HasDerivAt (fun t : ℝ ↦ χ (s t x)) (Dχ x (f x)) 0 :=
      (by simpa only [hs0 x hx] using hχ_diff x hx : HasFDerivAt χ (Dχ x) (s 0 x)).comp_hasDerivAt
        0 (hs_ode x hx)
    have hexp0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • E_lin)) E_lin 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const E_lin (0 : ℝ)
    have hR : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • E_lin) (χ x)) (E_lin (χ x)) 0 := by
      simpa using hexp0.clm_apply (hasDerivAt_const (0 : ℝ) (χ x))
    have hDχf : Dχ x (f x) = E_lin (χ x) :=
      (hL.congr_of_eventuallyEq ((hconj x hx).mono fun _ ht ↦ ht.symm)).deriv.symm.trans hR.deriv
    rw [hφx.fderiv, ContinuousLinearMap.comp_apply, hDχf,
      show w (E_lin (χ x)) = lam * w (χ x) by simpa [smul_eq_mul] using DFunLike.congr_fun hw (χ x)]
  have hpde_sum : ∀ x ∈ U, fderiv ℝ (fun y ↦ w y + h y) x (f x) = lam * (w x + h x) := fun x hx ↦ by
    simpa only [show (fun y : E ↦ w y + h y) = φ from funext fun y ↦ (hdecomp y).symm,
      ← hdecomp x] using hpde x hx
  exact ⟨hdecomp, by simp [h, hχ0], hh_d0, hh_diff, hpde,
    (koopmanPDE_iff_homological hU hw hh_diff).mp hpde_sum⟩

/-- Specialization of `koopmanLinearization_of_conjugacy` to `globalFlow f hf`. -/
theorem koopmanLinearization_globalFlow_of_conjugacy [CompleteSpace E] {f : E → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) {E_lin : E →L[ℝ] E} {w : E →L[ℝ] 𝕜} {lam : 𝕜} {χ : E → E}
    {Dχ : E → E →L[ℝ] E} {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hw : w.comp E_lin = lam • w) (hχ_diff : ∀ x ∈ U, HasFDerivAt χ (Dχ x) x)
    (hDχ0 : Dχ 0 = ContinuousLinearMap.id ℝ E) (hχ0 : χ 0 = 0)
    (hconj : ∀ x ∈ U, ∀ᶠ t in 𝓝 (0 : ℝ),
      χ (globalFlow f hf t x) = NormedSpace.exp (t • E_lin) (χ x)) :
    let φ : E → 𝕜 := fun x ↦ w (χ x)
    let h : E → 𝕜 := fun x ↦ w (χ x) - w x
    (∀ x : E, φ x = w x + h x) ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧ DifferentiableOn ℝ h U ∧
      (∀ x ∈ U, fderiv ℝ φ x (f x) = lam * φ x) ∧
      (∀ x ∈ U, fderiv ℝ h x (f x) - lam * h x + w (f x - E_lin x) = 0) :=
  koopmanLinearization_of_conjugacy hU h0U hw (fun x _ ↦ globalFlow_zero f hf x)
    (fun x _ ↦ by simpa only [globalFlow_zero] using hasDerivAt_globalFlow f hf x 0)
    hχ_diff hDχ0 hχ0 hconj
end KoopmanLinear

/-! ### 2. Resonant 3D hyperbolic saddle counterexample -/

section ResonantHyperbolicSaddle
private noncomputable def proj3d (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i
private noncomputable def e3d (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
private lemma norm_e3d (i : Fin 3) : ‖e3d i‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i
private lemma ext_fin3 {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  refine PiLp.ext ?_; rw [Fin.forall_fin_succ, Fin.forall_fin_two]; exact ⟨h0, h1, h2⟩
private lemma toLp_triple_eq_smul (a b c : ℝ) :
    !₂[a, b, c] = a • e3d 0 + b • e3d 1 + c • e3d 2 := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp [e3d, EuclideanSpace.single]
/-- Smooth resonant hyperbolic vector field `fResonant3D x = (x₀, -2 x₁, -x₂ + x₀ x₁)` on `ℝ³`. -/
def fResonant3D (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, -2 * x 1, -x 2 + x 0 * x 1]
/-- Exact global flow `sResonant3D` of `fResonant3D` on `ℝ³` with resonant secular term. -/
noncomputable def sResonant3D (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 * Real.exp t, x 1 * Real.exp (-2 * t), Real.exp (-t) * (x 2 + t * x 0 * x 1)]
/-- Diagonal hyperbolic linearization operator `diag(1, -2, -1)` of `fResonant3D` at `0`. -/
noncomputable def EResonant3D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) -
    (2 : ℝ) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1) -
    (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 2 1)
/-- The origin is an equilibrium of `fResonant3D`. -/
@[simp] theorem fResonant3D_zero : fResonant3D 0 = 0 := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp [fResonant3D]
/-- `fResonant3D` is smooth (`C^∞`) on `ℝ³`. -/
theorem contDiff_fResonant3D : ContDiff ℝ ∞ fResonant3D := by
  rw [show fResonant3D = fun x ↦ (proj3d 0 x) • e3d 0 + (-2 * proj3d 1 x) • e3d 1 +
    (-proj3d 2 x + proj3d 0 x * proj3d 1 x) • e3d 2 from funext fun _ ↦ toLp_triple_eq_smul _ _ _]
  fun_prop
/-- The Fréchet derivative of `fResonant3D` at `0` equals `EResonant3D = diag(1, -2, -1)`. -/
theorem hasFDerivAt_fResonant3D_zero : HasFDerivAt fResonant3D EResonant3D 0 := by
  have heq : fResonant3D = fun x ↦ EResonant3D x + (proj3d 0 x * proj3d 1 x) • e3d 2 := by
    funext x; refine ext_fin3 ?_ ?_ ?_ <;>
      simp [fResonant3D, EResonant3D, proj3d, e3d, EuclideanSpace.single]
  have hmul : HasFDerivAt (fun x ↦ proj3d 0 x * proj3d 1 x)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    convert (proj3d 0).hasFDerivAt.mul (proj3d 1).hasFDerivAt using 1; simp [proj3d]
  rw [heq]; convert! EResonant3D.hasFDerivAt.add (hmul.smul_const (e3d 2)) using 1; simp
/-- Explicit Jacobian identification `fderiv ℝ fResonant3D 0 = EResonant3D`. -/
@[simp] theorem fderiv_fResonant3D_zero : fderiv ℝ fResonant3D 0 = EResonant3D :=
  hasFDerivAt_fResonant3D_zero.fderiv
/-- Eigenstructure of `EResonant3D = diag(1, -2, -1)` and left eigenvector `proj 2` (`λ = -1`). -/
theorem EResonant3D_eigenstructure :
    (∀ x : EuclideanSpace ℝ (Fin 3), EResonant3D x 0 = 1 * x 0 ∧
      EResonant3D x 1 = (-2 : ℝ) * x 1 ∧ EResonant3D x 2 = (-1 : ℝ) * x 2) ∧
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ≠ 0 ∧
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ fResonant3D 0) =
      (-1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) := by
  refine ⟨fun x ↦ by simp [EResonant3D, EuclideanSpace.single], fun h0 ↦ ?_, ?_⟩
  · have h1 : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (e3d 2) = 0 := by rw [h0]; simp
    simp [e3d, EuclideanSpace.single] at h1
  · rw [fderiv_fResonant3D_zero]; ext x; simp [EResonant3D, EuclideanSpace.single]
/-- At `t = 0`, `sResonant3D 0` acts as the identity on `ℝ³`. -/
@[simp] theorem sResonant3D_zero (x : EuclideanSpace ℝ (Fin 3)) : sResonant3D 0 x = x := by
  refine ext_fin3 ?_ ?_ ?_ <;> simp [sResonant3D]
/-- For every initial state `x`, `t ↦ sResonant3D t x` solves `γ' t = fResonant3D (γ t)`. -/
theorem hasDerivAt_sResonant3D (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ sResonant3D r x) (fResonant3D (sResonant3D t x)) t := by
  have hc₀ := (Real.hasDerivAt_exp t).const_mul (x 0)
  have hc₁ := ((Real.hasDerivAt_exp (-2 * t)).comp t
    ((hasDerivAt_id t).const_mul (-2 : ℝ))).const_mul (x 1)
  have hc₂ := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
    ((hasDerivAt_const t (x 2)).add (((hasDerivAt_id t).mul_const (x 0)).mul_const (x 1)))
  rw [show (fun r : ℝ ↦ sResonant3D r x) = fun r ↦
      (x 0 * Real.exp r) • e3d 0 + (x 1 * Real.exp (-2 * r)) • e3d 1 +
        (Real.exp (-r) * (x 2 + r * x 0 * x 1)) • e3d 2 from
      funext fun _ ↦ toLp_triple_eq_smul _ _ _]
  convert! ((hc₀.smul_const (e3d 0)).add (hc₁.smul_const (e3d 1))).add (hc₂.smul_const (e3d 2))
    using 1
  refine ext_fin3 (by simp [fResonant3D, sResonant3D, e3d, EuclideanSpace.single])
    (by simp [fResonant3D, sResonant3D, e3d, EuclideanSpace.single]; ring) ?_
  simp only [fResonant3D, sResonant3D, e3d, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.single, PiLp.single_apply, Matrix.cons_val, Fin.isValue]; norm_num
  rw [show -(2 * t) = -t + -t by ring, Real.exp_add,
    show x 0 * Real.exp t * (x 1 * (Real.exp (-t) * Real.exp (-t))) =
      (Real.exp t * Real.exp (-t)) * Real.exp (-t) * (x 0 * x 1) by ring,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring

private lemma resonant3D_exp_mul_apply_eq {U : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (hpde : ∀ x ∈ U, fderiv ℝ φ x (fResonant3D x) = (-1 : ℝ) * φ x)
    {x : EuclideanSpace ℝ (Fin 3)} {T : ℝ} (hT : 0 ≤ T)
    (hmem : ∀ t ∈ Icc 0 T, sResonant3D t x ∈ U) :
    Real.exp T * φ (sResonant3D T x) = φ x := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t * φ (sResonant3D t x)
  have hg : ∀ t ∈ Icc 0 T, HasDerivAt g 0 t := fun t ht ↦ by
    have hφy := (hφ.differentiableOn_one.differentiableAt (hU.mem_nhds (hmem t ht))).hasFDerivAt
    have hcomp : HasDerivAt (fun r ↦ φ (sResonant3D r x)) (-φ (sResonant3D t x)) t := by
      convert! hφy.comp_hasDerivAt t (hasDerivAt_sResonant3D x t) using 1
      linarith [hpde (sResonant3D t x) (hmem t ht)]
    convert! (Real.hasDerivAt_exp t).mul hcomp using 1; ring
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hT_pos
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    have h0 : (g T - g 0) / (T - 0) = 0 := by rw [← hslope, (hg c (Ioo_subset_Icc_self hc)).deriv]
    simpa [g, sub_eq_zero] using (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hT_pos.ne')
private lemma fderiv_apply_eq_zero_of_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {r : ℝ} (hr : 0 < r) (hφ0 : DifferentiableAt ℝ φ 0) {v : E}
    (hv : ∀ s : ℝ, |s| < r → φ (s • v) = 0) : fderiv ℝ φ 0 v = 0 := by
  have hL : HasDerivAt (fun s : ℝ ↦ φ (s • v)) (fderiv ℝ φ 0 v) 0 :=
    (by simpa using hφ0.hasFDerivAt : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v)).comp_hasDerivAt 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
  have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ φ (s • v) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
    exact (hv s (by simpa [Real.dist_eq] using hs)).symm
  exact (hL.congr_of_eventuallyEq hev).deriv.symm.trans (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv
private lemma tendsto_inv_mul_of_hasFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {x₀ v : E} (hφ0 : φ x₀ = 0) (hφ : DifferentiableAt ℝ φ x₀)
    {c : ℝ → ℝ} {δ : ℝ → E} (hc_pos : ∀ᶠ T in atTop, 0 < c T) (hc0 : Tendsto c atTop (𝓝 0))
    (hu : Tendsto (fun T ↦ (c T)⁻¹ • δ T) atTop (𝓝 v)) :
    Tendsto (fun T ↦ (c T)⁻¹ * φ (x₀ + δ T)) atTop (𝓝 (fderiv ℝ φ x₀ v)) := by
  let D : E →L[ℝ] ℝ := fderiv ℝ φ x₀
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have hmul : Tendsto (fun T ↦ c T • ((c T)⁻¹ • δ T)) atTop (𝓝 ((0 : ℝ) • v)) := hc0.smul hu
    rw [zero_smul] at hmul; exact hmul.congr' (hc_pos.mono fun T hT ↦ by rw [smul_inv_smul₀ hT.ne'])
  have hquot : Tendsto (fun T ↦ ‖δ T‖⁻¹ * ‖φ (x₀ + δ T) - D (δ T)‖) atTop (𝓝 0) :=
    ((hasFDerivAt_iff_tendsto.mp hφ.hasFDerivAt).comp
      (by simpa using tendsto_const_nhds.add hδ0)).congr fun T ↦ by simp [hφ0, D]
  have herr : Tendsto (fun T ↦ (c T)⁻¹ * (φ (x₀ + δ T) - D (δ T))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hprod := hu.norm.mul hquot; rw [mul_zero] at hprod
    refine hprod.congr' (hc_pos.mono fun T hT ↦ ?_); dsimp only
    by_cases hδ : δ T = 0
    · simp [hδ, hφ0]
    · rw [norm_smul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
      field_simp [norm_ne_zero_iff.mpr hδ]
  have hlin : Tendsto (fun T ↦ (c T)⁻¹ * D (δ T)) atTop (𝓝 (D v)) :=
    ((D.continuous.tendsto v).comp hu).congr fun T ↦ by simp [map_smul, smul_eq_mul]
  simpa [mul_sub, sub_add_cancel, D] using herr.add hlin
private lemma tendsto_exp_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {x₀ v : E} (hφ0 : φ x₀ = 0) (hφ : DifferentiableAt ℝ φ x₀) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ ↦ Real.exp (k * t) * φ (x₀ + Real.exp (-k * t) • v))
      atTop (𝓝 (fderiv ℝ φ x₀ v)) := by
  have hc0 : Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  have hu : Tendsto (fun t : ℝ ↦ (Real.exp (-k * t))⁻¹ • (Real.exp (-k * t) • v)) atTop (𝓝 v) :=
    tendsto_const_nhds.congr fun _ ↦ by rw [inv_smul_smul₀ (Real.exp_ne_zero _)]
  exact (tendsto_inv_mul_of_hasFDerivAt_zero hφ0 hφ (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    hc0 hu).congr fun _ ↦ by simp [neg_mul, Real.exp_neg]

/-- **Resonant saddle obstruction theorem**: on any open `U ∋ 0` in `ℝ³`, every `ContDiffOn ℝ 1`
solution `φ` of `fderiv ℝ φ x (fResonant3D x) = (-1) * φ x` satisfies `fderiv ℝ φ 0 = 0`. -/
theorem resonant3D_fderiv_zero_of_contDiffOn_koopmanPDE
    {U : Set (EuclideanSpace ℝ (Fin 3))} {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU : IsOpen U) (h0U : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hpde : ∀ x ∈ U, fderiv ℝ φ x (fResonant3D x) = (-1 : ℝ) * φ x) : fderiv ℝ φ 0 = 0 := by
  obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hdiff (x) (hx : x ∈ U) : DifferentiableAt ℝ φ x :=
    hφ.differentiableOn_one.differentiableAt (hU.mem_nhds hx)
  have hsmul_U {c : ℝ} (i : Fin 3) (hc : |c| < r) : c • e3d i ∈ U :=
    hrU (by simpa [dist_zero_right, norm_smul, norm_e3d] using hc)
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hφ0 : φ 0 = 0 := by
    have h0 := hpde 0 h0U; simp only [fResonant3D_zero, map_zero] at h0; linarith
  have hs_ab (u a b : ℝ) : sResonant3D u (a • e3d 0 + b • e3d 1) =
      (a * Real.exp u) • e3d 0 + (b * Real.exp (-2 * u)) • e3d 1 +
        (u * Real.exp (-u) * a * b) • e3d 2 := by
    refine ext_fin3 (by simp [sResonant3D, e3d, EuclideanSpace.single])
      (by simp [sResonant3D, e3d, EuclideanSpace.single]) ?_
    simp [sResonant3D, e3d, EuclideanSpace.single]; ring
  have hs_e0 (u c : ℝ) : sResonant3D u (c • e3d 0) = (c * Real.exp u) • e3d 0 := by
    simpa using hs_ab u c 0
  have hs_e1 (u c : ℝ) : sResonant3D u (c • e3d 1) = (c * Real.exp (-2 * u)) • e3d 1 := by
    simpa using hs_ab u 0 c
  have hφ_e0 : ∀ a : ℝ, |a| < r → φ (a • e3d 0) = 0 := fun a ha ↦ by
    have hconst (t : ℝ) (ht : 0 ≤ t) :
        Real.exp (-t) * φ ((a * Real.exp (-t)) • e3d 0) = φ (a • e3d 0) := by
      have hseg : ∀ u ∈ Icc 0 t, sResonant3D u ((a * Real.exp (-t)) • e3d 0) ∈ U := fun u hu ↦ by
        rw [hs_e0, mul_assoc, ← Real.exp_add]; refine hsmul_U 0 ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (abs_nonneg a)
          (Real.exp_le_one_iff.mpr (by linarith [hu.2]))).trans_lt ha
      have heq := resonant3D_exp_mul_apply_eq hU hφ hpde ht hseg
      rw [hs_e0, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at heq
      rw [← heq, ← mul_assoc, ← Real.exp_add]; simp
    have htend0 : Tendsto (fun t : ℝ ↦ (a * Real.exp (-t)) • e3d 0) atTop (𝓝 0) := by
      simpa using (hexp0.const_mul a).smul_const (e3d 0)
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * φ ((a * Real.exp (-t)) • e3d 0))
        atTop (𝓝 0) := by
      simpa [hφ0] using hexp0.mul ((hdiff 0 h0U).continuousAt.tendsto.comp htend0)
    exact (tendsto_nhds_unique
      (hlim.congr' (eventually_ge_atTop 0 |>.mono hconst)) tendsto_const_nhds).symm
  have hd_e0 := fderiv_apply_eq_zero_of_smul_eq_zero hr_pos (hdiff 0 h0U) hφ_e0
  have hφ_e1 : ∀ b : ℝ, |b| < r → φ (b • e3d 1) = 0 := fun b hb ↦ by
    have hconst (t : ℝ) (ht : 0 ≤ t) :
        Real.exp (-t) * (Real.exp (2 * t) * φ ((b * Real.exp (-2 * t)) • e3d 1)) =
          φ (b • e3d 1) := by
      have hseg : ∀ u ∈ Icc 0 t, sResonant3D u (b • e3d 1) ∈ U := fun u hu ↦ by
        rw [hs_e1]; refine hsmul_U 1 ?_; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (abs_nonneg b)
          (Real.exp_le_one_iff.mpr (by linarith [hu.1]))).trans_lt hb
      have heq := resonant3D_exp_mul_apply_eq hU hφ hpde ht hseg; rw [hs_e1] at heq
      rw [show 2 * t = t + t by ring, Real.exp_add, mul_assoc (Real.exp t), heq, ← mul_assoc,
        ← Real.exp_add]; simp
    have hslope : Tendsto (fun t : ℝ ↦ Real.exp (2 * t) * φ ((b * Real.exp (-2 * t)) • e3d 1))
        atTop (𝓝 (fderiv ℝ φ 0 (b • e3d 1))) :=
      (tendsto_exp_mul_smul hφ0 (hdiff 0 h0U) two_pos).congr fun _ ↦ by
        simp only [zero_add, smul_smul, mul_comm _ b]
    have hlim : Tendsto
        (fun t : ℝ ↦ Real.exp (-t) * (Real.exp (2 * t) * φ ((b * Real.exp (-2 * t)) • e3d 1)))
        atTop (𝓝 0) := by simpa using hexp0.mul hslope
    exact (tendsto_nhds_unique
      (hlim.congr' (eventually_ge_atTop 0 |>.mono hconst)) tendsto_const_nhds).symm
  have hd_e1 := fderiv_apply_eq_zero_of_smul_eq_zero hr_pos (hdiff 0 h0U) hφ_e1
  have hd_a_e2 : ∀ a ∈ Ioo (0 : ℝ) (min (r / 3) 1), fderiv ℝ φ (a • e3d 0) (e3d 2) = 0 := by
    rintro a ⟨ha0, ha_hi⟩
    have ha_r3 : a < r / 3 := ha_hi.trans_le (min_le_left _ _)
    have ha_1 : a < 1 := ha_hi.trans_le (min_le_right _ _)
    have ha_r : |a| < r := by rw [abs_of_pos ha0]; linarith
    let c : ℝ → ℝ := fun T ↦ T * a ^ 2 * Real.exp (-2 * T)
    let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun T ↦
      (a * Real.exp (-2 * T)) • e3d 1 + (c T) • e3d 2
    have hrel (T : ℝ) (hT1 : 1 ≤ T) : (c T)⁻¹ * φ (a • e3d 0 + δ T) =
        (T * a ^ 2)⁻¹ * (Real.exp T * φ ((a * Real.exp (-T)) • e3d 0 + a • e3d 1)) := by
      have hseg : ∀ t ∈ Icc 0 T,
          sResonant3D t ((a * Real.exp (-T)) • e3d 0 + a • e3d 1) ∈ U := fun t ht ↦ by
        apply hrU; rw [Metric.mem_ball, dist_zero_right, hs_ab,
          show a * Real.exp (-T) * Real.exp t = a * Real.exp (t - T) by
            rw [mul_assoc, ← Real.exp_add, sub_eq_neg_add],
          show t * Real.exp (-t) * (a * Real.exp (-T)) * a =
            t * Real.exp (-t) * Real.exp (-T) * a ^ 2 by ring]
        have hc0 : ‖(a * Real.exp (t - T)) • e3d 0‖ ≤ a := by
          rw [norm_smul, norm_e3d, mul_one, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right ha0.le (Real.exp_le_one_iff.mpr (by linarith [ht.2]))
        have hc1 : ‖(a * Real.exp (-2 * t)) • e3d 1‖ ≤ a := by
          rw [norm_smul, norm_e3d, mul_one, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right ha0.le (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
        have hte : t * Real.exp (-t) ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t)
            (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
        have hp : t * Real.exp (-t) * Real.exp (-T) ≤ 1 * 1 :=
          mul_le_mul hte (Real.exp_le_one_iff.mpr (by linarith : -T ≤ 0))
            (Real.exp_pos _).le zero_le_one
        have hc2 : ‖(t * Real.exp (-t) * Real.exp (-T) * a ^ 2) • e3d 2‖ ≤ a := by
          rw [norm_smul, norm_e3d, mul_one, Real.norm_of_nonneg (by have := ht.1; positivity)]
          exact (mul_le_mul hp (by nlinarith : a ^ 2 ≤ a) (sq_nonneg a) (by norm_num)).trans_eq
            (by ring)
        linarith [norm_add_le ((a * Real.exp (t - T)) • e3d 0 + (a * Real.exp (-2 * t)) • e3d 1)
          ((t * Real.exp (-t) * Real.exp (-T) * a ^ 2) • e3d 2),
          norm_add_le ((a * Real.exp (t - T)) • e3d 0) ((a * Real.exp (-2 * t)) • e3d 1)]
      have hend : sResonant3D T ((a * Real.exp (-T)) • e3d 0 + a • e3d 1) = a • e3d 0 + δ T := by
        rw [hs_ab]; dsimp only [δ, c]
        rw [mul_assoc a, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, add_assoc]
        refine congrArg (fun z : ℝ ↦ a • e3d 0 + ((a * Real.exp (-2 * T)) • e3d 1 + z • e3d 2)) ?_
        rw [show -2 * T = -T + -T by ring, Real.exp_add]; ring
      have heq := resonant3D_exp_mul_apply_eq hU hφ hpde (by linarith) hseg; rw [hend] at heq
      have hφ_eq : φ (a • e3d 0 + δ T) =
          Real.exp (-T) * φ ((a * Real.exp (-T)) • e3d 0 + a • e3d 1) := by
        rw [← heq, ← mul_assoc, ← Real.exp_add]; simp
      have hT_ne : T ≠ 0 := by linarith
      have hexpT : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
      dsimp only [c]; rw [hφ_eq, show -2 * T = -T + -T by ring, Real.exp_add]
      field_simp [hT_ne, ha0.ne', Real.exp_ne_zero (-T)]
      rw [mul_comm _ (Real.exp T), ← mul_assoc, hexpT, one_mul]
    have hslope : Tendsto
        (fun T : ℝ ↦ Real.exp T * φ ((a * Real.exp (-T)) • e3d 0 + a • e3d 1))
        atTop (𝓝 (fderiv ℝ φ (a • e3d 1) (a • e3d 0))) :=
      (tendsto_exp_mul_smul (hφ_e1 a ha_r) (hdiff _ (hsmul_U 1 ha_r)) zero_lt_one).congr
        fun _ ↦ by simp only [one_mul, neg_one_mul, add_comm (a • e3d 1), smul_smul, mul_comm _ a]
    have hinv : Tendsto (fun T : ℝ ↦ (T * a ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [mul_inv, mul_comm] using tendsto_inv_atTop_zero.const_mul ((a ^ 2)⁻¹)
    have hrhs : Tendsto
        (fun T : ℝ ↦ (T * a ^ 2)⁻¹ * (Real.exp T * φ ((a * Real.exp (-T)) • e3d 0 + a • e3d 1)))
        atTop (𝓝 0) := by simpa using hinv.mul hslope
    have hc_zero : Tendsto c atTop (𝓝 0) := by
      have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul (a ^ 2 * 2⁻¹)
      rw [mul_zero] at hmul
      exact hmul.congr fun T ↦ by dsimp only [c, Function.comp_def, id_eq, pow_one]; ring_nf
    have hu : Tendsto (fun T : ℝ ↦ (c T)⁻¹ • δ T) atTop (𝓝 (e3d 2)) := by
      have hmodel : Tendsto (fun T : ℝ ↦ (T⁻¹ * a⁻¹) • e3d 1 + e3d 2) atTop (𝓝 (e3d 2)) := by
        simpa using ((tendsto_inv_atTop_zero.mul_const a⁻¹).smul_const (e3d 1)).add
          tendsto_const_nhds
      refine hmodel.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun T hT1 ↦ ?_)
      have hc_pos : 0 < c T := by dsimp only [c]; positivity
      have hT_ne : T ≠ 0 := by linarith
      dsimp only [δ]; symm; rw [smul_add, smul_smul, inv_smul_smul₀ hc_pos.ne']; congr 2
      dsimp only [c]; field_simp [hT_ne, ha0.ne', Real.exp_ne_zero (-2 * T)]
    have hlhs := tendsto_inv_mul_of_hasFDerivAt_zero (hφ_e0 a ha_r)
      (hdiff (a • e3d 0) (hsmul_U 0 ha_r))
      (eventually_ge_atTop (1 : ℝ) |>.mono fun T _ ↦ by dsimp only [c]; positivity) hc_zero hu
    exact tendsto_nhds_unique hlhs
      (hrhs.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun T hT1 ↦ (hrel T hT1).symm))
  have hd_e2 : fderiv ℝ φ 0 (e3d 2) = 0 := by
    have hsmul0 : Tendsto (fun a : ℝ ↦ a • e3d 0) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3d 0)).continuousAt.tendsto
    have hfderiv0 :=
      ((hφ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds h0U)).tendsto
    have hlim1 : Tendsto (fun a : ℝ ↦ fderiv ℝ φ (a • e3d 0) (e3d 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ 0 (e3d 2))) :=
      (((ContinuousLinearMap.apply ℝ ℝ (e3d 2)).continuous.tendsto _).comp
        (hfderiv0.comp hsmul0) |>.congr fun _ ↦ rfl).mono_left nhdsWithin_le_nhds
    have hev : (fun a : ℝ ↦ fderiv ℝ φ (a • e3d 0) (e3d 2)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : 0 < r / 3) zero_lt_one)] with a ha
      exact hd_a_e2 a ha
    exact tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' hev.symm)
  ext v
  have hv : v = v 0 • e3d 0 + v 1 • e3d 1 + v 2 • e3d 2 := by
    rw [← toLp_triple_eq_smul]; refine ext_fin3 ?_ ?_ ?_ <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, hd_e0, hd_e1, hd_e2]; simp

/-- **Counterexample to unconditional `C¹` Koopman linearization at resonant hyperbolic
equilibria**: for `fResonant3D` on `ℝ³` and `w = proj 2` (eigenvalue `-1`), neither a
`ContDiffOn ℝ 1` homological solution `h` with `fderiv ℝ h 0 = 0` nor a `ContDiffOn ℝ 1` local
conjugacy `χ` with `χ 0 = 0` and `fderiv ℝ χ 0 = id` exists on any open `U ∋ 0`. -/
theorem koopmanLinearization_resonant3D_counterexample :
    let w : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    w ≠ 0 ∧ w.comp (fderiv ℝ fResonant3D 0) = (-1 : ℝ) • w ∧
    (¬ ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (h : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ ContDiffOn ℝ 1 h U ∧ fderiv ℝ h 0 = 0 ∧
        ∀ x ∈ U, fderiv ℝ h x (fResonant3D x) - (-1 : ℝ) * h x +
          w (fResonant3D x - fderiv ℝ fResonant3D 0 x) = 0) ∧
    (¬ ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
        (χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ ContDiffOn ℝ 1 χ U ∧ χ 0 = 0 ∧
        fderiv ℝ χ 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) ∧
        ∀ x ∈ U, ∀ᶠ t in 𝓝 (0 : ℝ),
          χ (sResonant3D t x) = NormedSpace.exp (t • fderiv ℝ fResonant3D 0) (χ x)) := by
  intro w
  have hw_ne : w ≠ 0 := EResonant3D_eigenstructure.2.1
  have hw_eig := EResonant3D_eigenstructure.2.2
  have hobs {U : Set (EuclideanSpace ℝ (Fin 3))} {h : EuclideanSpace ℝ (Fin 3) → ℝ}
      (hU : IsOpen U) (h0U : 0 ∈ U) (hh : ContDiffOn ℝ 1 h U) (hdh0 : fderiv ℝ h 0 = 0)
      (hhom : ∀ x ∈ U, fderiv ℝ h x (fResonant3D x) - (-1 : ℝ) * h x +
        w (fResonant3D x - fderiv ℝ fResonant3D 0 x) = 0) : False := by
    have hpde := (koopmanPDE_iff_homological hU hw_eig hh.differentiableOn_one).mpr hhom
    have hdφ0 :=
      resonant3D_fderiv_zero_of_contDiffOn_koopmanPDE hU h0U (w.contDiff.contDiffOn.add hh) hpde
    have hh0 := (hh.differentiableOn_one.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
    have hdφ : fderiv ℝ (fun y ↦ w y + h y) 0 = w + fderiv ℝ h 0 := (w.hasFDerivAt.add hh0).fderiv
    rw [hdh0, add_zero] at hdφ; exact hw_ne (hdφ.symm.trans hdφ0)
  refine ⟨hw_ne, hw_eig, fun ⟨U, h, hU, h0U, hh, hdh0, hhom⟩ ↦ hobs hU h0U hh hdh0 hhom,
    fun ⟨U, χ, hU, h0U, hχ, hχ0, hdχ0, hconj⟩ ↦ ?_⟩
  have hlin := koopmanLinearization_of_conjugacy hU h0U hw_eig (fun x _ ↦ sResonant3D_zero x)
    (fun x _ ↦ by simpa only [sResonant3D_zero] using hasDerivAt_sResonant3D x 0)
    (fun x hx ↦ (hχ.differentiableOn_one.differentiableAt (hU.mem_nhds hx)).hasFDerivAt)
    hdχ0 hχ0 hconj
  exact hobs hU h0U ((w.contDiff.comp_contDiffOn hχ).sub w.contDiff.contDiffOn)
    hlin.2.2.1 hlin.2.2.2.2.2
end ResonantHyperbolicSaddle

/-! ### 3. Concrete nonlinear benchmark systems -/

section ConcreteSystems
/-- The 1D cubic vector field `fCubic x = x - x^3` on `ℝ`. -/
def fCubic (x : ℝ) : ℝ := x - x ^ 3
lemma fCubic_def (x : ℝ) : fCubic x = x - x ^ 3 := rfl
/-- Principal Koopman eigenfunction `φCubic x = x / √(1 - x^2)` for `fCubic` (eigenvalue `1`). -/
noncomputable def φCubic (x : ℝ) : ℝ := x / Real.sqrt (1 - x ^ 2)
@[simp, grind =] lemma φCubic_apply (x : ℝ) : φCubic x = x / Real.sqrt (1 - x ^ 2) := rfl
/-- Explicit derivative of `φCubic` at every `x ∈ (-1, 1)`. -/
theorem hasDerivAt_φCubic {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt φCubic (1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))) x := by
  have hpos : 0 < 1 - x ^ 2 := sub_pos.mpr (by nlinarith [hx.1, hx.2])
  have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
    convert! (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2) using 1; simp
  convert! (hasDerivAt_id x).div (hinner.sqrt hpos.ne') hsqrt_pos.ne' using 1
  dsimp only [id_eq]; field_simp [hpos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring
/-- Exact Koopman PDE for `fCubic`: `fCubic x * deriv φCubic x = 1 * φCubic x` on `(-1, 1)`. -/
theorem cubic_koopmanPDE {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    fCubic x * deriv φCubic x = 1 * φCubic x := by
  have hpos : 0 < 1 - x ^ 2 := sub_pos.mpr (by nlinarith [hx.1, hx.2])
  rw [(hasDerivAt_φCubic hx).deriv, fCubic_def, φCubic_apply, one_mul,
    show x - x ^ 3 = x * (1 - x ^ 2) by ring]; field_simp [hpos.ne']
/-- Non-square-integrability of `φCubic` on `(-1, 1)`. -/
theorem not_integrableOn_φCubic_sq :
    ¬ IntegrableOn (fun x : ℝ ↦ (φCubic x) ^ 2) (Ioo (-1 : ℝ) 1) := by
  intro hint
  have hdom : IntegrableOn (fun x : ℝ ↦ 8 * (φCubic x) ^ 2) (Ioo (1 / 2 : ℝ) 1) :=
    (hint.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl)).const_mul 8
  have hbound : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, ‖(x - 1)⁻¹‖ ≤ 8 * (φCubic x) ^ 2 :=
    fun x ⟨hx_lo, hx_hi⟩ ↦ by
      have hx_pos : 0 < 1 - x := sub_pos.mpr hx_hi
      have hden_pos : 0 < 1 - x ^ 2 := by nlinarith
      rw [norm_inv, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx_hi), neg_sub, φCubic_apply,
        div_pow, Real.sq_sqrt hden_pos.le]
      calc (1 - x)⁻¹ = 8 * ((1 / 4 : ℝ) / (2 * (1 - x))) := by field_simp [hx_pos.ne']; ring
        _ ≤ 8 * (x ^ 2 / (1 - x ^ 2)) := mul_le_mul_of_nonneg_left
            (div_le_div₀ (by positivity) (by nlinarith) hden_pos (by nlinarith)) (by norm_num)
  have hint_ioc : IntegrableOn (fun x : ℝ ↦ (x - 1)⁻¹) (Ioc (1 / 2 : ℝ) 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hdom.mono'
      ((continuous_id.sub continuous_const).measurable.inv).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo hbound))
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ (x - 1)⁻¹) volume (1 / 2 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hint_ioc
  rcases intervalIntegrable_sub_inv_iff.mp hint_iv with hEq | hnot
  · norm_num at hEq
  · exact hnot right_mem_uIcc
/-- On every compact interior subinterval `[a, b] ⊂ (-1, 1)`, `(φCubic ·)^2` is integrable. -/
theorem integrableOn_φCubic_sq_Icc {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    IntegrableOn (fun x : ℝ ↦ (φCubic x) ^ 2) (Icc a b) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (φCubic x) ^ 2) (Icc a b) := fun x hx ↦
    ((hasDerivAt_φCubic ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).continuousAt.pow 2).continuousWithinAt
  exact hcont.integrableOn_Icc
/-- Explicit 2D polynomial vector field on `ℝ²` with linearization eigenvalues `-1` and `3`. -/
def f2d (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-6 * x 1 * ((x 0) ^ 2 - x 1 - 2 * x 0 * (x 1) ^ 2 + (x 1) ^ 4) -
      (x 0 + 4 * (x 0) ^ 2 * x 1 - (x 1) ^ 2 - 8 * x 0 * (x 1) ^ 3 + 4 * (x 1) ^ 5),
    -2 * (x 0 - (x 1) ^ 2) ^ 2 - 3 * ((x 0) ^ 2 - x 1 - 2 * x 0 * (x 1) ^ 2 + (x 1) ^ 4)]
@[simp] lemma f2d_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    f2d x 0 = -6 * x 1 * ((x 0) ^ 2 - x 1 - 2 * x 0 * (x 1) ^ 2 + (x 1) ^ 4) -
      (x 0 + 4 * (x 0) ^ 2 * x 1 - (x 1) ^ 2 - 8 * x 0 * (x 1) ^ 3 + 4 * (x 1) ^ 5) := rfl
@[simp] lemma f2d_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    f2d x 1 = -2 * (x 0 - (x 1) ^ 2) ^ 2 -
      3 * ((x 0) ^ 2 - x 1 - 2 * x 0 * (x 1) ^ 2 + (x 1) ^ 4) := rfl
/-- The origin `0` is an equilibrium of `f2d`. -/
@[simp] lemma f2d_zero : f2d 0 = 0 := by ext i; fin_cases i <;> simp
/-- First exact Koopman eigenfunction `φ2d₁ x = x₀ - x₁²` for `f2d` (eigenvalue `-1`). -/
def φ2d₁ (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 - (x 1) ^ 2
@[simp, grind =] lemma φ2d₁_apply (x : EuclideanSpace ℝ (Fin 2)) : φ2d₁ x = x 0 - (x 1) ^ 2 := rfl
/-- Second exact Koopman eigenfunction `φ2d₂ x = -x₀² + x₁ + 2 x₀ x₁² - x₁⁴` (eigenvalue `3`). -/
def φ2d₂ (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -(x 0) ^ 2 + x 1 + 2 * x 0 * (x 1) ^ 2 - (x 1) ^ 4
@[simp, grind =] lemma φ2d₂_apply (x : EuclideanSpace ℝ (Fin 2)) :
    φ2d₂ x = -(x 0) ^ 2 + x 1 + 2 * x 0 * (x 1) ^ 2 - (x 1) ^ 4 := rfl
private noncomputable def proj2d (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i
private noncomputable def e2d (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
/-- Explicit Fréchet derivative of `φ2d₁`. -/
theorem hasFDerivAt_φ2d₁ (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt φ2d₁ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
      (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  convert! ((proj2d 0).hasFDerivAt (x := x)).sub (((proj2d 1).hasFDerivAt (x := x)).pow 2) using 1
  ext y; simp [proj2d, smul_eq_mul]
/-- Explicit Fréchet derivative of `φ2d₂`. -/
theorem hasFDerivAt_φ2d₂ (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt φ2d₂ ((-2 * x 0 + 2 * (x 1) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (1 + 4 * x 0 * x 1 - 4 * (x 1) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h0 := (proj2d 0).hasFDerivAt (x := x); have h1 := (proj2d 1).hasFDerivAt (x := x)
  convert! (((h0.pow 2).neg.add h1).add ((h0.const_mul 2).mul (h1.pow 2))).sub (h1.pow 4) using 1
  ext y; simp only [add_apply, sub_apply, neg_apply, smul_apply, proj2d, EuclideanSpace.coe_proj,
    smul_eq_mul]; ring
/-- `φ2d₁` satisfies the Koopman PDE `fderiv ℝ φ2d₁ x (f2d x) = (-1) * φ2d₁ x` on `ℝ²`. -/
theorem φ2d₁_koopmanPDE (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ φ2d₁ x (f2d x) = (-1 : ℝ) * φ2d₁ x := by
  rw [(hasFDerivAt_φ2d₁ x).fderiv]; simp only [sub_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, f2d_apply_zero, f2d_apply_one, φ2d₁_apply]; ring
/-- `φ2d₂` satisfies the Koopman PDE `fderiv ℝ φ2d₂ x (f2d x) = 3 * φ2d₂ x` on `ℝ²`. -/
theorem φ2d₂_koopmanPDE (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ φ2d₂ x (f2d x) = (3 : ℝ) * φ2d₂ x := by
  rw [(hasFDerivAt_φ2d₂ x).fderiv]; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, f2d_apply_zero, f2d_apply_one, φ2d₂_apply]; ring
/-- Global polynomial conjugacy map `χ2d x = (φ2d₁ x, φ2d₂ x)` linearizing `f2d`. -/
def χ2d (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[φ2d₁ x, φ2d₂ x]
/-- Explicit polynomial inverse `χ2dInv y = (y₀ + (y₁ + y₀²)², y₁ + y₀²)` of `χ2d`. -/
def χ2dInv (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[y 0 + (y 1 + (y 0) ^ 2) ^ 2, y 1 + (y 0) ^ 2]
@[simp] lemma χ2d_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : χ2d x 0 = φ2d₁ x := rfl
@[simp] lemma χ2d_apply_one (x : EuclideanSpace ℝ (Fin 2)) : χ2d x 1 = φ2d₂ x := rfl
@[simp] lemma χ2d_zero : χ2d 0 = 0 := by ext i; fin_cases i <;> simp [φ2d₁_apply, φ2d₂_apply]
@[simp] lemma χ2dInv_χ2d (x : EuclideanSpace ℝ (Fin 2)) : χ2dInv (χ2d x) = x := by
  refine PiLp.ext ?_; rw [Fin.forall_fin_two]; constructor <;> simp only [χ2dInv, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, χ2d_apply_zero, χ2d_apply_one, φ2d₁_apply,
    φ2d₂_apply] <;> ring
@[simp] lemma χ2d_χ2dInv (y : EuclideanSpace ℝ (Fin 2)) : χ2d (χ2dInv y) = y := by
  refine PiLp.ext ?_; rw [Fin.forall_fin_two]; constructor <;> simp only [χ2d, χ2dInv,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, φ2d₁_apply, φ2d₂_apply] <;> ring
/-- Exact closed-form global flow of `f2d` conjugating `(e^{-t} y₀, e^{3t} y₁)` via `χ2d`. -/
noncomputable def s2d (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  χ2dInv !₂[Real.exp (-t) * φ2d₁ x, Real.exp (3 * t) * φ2d₂ x]
@[simp] lemma s2d_zero (x : EuclideanSpace ℝ (Fin 2)) : s2d 0 x = x := by
  have harg : !₂[Real.exp (-(0 : ℝ)) * φ2d₁ x, Real.exp (3 * 0) * φ2d₂ x] = χ2d x := by
    refine PiLp.ext ?_; rw [Fin.forall_fin_two]; simp [χ2d]
  rw [s2d, harg, χ2dInv_χ2d]
private lemma toLp_pair_eq_smul (a b : ℝ) : !₂[a, b] = a • e2d 0 + b • e2d 1 := by
  refine PiLp.ext ?_; rw [Fin.forall_fin_two]; simp [e2d, EuclideanSpace.single]
/-- Linearization operator `diag(-1, 3)` of `f2d` at the origin. -/
noncomputable def E2d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-1 : ℝ) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (3 : ℝ) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)
private noncomputable def Dχ2d (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (proj2d 0 - (2 * x 1) • proj2d 1).smulRight (e2d 0) +
    ((-2 * x 0 + 2 * (x 1) ^ 2) • proj2d 0 +
      (1 + 4 * x 0 * x 1 - 4 * (x 1) ^ 3) • proj2d 1).smulRight (e2d 1)
private lemma hasFDerivAt_χ2d (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt χ2d (Dχ2d x) x := by
  rw [show χ2d = fun y ↦ (φ2d₁ y) • e2d 0 + (φ2d₂ y) • e2d 1 from
    funext fun y ↦ toLp_pair_eq_smul _ _]
  exact ((hasFDerivAt_φ2d₁ x).smul_const (e2d 0)).add ((hasFDerivAt_φ2d₂ x).smul_const (e2d 1))
private lemma hasDerivAt_s2d (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ s2d r x) (f2d (s2d t x)) t := by
  let y₁ : ℝ → ℝ := fun r ↦ Real.exp (-r) * φ2d₁ x
  let y₂ : ℝ → ℝ := fun r ↦ Real.exp (3 * r) * φ2d₂ x
  have hy₁ : HasDerivAt y₁ (-y₁ t) t := by
    convert! ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const (φ2d₁ x) using 1
    simp [y₁]
  have hy₂ : HasDerivAt y₂ (3 * y₂ t) t := by
    convert! ((Real.hasDerivAt_exp (3 * t)).comp t
      ((hasDerivAt_id t).const_mul (3 : ℝ))).mul_const (φ2d₂ x) using 1; simp [y₂]; ring
  have hs₁ := hy₂.add (hy₁.pow 2); have hs₀ := hy₁.add (hs₁.pow 2)
  rw [show (fun r : ℝ ↦ s2d r x) = fun r ↦
      (y₁ r + (y₂ r + y₁ r ^ 2) ^ 2) • e2d 0 + (y₂ r + y₁ r ^ 2) • e2d 1 from
    funext fun r ↦ toLp_pair_eq_smul _ _]
  convert! (hs₀.smul_const (e2d 0)).add (hs₁.smul_const (e2d 1)) using 1
  refine PiLp.ext ?_; rw [Fin.forall_fin_two]
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  constructor <;> simp [f2d_apply_zero, f2d_apply_one, s2d, χ2dInv, e2d,
    EuclideanSpace.single, y₁, y₂, h01, h10] <;> ring
private lemma exp_smul_E2d_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    NormedSpace.exp (t • E2d) y = !₂[Real.exp (-t) * y 0, Real.exp (3 * t) * y 1] := by
  have hy : y = (y 0) • e2d 0 + (y 1) • e2d 1 := by
    rw [← toLp_pair_eq_smul]; refine PiLp.ext ?_; rw [Fin.forall_fin_two]; simp
  have hexp_i {i : Fin 2} {c : ℝ} (hc : E2d (e2d i) = c • e2d i) :
      NormedSpace.exp (t • E2d) (e2d i) = Real.exp (c * t) • e2d i := by
    simpa only [← Real.exp_eq_exp_ℝ] using ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • E2d)
      (by rw [smul_apply, hc, smul_smul, mul_comm])
  have hexp0 : NormedSpace.exp (t • E2d) (e2d 0) = Real.exp (-t) • e2d 0 := by
    simpa using hexp_i (c := -1)
      (by refine PiLp.ext ?_; rw [Fin.forall_fin_two]; simp [E2d, e2d, EuclideanSpace.single])
  have hexp1 := hexp_i (i := 1) (c := 3)
    (by refine PiLp.ext ?_; rw [Fin.forall_fin_two]; simp [E2d, e2d, EuclideanSpace.single])
  conv_lhs => rw [hy]
  rw [map_add, map_smul, map_smul, hexp0, hexp1, smul_smul, smul_smul,
    mul_comm (y 0), mul_comm (y 1), ← toLp_pair_eq_smul]
private lemma hasFDerivAt_zero_mul {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd₁ : DifferentiableAt ℝ g₁ 0) (hd₂ : DifferentiableAt ℝ g₂ 0)
    (hg₁ : g₁ 0 = 0) (hg₂ : g₂ 0 = 0) :
    HasFDerivAt (fun x ↦ g₁ x * g₂ x) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  convert hd₁.hasFDerivAt.mul hd₂.hasFDerivAt using 1; simp [hg₁, hg₂]
/-- The Fréchet derivative of `f2d` at `0` equals `E2d = diag(-1, 3)`. -/
theorem hasFDerivAt_f2d_zero : HasFDerivAt f2d E2d 0 := by
  let r₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 6 * φ2d₂ x - 4 * (φ2d₁ x) ^ 2 + proj2d 1 x
  have heq : f2d = fun x ↦ E2d x + (proj2d 1 x * r₀ x) • e2d 0 +
      (φ2d₁ x * (-5 * φ2d₁ x)) • e2d 1 := by
    funext x; refine PiLp.ext ?_; rw [Fin.forall_fin_two]
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    constructor <;> simp [r₀, E2d, proj2d, e2d, f2d_apply_zero, f2d_apply_one, φ2d₁_apply,
      φ2d₂_apply, EuclideanSpace.single, h01, h10] <;> ring
  have hφ1 := (hasFDerivAt_φ2d₁ 0).differentiableAt
  have hφ2 := (hasFDerivAt_φ2d₂ 0).differentiableAt
  have hm0 := hasFDerivAt_zero_mul (g₂ := r₀) (proj2d 1).differentiableAt
    (((hφ2.const_mul 6).sub ((hφ1.pow 2).const_mul 4)).add (proj2d 1).differentiableAt)
    (by simp [proj2d]) (by simp [r₀, proj2d, φ2d₁_apply, φ2d₂_apply])
  have hm1 := hasFDerivAt_zero_mul (g₂ := fun x ↦ -5 * φ2d₁ x) hφ1 (hφ1.const_mul (-5))
    (by simp [φ2d₁_apply]) (by simp [φ2d₁_apply])
  rw [heq]
  convert! (E2d.hasFDerivAt.add (hm0.smul_const (e2d 0))).add (hm1.smul_const (e2d 1)) using 1
  ext y i; fin_cases i <;> simp [e2d, EuclideanSpace.single]

/-- **Intended-domain instantiation of `koopmanLinearization_of_conjugacy` on the 2D polynomial
system** (`λ₁ = -1, λ₂ = 3`): `E2d = fderiv ℝ f2d 0`, `χ2d` conjugates `s2d` to
`exp (t • fderiv ℝ f2d 0)` with `χ2d 0 = 0` and `Dχ2d 0 = id`, and `φ2d₁, φ2d₂` decompose as `w + h`
solving the Koopman PDE and homological equation on `ℝ²` with `h 0 = 0` and `fderiv ℝ h 0 = 0`. -/
theorem poly2d_linearization :
    let w₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let w₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w₁ (χ2d x) - w₁ x
    let h₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w₂ (χ2d x) - w₂ x
    fderiv ℝ f2d 0 = E2d ∧ (∀ t : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
      χ2d (s2d t p) = NormedSpace.exp (t • fderiv ℝ f2d 0) (χ2d p)) ∧
    (h₁ 0 = 0 ∧ fderiv ℝ h₁ 0 = 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ h₁ x (f2d x) - (-1 : ℝ) * h₁ x + w₁ (f2d x - fderiv ℝ f2d 0 x) = 0) ∧
    (h₂ 0 = 0 ∧ fderiv ℝ h₂ 0 = 0 ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ h₂ x (f2d x) - (3 : ℝ) * h₂ x + w₂ (f2d x - fderiv ℝ f2d 0 x) = 0) := by
  intro w₁ w₂ h₁ h₂
  have hE : fderiv ℝ f2d 0 = E2d := hasFDerivAt_f2d_zero.fderiv
  have hconj_all (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
      χ2d (s2d t p) = NormedSpace.exp (t • fderiv ℝ f2d 0) (χ2d p) := by
    rw [hE, s2d, χ2d_χ2dInv, exp_smul_E2d_apply, χ2d_apply_zero, χ2d_apply_one]
  have hDχ0 : Dχ2d 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext y i; fin_cases i <;> simp [Dχ2d, proj2d, e2d, EuclideanSpace.single]
  have hlin {w : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {lam : ℝ}
      (hw : w.comp (fderiv ℝ f2d 0) = lam • w) :=
    koopmanLinearization_of_conjugacy isOpen_univ (mem_univ 0) hw (fun x _ ↦ s2d_zero x)
      (fun x _ ↦ by simpa only [s2d_zero] using hasDerivAt_s2d x 0) (fun x _ ↦ hasFDerivAt_χ2d x)
      hDχ0 χ2d_zero (fun x _ ↦ Eventually.of_forall fun t ↦ hconj_all t x)
  have h₁_res := hlin (w := w₁) (lam := -1)
    (by rw [hE]; ext y; simp [w₁, E2d, EuclideanSpace.single])
  have h₂_res := hlin (w := w₂) (lam := 3)
    (by rw [hE]; ext y; simp [w₂, E2d, EuclideanSpace.single])
  exact ⟨hE, hconj_all, ⟨h₁_res.2.1, h₁_res.2.2.1, fun x ↦ h₁_res.2.2.2.2.2 x (mem_univ x)⟩,
    ⟨h₂_res.2.1, h₂_res.2.2.1, fun x ↦ h₂_res.2.2.2.2.2 x (mem_univ x)⟩⟩

/-- Hyperbolic 2D spiral-focus vector field `fSpiral2d x = (-x₀ - x₁, x₀ - x₁)` on `ℝ²`. -/
def fSpiral2d (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-x 0 - x 1, x 0 - x 1]
/-- **Complex-eigenvalue (`𝕜 = ℂ`) hyperbolic focus witness** instantiating
`koopmanLinearization_of_conjugacy` on `fSpiral2d` (`lam = -1 + i`, `lam.im = 1 ≠ 0`, `χ = id`). -/
theorem spiralFocus2d :
    let w : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
      Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))
    let lam : ℂ := -1 + Complex.I
    w ≠ 0 ∧ lam.re = -1 ∧ lam.im = 1 ∧ lam.im ≠ 0 ∧ w.comp (fderiv ℝ fSpiral2d 0) = lam • w ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ w x (fSpiral2d x) = lam * w x := by
  intro w lam
  let E_sp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-proj2d 0 - proj2d 1).smulRight (e2d 0) + (proj2d 0 - proj2d 1).smulRight (e2d 1)
  have hf_eq : fSpiral2d = ⇑E_sp := funext fun x ↦ by
    refine PiLp.ext ?_; rw [Fin.forall_fin_two]
    simp [fSpiral2d, E_sp, proj2d, e2d, EuclideanSpace.single]
  have hfderiv : fderiv ℝ fSpiral2d 0 = E_sp := by rw [hf_eq]; exact E_sp.hasFDerivAt.fderiv
  have hw : w.comp (fderiv ℝ fSpiral2d 0) = lam • w := by
    rw [hfderiv]; ext x; apply Complex.ext <;>
      simp [w, lam, E_sp, proj2d, e2d, EuclideanSpace.single] <;> ring
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have h1 : w (e2d 0) = 0 := by rw [h0]; simp
    simp [w, e2d, EuclideanSpace.single] at h1
  have hlin := koopmanLinearization_of_conjugacy (f := fSpiral2d)
    (s := fun t x ↦ NormedSpace.exp (t • E_sp) x) (χ := id)
    (Dχ := fun _ ↦ ContinuousLinearMap.id ℝ _) isOpen_univ (mem_univ 0) (hfderiv ▸ hw)
    (fun x _ ↦ by simp [NormedSpace.exp_zero]) (fun x _ ↦ by
      rw [hf_eq]; simpa [NormedSpace.exp_zero] using
        (hasDerivAt_exp_smul_const E_sp (0 : ℝ)).clm_apply (hasDerivAt_const (0 : ℝ) x))
    (fun x _ ↦ hasFDerivAt_id x) rfl rfl (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl)
  exact ⟨hw_ne, by simp [lam], by simp [lam], by simp [lam], hw,
    fun x ↦ hlin.2.2.2.2.1 x (mem_univ x)⟩
end ConcreteSystems

end Papers.arxiv_2603_06872
