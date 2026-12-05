module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Conformal Patch Trees and Canonical Self-Similar Conformal Trees

Formalization of Section 4.3, Subsubsection 4.3.1, and the conformal classification links in
Section 4.4 of Henk Mulder, *Analytic patch trees: branch interface
inheritance and fractal dimension fields* (`arXiv:2606.06400v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `complexToEuclidean2`, `prodL2ToComplex`: real-linear isometric bridges between `ℂ`,
  `EuclideanSpace ℝ (Fin 2)`, and the Euclidean $L^2$ product `WithLp 2 (ℝ × ℝ)`.
- `SatisfiesLogPolarCR`, `satisfiesLogPolarCR_def`, `satisfiesLogPolarCR_iff`: log-polar
  Cauchy–Riemann system for real-analytic generator fields $(\rho, \theta)$ with $\rho > 0$.
- `conformalLogField`, `analyticOnNhd_conformalLogField`,
  `exists_holomorphic_primitive_exp_conformalLogField`: complex-analyticity of
  $\phi(z) = \log \rho + i \theta$ and construction of a holomorphic primitive $F$ of
  $e^{\phi(z)}$ on convex open domains via radial path integration.
- `conformalPatchRealisation`, `thm_conformal_patch_tree`, `thm_conformal_patch_tree_prodL2`,
  `thm_conformal_patch_tree_on_convex`: local conformality of $F$ and $\gamma$, induced metric
  $g = \rho^2 I$, orthogonality and equal speed of coordinate foliations, and partial derivative
  formulas along $s_1$ and $s_2$.
- `canonicalConformalField`, `canonicalConformalMap`, `thm_canonical_selfsimilar`,
  `thm_canonical_selfsimilar_contractive`, `thm_canonical_selfsimilar_fixedPoint`,
  `thm_canonical_selfsimilar_fixedPoint_of_contractive`: canonical affine conformal field
  $\phi(z) = A + k z$ ($k \neq 0$), similarity evolution $F(z + i L) = a F(z) + b$ with
  $a = e^{i k L}$ and $b = (1 - a) F_0$, contraction criterion $|a| = e^{-\mathrm{Im}(k) L} < 1$,
  and fixed point $F_* = b / (1 - a) = F_0$.
- `rem_canonical_base_interface_arc_spiral_and_iterates`: base interface $\Gamma_0(s_1)$, circular
  arc ($\mathrm{Re}(k) = 0$) and logarithmic spiral regimes, generation iterates
  $\Gamma_n(s_1) = F_0 + a^n (\Gamma_0(s_1) - F_0)$, and convergence $\Gamma_n(s_1) \to F_0$.
- `canonicalRho`, `canonicalTheta`, `satisfiesLogPolarCR_canonical`,
  `canonical_is_conformal_patch_tree`, `complexSimilarity`,
  `canonical_interface_evolution_similarity`: embedding of canonical self-similar conformal trees
  inside the general conformal patch tree class and similarity orbit classification.
- `counterexample_canonical_selfsimilar_k_zero`,
  `counterexample_canonical_selfsimilar_k_zero_witness`: counterexample at $k = 0$ showing that
  holomorphic primitives of $e^A$ evolve by translation rather than scaling.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 4.3, `\eqref{eq:CR_equations}`, Theorem 4.1: `SatisfiesLogPolarCR`, `conformalLogField`,
    `analyticOnNhd_conformalLogField`, `exists_holomorphic_primitive_exp_conformalLogField`,
    `thm_conformal_patch_tree`, `thm_conformal_patch_tree_prodL2`,
    `thm_conformal_patch_tree_on_convex`.
  - Subsubsection 4.3.1, Theorem 4.2: `canonicalConformalField`, `canonicalConformalMap`,
    `thm_canonical_selfsimilar`, `thm_canonical_selfsimilar_contractive`,
    `thm_canonical_selfsimilar_fixedPoint`, `thm_canonical_selfsimilar_fixedPoint_of_contractive`.
  - Subsubsection 4.3.1, Remark 4.3: `rem_canonical_base_interface_arc_spiral_and_iterates`.
  - Section 4.4: `satisfiesLogPolarCR_canonical`,
    `canonical_is_conformal_patch_tree`, `complexSimilarity`,
    `canonical_interface_evolution_similarity`.

## Formalization Notes

- In Theorem 4.2, the statement omits $k \neq 0$ (and
  $e^{i k L} \neq 1$ in $F_* = b / (1 - a)$). For $k = 0$ and $L > 0$, $\phi(z) = A$ is constant
  and any holomorphic primitive $F$ of $e^{\phi(z)} = e^A$ has the linear form $F(z) = e^A z + F_0$,
  so $F(z + i L) = F(z) + i L e^A \neq a F(z) + b$ where $a = 1$ and $b = 0$. See
  `counterexample_canonical_selfsimilar_k_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_06400

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Euclidean and Complex Coordinate Bridges -/

section CoordinateBridges

/-- Canonical real-linear isometric equivalence between `ℂ` and `EuclideanSpace ℝ (Fin 2)`
mapping `z` to `!₂[z.re, z.im]`. -/
def complexToEuclidean2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

theorem complexToEuclidean2_def :
    complexToEuclidean2 = Complex.orthonormalBasisOneI.repr :=
  rfl

@[simp, grind =]
theorem complexToEuclidean2_apply (z : ℂ) :
    complexToEuclidean2 z = !₂[z.re, z.im] :=
  rfl

theorem complexToEuclidean2_apply_zero (z : ℂ) :
    complexToEuclidean2 z 0 = z.re :=
  rfl

theorem complexToEuclidean2_apply_one (z : ℂ) :
    complexToEuclidean2 z 1 = z.im :=
  rfl

@[simp, grind =]
theorem complexToEuclidean2_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexToEuclidean2.symm x = ⟨x 0, x 1⟩ := by
  rw [complexToEuclidean2_def, Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp

@[grind =]
theorem complexToEuclidean2_inner (z w : ℂ) :
    inner ℝ (complexToEuclidean2 z) (complexToEuclidean2 w) = z.re * w.re + z.im * w.im := by
  rw [complexToEuclidean2.inner_map_map, Complex.inner]
  simp [mul_comm]

/-- Canonical real-linear isometric equivalence between the Euclidean $L^2$ product
`WithLp 2 (ℝ × ℝ)` and `ℂ`, mapping `(s₁, s₂)` to `s₁ + i s₂`. -/
def prodL2ToComplex : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] ℂ where
  __ := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).trans
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun z ↦ (z.re, z.im)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by apply Complex.ext <;> simp
      map_add' := fun p q ↦ by apply Complex.ext <;> simp
      map_smul' := fun r p ↦ by apply Complex.ext <;> simp }
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      Complex.sq_norm, Complex.normSq_apply]
    simp [sq]

theorem prodL2ToComplex_def (u : WithLp 2 (ℝ × ℝ)) :
    prodL2ToComplex u = ⟨u.fst, u.snd⟩ :=
  rfl

@[simp, grind =]
theorem prodL2ToComplex_apply (u : WithLp 2 (ℝ × ℝ)) :
    prodL2ToComplex u = ⟨u.fst, u.snd⟩ :=
  rfl

@[simp, grind =]
theorem prodL2ToComplex_symm_apply (z : ℂ) :
    prodL2ToComplex.symm z = WithLp.toLp 2 (z.re, z.im) :=
  rfl

@[grind =]
theorem prodL2ToComplex_inner (u v : WithLp 2 (ℝ × ℝ)) :
    inner ℝ (prodL2ToComplex u) (prodL2ToComplex v) = inner ℝ u v :=
  prodL2ToComplex.inner_map_map u v

end CoordinateBridges

/-! ### Log-Polar Cauchy–Riemann System and Holomorphic Realisation -/

section LogPolarCR

/-- Log-polar Cauchy–Riemann conditions on an open planar domain `Ω ⊆ ℝ × ℝ` for real-analytic
progression-rate and orientation fields `(ρ, θ)` with `ρ > 0`:
`∂(log ρ)/∂s₁ = ∂θ/∂s₂` and `∂(log ρ)/∂s₂ = -∂θ/∂s₁`. -/
def SatisfiesLogPolarCR (ρ θ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  IsOpen Ω ∧ AnalyticOnNhd ℝ ρ Ω ∧ AnalyticOnNhd ℝ θ Ω ∧ (∀ p ∈ Ω, 0 < ρ p) ∧
    (∀ p ∈ Ω, deriv (fun s₁ ↦ Real.log (ρ (s₁, p.2))) p.1 = deriv (fun s₂ ↦ θ (p.1, s₂)) p.2) ∧
    (∀ p ∈ Ω, deriv (fun s₂ ↦ Real.log (ρ (p.1, s₂))) p.2 = -deriv (fun s₁ ↦ θ (s₁, p.2)) p.1)

theorem satisfiesLogPolarCR_def (ρ θ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SatisfiesLogPolarCR ρ θ Ω ↔
      IsOpen Ω ∧ AnalyticOnNhd ℝ ρ Ω ∧ AnalyticOnNhd ℝ θ Ω ∧ (∀ p ∈ Ω, 0 < ρ p) ∧
        (∀ p ∈ Ω, deriv (fun s₁ ↦ Real.log (ρ (s₁, p.2))) p.1 =
          deriv (fun s₂ ↦ θ (p.1, s₂)) p.2) ∧
        (∀ p ∈ Ω, deriv (fun s₂ ↦ Real.log (ρ (p.1, s₂))) p.2 =
          -deriv (fun s₁ ↦ θ (s₁, p.2)) p.1) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesLogPolarCR_iff (ρ θ : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    SatisfiesLogPolarCR ρ θ Ω ↔
      IsOpen Ω ∧ AnalyticOnNhd ℝ ρ Ω ∧ AnalyticOnNhd ℝ θ Ω ∧ (∀ p ∈ Ω, 0 < ρ p) ∧
        (∀ p ∈ Ω, deriv (fun s₁ ↦ Real.log (ρ (s₁, p.2))) p.1 =
          deriv (fun s₂ ↦ θ (p.1, s₂)) p.2) ∧
        (∀ p ∈ Ω, deriv (fun s₂ ↦ Real.log (ρ (p.1, s₂))) p.2 =
          -deriv (fun s₁ ↦ θ (s₁, p.2)) p.1) :=
  Iff.rfl

/-- Complex conformal log-polar generator field `φ(z) = log ρ(z.re, z.im) + i θ(z.re, z.im)`. -/
def conformalLogField (ρ θ : ℝ × ℝ → ℝ) (z : ℂ) : ℂ :=
  (Real.log (ρ (z.re, z.im)) : ℂ) + Complex.I * (θ (z.re, z.im) : ℂ)

theorem conformalLogField_def (ρ θ : ℝ × ℝ → ℝ) (z : ℂ) :
    conformalLogField ρ θ z = (Real.log (ρ (z.re, z.im)) : ℂ) + Complex.I * (θ (z.re, z.im) : ℂ) :=
  rfl

@[simp, grind =]
theorem conformalLogField_apply (ρ θ : ℝ × ℝ → ℝ) (z : ℂ) :
    conformalLogField ρ θ z = (Real.log (ρ (z.re, z.im)) : ℂ) + Complex.I * (θ (z.re, z.im) : ℂ) :=
  rfl

/-- Polar expansion `exp (φ(p₁ + i p₂)) = ρ(p) (cos θ(p) + i sin θ(p))` when `ρ(p) > 0`. -/
theorem exp_conformalLogField_of_pos {ρ θ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hρ : 0 < ρ p) :
    Complex.exp (conformalLogField ρ θ ⟨p.1, p.2⟩) =
      (ρ p : ℂ) * (Real.cos (θ p) + Real.sin (θ p) * Complex.I) := by
  rw [conformalLogField_apply, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ,
    mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Modulus identity `‖exp (φ(p₁ + i p₂))‖ = ρ(p)` when `ρ(p) > 0`. -/
theorem norm_exp_conformalLogField_of_pos {ρ θ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hρ : 0 < ρ p) :
    ‖Complex.exp (conformalLogField ρ θ ⟨p.1, p.2⟩)‖ = ρ p := by
  rw [conformalLogField_apply, Complex.norm_exp]
  simp [Real.exp_log hρ]

private lemma partial_deriv_fst_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) :
    deriv (fun s₁ ↦ u (s₁, p.2)) p.1 = fderiv ℝ u p (1, 0) := by
  have h1 : HasDerivAt (fun s₁ : ℝ ↦ (s₁, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hu.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

private lemma partial_deriv_snd_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) :
    deriv (fun s₂ ↦ u (p.1, s₂)) p.2 = fderiv ℝ u p (0, 1) := by
  have h2 : HasDerivAt (fun s₂ : ℝ ↦ (p.1, s₂)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hu.hasFDerivAt.comp_hasDerivAt p.2 h2).deriv

/-- Under the log-polar Cauchy–Riemann equations on `Ω`, the complex generator field
`conformalLogField ρ θ` is complex-analytic on `{z : ℂ | (z.re, z.im) ∈ Ω}`. -/
theorem analyticOnNhd_conformalLogField {ρ θ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (h : SatisfiesLogPolarCR ρ θ Ω) :
    AnalyticOnNhd ℂ (conformalLogField ρ θ) {z : ℂ | (z.re, z.im) ∈ Ω} := by
  rcases h with ⟨hΩ, hρ_an, hθ_an, hρ_pos, hCR₁, hCR₂⟩
  let toProd : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  let logRho : ℝ × ℝ → ℝ := fun q ↦ Real.log (ρ q)
  have hU_open : IsOpen {z : ℂ | (z.re, z.im) ∈ Ω} :=
    hΩ.preimage (Complex.continuous_re.prodMk Complex.continuous_im)
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
  have hp : (z.re, z.im) ∈ Ω := hz
  have hu_diff : DifferentiableAt ℝ logRho (z.re, z.im) :=
    (Real.differentiableAt_log (hρ_pos _ hp).ne').comp _ (hρ_an _ hp).differentiableAt
  have hv_diff : DifferentiableAt ℝ θ (z.re, z.im) :=
    (hθ_an _ hp).differentiableAt
  have htoProd : HasFDerivAt (fun w : ℂ ↦ (w.re, w.im)) toProd z := toProd.hasFDerivAt
  have hu_prod : HasFDerivAt (logRho ∘ fun w : ℂ ↦ (w.re, w.im))
      ((fderiv ℝ logRho (z.re, z.im)).comp toProd) z :=
    hu_diff.hasFDerivAt.comp z htoProd
  have hv_prod : HasFDerivAt (θ ∘ fun w : ℂ ↦ (w.re, w.im))
      ((fderiv ℝ θ (z.re, z.im)).comp toProd) z :=
    hv_diff.hasFDerivAt.comp z htoProd
  have hu_comp : HasFDerivAt (fun w : ℂ ↦ (logRho (w.re, w.im) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ logRho (z.re, z.im)).comp toProd)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hu_prod
  have hv_comp : HasFDerivAt (fun w : ℂ ↦ Complex.I * (θ (w.re, w.im) : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp ((fderiv ℝ θ (z.re, z.im)).comp toProd))) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hv_prod).const_smul Complex.I
  have hφ : HasFDerivAt (conformalLogField ρ θ)
      (Complex.ofRealCLM.comp ((fderiv ℝ logRho (z.re, z.im)).comp toProd) +
        Complex.I • (Complex.ofRealCLM.comp ((fderiv ℝ θ (z.re, z.im)).comp toProd))) z :=
    hu_comp.add hv_comp
  have he1 : toProd 1 = (1, 0) := by ext <;> simp [toProd]
  have heI : toProd Complex.I = (0, 1) := by ext <;> simp [toProd]
  have h1 : fderiv ℝ logRho (z.re, z.im) (1, 0) = fderiv ℝ θ (z.re, z.im) (0, 1) := by
    rw [← partial_deriv_fst_eq_fderiv hu_diff, ← partial_deriv_snd_eq_fderiv hv_diff]
    exact hCR₁ (z.re, z.im) hp
  have h2 : fderiv ℝ logRho (z.re, z.im) (0, 1) = -fderiv ℝ θ (z.re, z.im) (1, 0) := by
    rw [← partial_deriv_snd_eq_fderiv hu_diff, ← partial_deriv_fst_eq_fderiv hv_diff]
    exact hCR₂ (z.re, z.im) hp
  have hCR_fderiv :
      (Complex.ofRealCLM.comp ((fderiv ℝ logRho (z.re, z.im)).comp toProd) +
          Complex.I • (Complex.ofRealCLM.comp ((fderiv ℝ θ (z.re, z.im)).comp toProd))) Complex.I =
        Complex.I •
          (Complex.ofRealCLM.comp ((fderiv ℝ logRho (z.re, z.im)).comp toProd) +
            Complex.I • (Complex.ofRealCLM.comp ((fderiv ℝ θ (z.re, z.im)).comp toProd))) 1 := by
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, Complex.ofRealCLM_apply, he1, heI, h1, h2, smul_eq_mul]
    push_cast
    calc
      -(fderiv ℝ θ (z.re, z.im) (1, 0) : ℂ) +
          Complex.I * (fderiv ℝ θ (z.re, z.im) (0, 1) : ℂ)
        = (fderiv ℝ θ (z.re, z.im) (0, 1) : ℂ) * Complex.I +
            (Complex.I * Complex.I) * (fderiv ℝ θ (z.re, z.im) (1, 0) : ℂ) := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * ((fderiv ℝ θ (z.re, z.im) (0, 1) : ℂ) +
            Complex.I * (fderiv ℝ θ (z.re, z.im) (1, 0) : ℂ)) := by ring
  exact (hφ.complexOfReal_hasFDerivAt hCR_fderiv).differentiableAt.differentiableWithinAt

/-- Existence of a holomorphic realisation map `F : ℂ → ℂ` with `F'(z) = exp (φ(z))` on any
convex open log-polar Cauchy–Riemann domain `Ω`, constructed by radial integration from `z₀ ∈ Ω`. -/
theorem exists_holomorphic_primitive_exp_conformalLogField {ρ θ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {z₀ : ℝ × ℝ} (hΩ : Convex ℝ Ω) (hz₀ : z₀ ∈ Ω) (h : SatisfiesLogPolarCR ρ θ Ω) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z : ℂ | (z.re, z.im) ∈ Ω} ∧
      ∀ z : ℂ, (z.re, z.im) ∈ Ω → HasDerivAt F (Complex.exp (conformalLogField ρ θ z)) z := by
  let U : Set ℂ := {z : ℂ | (z.re, z.im) ∈ Ω}
  let w₀ : ℂ := ⟨z₀.1, z₀.2⟩
  let g : ℂ → ℂ := fun z ↦ Complex.exp (conformalLogField ρ θ z)
  have hU_open : IsOpen U :=
    h.1.preimage (Complex.continuous_re.prodMk Complex.continuous_im)
  have hw₀ : w₀ ∈ U := hz₀
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hre_im :
        ((a • x + b • y).re, (a • x + b • y).im) = a • (x.re, x.im) + b • (y.re, y.im) := by
      ext <;> simp
    rw [mem_ofPred_eq, hre_im]
    exact hΩ hx hy ha hb hab
  have hg_an : AnalyticOnNhd ℂ g U :=
    (analyticOnNhd_conformalLogField h).cexp
  have hdg_an : AnalyticOnNhd ℂ (deriv g) U :=
    hg_an.deriv
  let F : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, (z - w₀) * g (w₀ + (t : ℂ) * (z - w₀))
  have hF_deriv : ∀ z ∈ U, HasDerivAt F (g z) z := by
    intro z hz
    let ψ : ℂ × ℝ → ℂ := fun q ↦ w₀ + (q.2 : ℂ) * (q.1 - w₀)
    have hψ_cont : Continuous ψ := by fun_prop
    have h_tube_sub : ({z} : Set ℂ) ×ˢ Icc (0 : ℝ) 1 ⊆ ψ ⁻¹' U := by
      intro q hq
      rcases hq with ⟨hw_eq, ht⟩
      have hq1 : q.1 = z := mem_singleton_iff.mp hw_eq
      have hseg : (1 - q.2) • w₀ + q.2 • z ∈ U :=
        hU_conv hw₀ hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 q.2)
      have hseg_eq : ψ q = (1 - q.2) • w₀ + q.2 • z := by
        simp only [ψ, hq1, Complex.real_smul]
        push_cast
        ring
      rw [mem_preimage, hseg_eq]
      exact hseg
    obtain ⟨V, W, hV_open, _, hzV, hW_sub, hVW_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (hU_open.preimage hψ_cont)
        h_tube_sub
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hV_open.mem_nhds (by simpa using hzV))
    let Φ : ℂ → ℝ → ℂ := fun w t ↦ (w - w₀) * g (ψ (w, t))
    let Φ' : ℂ → ℝ → ℂ := fun w t ↦ g (ψ (w, t)) + (t : ℂ) * (w - w₀) * deriv g (ψ (w, t))
    have hK_sub : Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1 ⊆ ψ ⁻¹' U := by
      rintro ⟨w, t⟩ ⟨hw, ht⟩
      exact hVW_sub ⟨hr_sub hw, hW_sub ht⟩
    have hΦ'_cont : ContinuousOn (fun q : ℂ × ℝ ↦ ‖Φ' q.1 q.2‖)
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) := by
      have hg_c : ContinuousOn (fun q : ℂ × ℝ ↦ g (ψ q))
          (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
        hg_an.continuousOn.comp hψ_cont.continuousOn hK_sub
      have hdg_c : ContinuousOn (fun q : ℂ × ℝ ↦ deriv g (ψ q))
          (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
        hdg_an.continuousOn.comp hψ_cont.continuousOn hK_sub
      have hcoeff_c : ContinuousOn (fun q : ℂ × ℝ ↦ (q.2 : ℂ) * (q.1 - w₀))
          (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) := by
        fun_prop
      exact (hg_c.add (hcoeff_c.mul hdg_c)).norm
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn hΦ'_cont
    have hs_mem : Metric.ball z r ∈ 𝓝 z := Metric.ball_mem_nhds z hr_pos
    have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (Φ w) (volume.restrict (uIoc 0 1)) := by
      refine Filter.eventually_of_mem hs_mem (fun w hw ↦ ?_)
      have hw_c : ContinuousOn (fun t : ℝ ↦ Φ w t) (Icc 0 1) := by
        have hψw : ContinuousOn (fun t : ℝ ↦ ψ (w, t)) (Icc 0 1) := by fun_prop
        have hsub : MapsTo (fun t : ℝ ↦ ψ (w, t)) (Icc 0 1) U :=
          fun t ht ↦ hK_sub ⟨Metric.ball_subset_closedBall hw, ht⟩
        exact ContinuousOn.mul (by fun_prop) (hg_an.continuousOn.comp hψw hsub)
      rw [uIoc_of_le zero_le_one]
      exact (hw_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : IntervalIntegrable (Φ z) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have hψz : ContinuousOn (fun t : ℝ ↦ ψ (z, t)) (Icc 0 1) := by fun_prop
      have hsub : MapsTo (fun t : ℝ ↦ ψ (z, t)) (Icc 0 1) U :=
        fun t ht ↦ hK_sub ⟨Metric.mem_closedBall_self hr_pos.le, ht⟩
      exact ContinuousOn.mul (by fun_prop) (hg_an.continuousOn.comp hψz hsub)
    have hz_c : ContinuousOn (fun t : ℝ ↦ Φ' z t) (Icc 0 1) := by
      have hψz : ContinuousOn (fun t : ℝ ↦ ψ (z, t)) (Icc 0 1) := by fun_prop
      have hsub : MapsTo (fun t : ℝ ↦ ψ (z, t)) (Icc 0 1) U :=
        fun t ht ↦ hK_sub ⟨Metric.mem_closedBall_self hr_pos.le, ht⟩
      have hg_c := hg_an.continuousOn.comp hψz hsub
      have hdg_c := hdg_an.continuousOn.comp hψz hsub
      exact hg_c.add ((by fun_prop : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * (z - w₀)) (Icc 0 1)).mul
        hdg_c)
    have hF'_meas : AEStronglyMeasurable (Φ' z) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (hz_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 → ∀ w ∈ Metric.ball z r, ‖Φ' w t‖ ≤ C := by
      refine Filter.Eventually.of_forall (fun t ht w hw ↦ ?_)
      rw [uIoc_of_le zero_le_one] at ht
      simpa only [norm_norm] using
        hC (w, t) ⟨Metric.ball_subset_closedBall hw, Ioc_subset_Icc_self ht⟩
    have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc 0 1 →
        ∀ w ∈ Metric.ball z r, HasDerivAt (fun w' ↦ Φ w' t) (Φ' w t) w := by
      refine Filter.Eventually.of_forall (fun t ht w hw ↦ ?_)
      rw [uIoc_of_le zero_le_one] at ht
      have hψ_mem : ψ (w, t) ∈ U :=
        hK_sub ⟨Metric.ball_subset_closedBall hw, Ioc_subset_Icc_self ht⟩
      have hg_d : HasDerivAt g (deriv g (ψ (w, t))) (ψ (w, t)) :=
        (hg_an _ hψ_mem).differentiableAt.hasDerivAt
      have hψ_d : HasDerivAt (fun w' : ℂ ↦ ψ (w', t)) (t : ℂ) w := by
        simpa [ψ] using ((hasDerivAt_id w).sub_const w₀).const_mul (t : ℂ) |>.const_add w₀
      have h1 : HasDerivAt (fun w' : ℂ ↦ w' - w₀) 1 w := (hasDerivAt_id w).sub_const w₀
      have h2 := hg_d.comp w hψ_d
      exact (h1.mul h2).congr_deriv (by dsimp [Φ']; ring)
    have h_int_deriv :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
        hF'_meas h_bound intervalIntegrable_const h_diff).2
    have h_ftc : ∫ t in (0 : ℝ)..1, Φ' z t = g z := by
      have h_prim : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g (ψ (z, s))) (Φ' z t) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have hψ_mem : ψ (z, t) ∈ U :=
          hK_sub ⟨Metric.mem_closedBall_self hr_pos.le, ht⟩
        have hg_d : HasDerivAt g (deriv g (ψ (z, t))) (ψ (z, t)) :=
          (hg_an _ hψ_mem).differentiableAt.hasDerivAt
        have hψ_d : HasDerivAt (fun s : ℝ ↦ ψ (z, s)) (z - w₀) t := by
          simpa [ψ] using
            (Complex.ofRealCLM.hasDerivAt.mul_const (z - w₀)).const_add w₀
        have hg_real : HasDerivAt (fun s : ℝ ↦ g (ψ (z, s)))
            (deriv g (ψ (z, t)) * (z - w₀)) t := by
          have h_fderiv := (hg_d.hasFDerivAt.restrictScalars ℝ).comp t hψ_d.hasFDerivAt
          have h_eq : ContinuousLinearMap.toSpanSingleton ℝ (deriv g (ψ (z, t)) * (z - w₀)) =
              (ContinuousLinearMap.restrictScalars ℝ
                (ContinuousLinearMap.toSpanSingleton ℂ (deriv g (ψ (z, t))))).comp
                (ContinuousLinearMap.toSpanSingleton ℝ (z - w₀)) := by
            apply ContinuousLinearMap.ext
            intro x
            change (x : ℂ) * (deriv g (ψ (z, t)) * (z - w₀)) =
              ((x : ℂ) * (z - w₀)) * deriv g (ψ (z, t))
            ring
          rw [hasDerivAt_iff_hasFDerivAt, h_eq]
          exact h_fderiv
        have h_id_c : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
          have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (Complex.ofRealCLM 1) t :=
            Complex.ofRealCLM.hasDerivAt (x := t)
          simpa using h0
        exact (h_id_c.mul hg_real).congr_deriv (by dsimp [Φ']; ring)
      have h_int' : IntervalIntegrable (Φ' z) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [uIcc_of_le zero_le_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_prim h_int']
      simp [ψ]
    rwa [h_ftc] at h_int_deriv
  exact ⟨F, DifferentiableOn.analyticOnNhd
    (fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt) hU_open, hF_deriv⟩

end LogPolarCR

/-! ### Conformal Patch Tree Theorem -/

section ConformalPatchTree

/-- Planar patch realisation in `EuclideanSpace ℝ (Fin 2)` induced by a complex map `F : ℂ → ℂ`
via `(s₁, s₂) ↦ complexToEuclidean2 (F (s₁ + i s₂))`. -/
def conformalPatchRealisation (F : ℂ → ℂ) (s : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  complexToEuclidean2 (F ⟨s.1, s.2⟩)

theorem conformalPatchRealisation_def (F : ℂ → ℂ) (s : ℝ × ℝ) :
    conformalPatchRealisation F s = complexToEuclidean2 (F ⟨s.1, s.2⟩) :=
  rfl

@[simp, grind =]
theorem conformalPatchRealisation_apply (F : ℂ → ℂ) (s : ℝ × ℝ) :
    conformalPatchRealisation F s = complexToEuclidean2 (F ⟨s.1, s.2⟩) :=
  rfl

private def prodToComplexCLM : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma prodToComplexCLM_apply (u : ℝ × ℝ) : prodToComplexCLM u = ⟨u.1, u.2⟩ := by
  apply Complex.ext <;> simp [prodToComplexCLM]

private lemma hasFDerivAt_conformalPatchRealisation {F : ℂ → ℂ} {c : ℂ} {p : ℝ × ℝ}
    (hF : HasDerivAt F c ⟨p.1, p.2⟩) :
    HasFDerivAt (conformalPatchRealisation F)
      (complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).comp
          prodToComplexCLM)) p := by
  have h1 : HasFDerivAt (fun s : ℝ × ℝ ↦ (⟨s.1, s.2⟩ : ℂ)) prodToComplexCLM p := by
    convert prodToComplexCLM.hasFDerivAt (x := p) using 1
    ext s : 1
    exact (prodToComplexCLM_apply s).symm
  have h2 : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)
      ⟨p.1, p.2⟩ :=
    hF.hasFDerivAt.restrictScalars ℝ
  have h3 : HasFDerivAt complexToEuclidean2
      complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap (F ⟨p.1, p.2⟩) :=
    complexToEuclidean2.toContinuousLinearEquiv.hasFDerivAt
  exact h3.comp p (h2.comp p h1)

/-- Real Fréchet derivative of `conformalPatchRealisation F` at `p` when `F` has complex
derivative `c` at `⟨p.1, p.2⟩`. -/
theorem fderiv_conformalPatchRealisation {F : ℂ → ℂ} {c : ℂ} {p : ℝ × ℝ}
    (hF : HasDerivAt F c ⟨p.1, p.2⟩) (u : ℝ × ℝ) :
    fderiv ℝ (conformalPatchRealisation F) p u = complexToEuclidean2 (c * ⟨u.1, u.2⟩) := by
  rw [(hasFDerivAt_conformalPatchRealisation hF).fderiv]
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, prodToComplexCLM_apply]
  exact DFunLike.congr_arg complexToEuclidean2 (mul_comm _ _)

/-- Conformal Patch Tree Theorem: when `ρ p > 0` and `F` has complex derivative
`exp (conformalLogField ρ θ ⟨p.1, p.2⟩)` at `⟨p.1, p.2⟩`, the patch map `γ(s) = F(s₁ + i s₂)`
satisfies:
1. `F` is conformal at `⟨p.1, p.2⟩` and `γ ∘ WithLp.ofLp` is conformal on `WithLp 2 (ℝ × ℝ)` at
   `WithLp.toLp 2 p`;
2. the induced metric is `g = (ρ p)^2 I`;
3. the coordinate foliations along `s₁` and `s₂` are orthogonal with speed `ρ p`;
4. the partial derivatives along `s₁` and `s₂` equal `ρ p • !₂[cos θ(p), sin θ(p)]` and
   `ρ p • !₂[-sin θ(p), cos θ(p)]`. -/
theorem thm_conformal_patch_tree {ρ θ : ℝ × ℝ → ℝ} {F : ℂ → ℂ} {p : ℝ × ℝ}
    (hρ : 0 < ρ p)
    (hF : HasDerivAt F (Complex.exp (conformalLogField ρ θ ⟨p.1, p.2⟩)) ⟨p.1, p.2⟩) :
    let γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ complexToEuclidean2 (F ⟨s.1, s.2⟩)
    ConformalAt F ⟨p.1, p.2⟩ ∧
      ConformalAt (γ ∘ WithLp.ofLp) (WithLp.toLp 2 p) ∧
      (∀ u v : ℝ × ℝ,
        inner ℝ (fderiv ℝ γ p u) (fderiv ℝ γ p v) = (ρ p) ^ 2 * (u.1 * v.1 + u.2 * v.2)) ∧
      inner ℝ (fderiv ℝ γ p (1, 0)) (fderiv ℝ γ p (0, 1)) = 0 ∧
      ‖fderiv ℝ γ p (1, 0)‖ = ρ p ∧
      ‖fderiv ℝ γ p (0, 1)‖ = ρ p ∧
      HasDerivAt (fun t ↦ γ (t, p.2)) (ρ p • !₂[Real.cos (θ p), Real.sin (θ p)]) p.1 ∧
      HasDerivAt (fun t ↦ γ (p.1, t)) (ρ p • !₂[-Real.sin (θ p), Real.cos (θ p)]) p.2 := by
  intro γ
  have hγ_eq : γ = conformalPatchRealisation F := rfl
  let c : ℂ := Complex.exp (conformalLogField ρ θ ⟨p.1, p.2⟩)
  have hc_norm : ‖c‖ = ρ p := norm_exp_conformalLogField_of_pos hρ
  have hConfF : ConformalAt F ⟨p.1, p.2⟩ :=
    hF.differentiableAt.conformalAt (by rw [hF.deriv]; exact Complex.exp_ne_zero _)
  have hConfL2 : ConformalAt (γ ∘ WithLp.ofLp) (WithLp.toLp 2 p) := by
    have hcomp_eq : γ ∘ WithLp.ofLp = complexToEuclidean2 ∘ F ∘ prodL2ToComplex := by
      ext u
      simp [γ, prodL2ToComplex_apply]
    rw [hcomp_eq]
    have h1 : ConformalAt prodL2ToComplex (WithLp.toLp 2 p) :=
      ⟨prodL2ToComplex.toContinuousLinearEquiv.toContinuousLinearMap,
        prodL2ToComplex.toContinuousLinearEquiv.hasFDerivAt,
        prodL2ToComplex.toLinearIsometry.isConformalMap⟩
    have hpt : prodL2ToComplex (WithLp.toLp 2 p) = ⟨p.1, p.2⟩ := by
      simp [prodL2ToComplex_apply]
    have hConfF' : ConformalAt F (prodL2ToComplex (WithLp.toLp 2 p)) := by
      rwa [hpt]
    have h3 : ConformalAt complexToEuclidean2 (F (prodL2ToComplex (WithLp.toLp 2 p))) :=
      ⟨complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap,
        complexToEuclidean2.toContinuousLinearEquiv.hasFDerivAt,
        complexToEuclidean2.toLinearIsometry.isConformalMap⟩
    exact h3.comp (WithLp.toLp 2 p) (hConfF'.comp (WithLp.toLp 2 p) h1)
  have hmetric : ∀ u v : ℝ × ℝ,
      inner ℝ (fderiv ℝ γ p u) (fderiv ℝ γ p v) = (ρ p) ^ 2 * (u.1 * v.1 + u.2 * v.2) := by
    intro u v
    rw [hγ_eq, fderiv_conformalPatchRealisation hF u, fderiv_conformalPatchRealisation hF v,
      complexToEuclidean2_inner]
    have hc_sq : c.re * c.re + c.im * c.im = (ρ p) ^ 2 := by
      rw [← hc_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im]
    calc
      (c.re * u.1 - c.im * u.2) * (c.re * v.1 - c.im * v.2) +
          (c.re * u.2 + c.im * u.1) * (c.re * v.2 + c.im * v.1)
        = (c.re * c.re + c.im * c.im) * (u.1 * v.1 + u.2 * v.2) := by ring
      _ = (ρ p) ^ 2 * (u.1 * v.1 + u.2 * v.2) := by rw [hc_sq]
  have horth : inner ℝ (fderiv ℝ γ p (1, 0)) (fderiv ℝ γ p (0, 1)) = 0 := by
    rw [hmetric (1, 0) (0, 1)]
    ring
  have hspeed₁ : ‖fderiv ℝ γ p (1, 0)‖ = ρ p := by
    rw [hγ_eq, fderiv_conformalPatchRealisation hF (1, 0), complexToEuclidean2.norm_map]
    have h1 : (⟨(1 : ℝ), (0 : ℝ)⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
    rw [h1, mul_one, hc_norm]
  have hspeed₂ : ‖fderiv ℝ γ p (0, 1)‖ = ρ p := by
    rw [hγ_eq, fderiv_conformalPatchRealisation hF (0, 1), complexToEuclidean2.norm_map]
    have hI : (⟨(0 : ℝ), (1 : ℝ)⟩ : ℂ) = Complex.I := by apply Complex.ext <;> simp
    rw [hI, norm_mul, Complex.norm_I, mul_one, hc_norm]
  have h_fderiv_γ : HasFDerivAt γ (fderiv ℝ γ p) p :=
    (hasFDerivAt_conformalPatchRealisation hF).differentiableAt.hasFDerivAt
  have hpart₁ :
      HasDerivAt (fun t ↦ γ (t, p.2)) (ρ p • !₂[Real.cos (θ p), Real.sin (θ p)]) p.1 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hd := h_fderiv_γ.comp_hasDerivAt p.1 hline
    have hvec : fderiv ℝ γ p (1, 0) = ρ p • !₂[Real.cos (θ p), Real.sin (θ p)] := by
      rw [hγ_eq, fderiv_conformalPatchRealisation hF (1, 0), exp_conformalLogField_of_pos hρ]
      ext i
      fin_cases i <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    simpa only [Function.comp_def, hvec] using hd
  have hpart₂ :
      HasDerivAt (fun t ↦ γ (p.1, t)) (ρ p • !₂[-Real.sin (θ p), Real.cos (θ p)]) p.2 := by
    have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hd := h_fderiv_γ.comp_hasDerivAt p.2 hline
    have hvec : fderiv ℝ γ p (0, 1) = ρ p • !₂[-Real.sin (θ p), Real.cos (θ p)] := by
      rw [hγ_eq, fderiv_conformalPatchRealisation hF (0, 1), exp_conformalLogField_of_pos hρ]
      ext i
      fin_cases i <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    simpa only [Function.comp_def, hvec] using hd
  exact ⟨hConfF, hConfL2, hmetric, horth, hspeed₁, hspeed₂, hpart₁, hpart₂⟩

/-- Euclidean $L^2$-product formulation of the Conformal Patch Tree Theorem on `WithLp 2 (ℝ × ℝ)`,
where `inner ℝ u v` and `ConformalAt γ₂ p` apply directly. -/
theorem thm_conformal_patch_tree_prodL2 {ρ θ : ℝ × ℝ → ℝ} {F : ℂ → ℂ} {p : WithLp 2 (ℝ × ℝ)}
    (hρ : 0 < ρ (WithLp.ofLp p))
    (hF : HasDerivAt F (Complex.exp (conformalLogField ρ θ ⟨p.fst, p.snd⟩)) ⟨p.fst, p.snd⟩) :
    let γ₂ : WithLp 2 (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ complexToEuclidean2 (F ⟨s.fst, s.snd⟩)
    ConformalAt F ⟨p.fst, p.snd⟩ ∧
      ConformalAt γ₂ p ∧
      (∀ u v : WithLp 2 (ℝ × ℝ),
        inner ℝ (fderiv ℝ γ₂ p u) (fderiv ℝ γ₂ p v) = (ρ (WithLp.ofLp p)) ^ 2 * inner ℝ u v) ∧
      inner ℝ (fderiv ℝ γ₂ p (WithLp.toLp 2 (1, 0)))
        (fderiv ℝ γ₂ p (WithLp.toLp 2 (0, 1))) = 0 ∧
      ‖fderiv ℝ γ₂ p (WithLp.toLp 2 (1, 0))‖ = ρ (WithLp.ofLp p) ∧
      ‖fderiv ℝ γ₂ p (WithLp.toLp 2 (0, 1))‖ = ρ (WithLp.ofLp p) := by
  intro γ₂
  let c : ℂ := Complex.exp (conformalLogField ρ θ ⟨p.fst, p.snd⟩)
  have hc_norm : ‖c‖ = ρ (WithLp.ofLp p) := by
    have hc_def :
        c = Complex.exp (conformalLogField ρ θ ⟨(WithLp.ofLp p).1, (WithLp.ofLp p).2⟩) := rfl
    rw [hc_def]
    exact norm_exp_conformalLogField_of_pos hρ
  have hConfF : ConformalAt F ⟨p.fst, p.snd⟩ :=
    hF.differentiableAt.conformalAt (by rw [hF.deriv]; exact Complex.exp_ne_zero _)
  have hγ₂_eq : γ₂ = complexToEuclidean2 ∘ F ∘ prodL2ToComplex := by
    ext s
    simp [γ₂, prodL2ToComplex_apply]
  have h1 : HasFDerivAt prodL2ToComplex
      prodL2ToComplex.toContinuousLinearEquiv.toContinuousLinearMap p :=
    prodL2ToComplex.toContinuousLinearEquiv.hasFDerivAt
  have h2 : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ)
      (prodL2ToComplex p) := by
    rw [prodL2ToComplex_apply p]
    exact hF.hasFDerivAt.restrictScalars ℝ
  have h3 : HasFDerivAt complexToEuclidean2
      complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap (F (prodL2ToComplex p)) :=
    complexToEuclidean2.toContinuousLinearEquiv.hasFDerivAt
  have hcomp : HasFDerivAt γ₂
      (complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).comp
          prodL2ToComplex.toContinuousLinearEquiv.toContinuousLinearMap)) p := by
    rw [hγ₂_eq]
    exact h3.comp p (h2.comp p h1)
  have hfderiv_γ₂ : ∀ u : WithLp 2 (ℝ × ℝ),
      fderiv ℝ γ₂ p u = complexToEuclidean2 (c * prodL2ToComplex u) := by
    intro u
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    exact DFunLike.congr_arg complexToEuclidean2 (mul_comm _ _)
  have hConf_γ₂ : ConformalAt γ₂ p := by
    rw [hγ₂_eq]
    have hConf1 : ConformalAt prodL2ToComplex p :=
      ⟨prodL2ToComplex.toContinuousLinearEquiv.toContinuousLinearMap, h1,
        prodL2ToComplex.toLinearIsometry.isConformalMap⟩
    have hConf2 : ConformalAt F (prodL2ToComplex p) := by
      rwa [prodL2ToComplex_apply p]
    have hConf3 : ConformalAt complexToEuclidean2 (F (prodL2ToComplex p)) :=
      ⟨complexToEuclidean2.toContinuousLinearEquiv.toContinuousLinearMap, h3,
        complexToEuclidean2.toLinearIsometry.isConformalMap⟩
    exact hConf3.comp p (hConf2.comp p hConf1)
  have hmetricL2 : ∀ u v : WithLp 2 (ℝ × ℝ),
      inner ℝ (fderiv ℝ γ₂ p u) (fderiv ℝ γ₂ p v) = (ρ (WithLp.ofLp p)) ^ 2 * inner ℝ u v := by
    intro u v
    rw [hfderiv_γ₂ u, hfderiv_γ₂ v, complexToEuclidean2_inner, ← prodL2ToComplex_inner u v,
      Complex.inner]
    have hc_sq : c.re * c.re + c.im * c.im = (ρ (WithLp.ofLp p)) ^ 2 := by
      rw [← hc_norm, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    calc
      (c.re * (prodL2ToComplex u).re - c.im * (prodL2ToComplex u).im) *
          (c.re * (prodL2ToComplex v).re - c.im * (prodL2ToComplex v).im) +
          (c.re * (prodL2ToComplex u).im + c.im * (prodL2ToComplex u).re) *
            (c.re * (prodL2ToComplex v).im + c.im * (prodL2ToComplex v).re)
        = (c.re * c.re + c.im * c.im) *
            ((prodL2ToComplex v).re * (prodL2ToComplex u).re -
              (prodL2ToComplex v).im * -(prodL2ToComplex u).im) := by ring
      _ = (ρ (WithLp.ofLp p)) ^ 2 *
            ((prodL2ToComplex v).re * (prodL2ToComplex u).re -
              (prodL2ToComplex v).im * -(prodL2ToComplex u).im) := by rw [hc_sq]
  refine ⟨hConfF, hConf_γ₂, hmetricL2, ?_, ?_, ?_⟩
  · rw [hmetricL2]
    simp [WithLp.prod_inner_apply]
  · rw [hfderiv_γ₂, complexToEuclidean2.norm_map]
    have h1_u : prodL2ToComplex (WithLp.toLp 2 (1, 0)) = 1 := by
      apply Complex.ext <;> simp [prodL2ToComplex_apply]
    rw [h1_u, mul_one, hc_norm]
  · rw [hfderiv_γ₂, complexToEuclidean2.norm_map]
    have hI_u : prodL2ToComplex (WithLp.toLp 2 (0, 1)) = Complex.I := by
      apply Complex.ext <;> simp [prodL2ToComplex_apply]
    rw [hI_u, norm_mul, Complex.norm_I, mul_one, hc_norm]

/-- Global convex-domain Conformal Patch Tree Theorem: if `(ρ, θ)` satisfies the log-polar
Cauchy–Riemann equations on a convex open set `Ω` with `z₀ ∈ Ω`, there exists a holomorphic
realisation `F` on `{z : ℂ | (z.re, z.im) ∈ Ω}` whose planar patch map `γ(s) = F(s₁ + i s₂)`
is locally conformal with induced metric `g = ρ(p)^2 I` and orthogonal coordinate foliations at
every `p ∈ Ω`. -/
theorem thm_conformal_patch_tree_on_convex {ρ θ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    (hΩ : Convex ℝ Ω) (hz₀ : z₀ ∈ Ω) (h : SatisfiesLogPolarCR ρ θ Ω) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z : ℂ | (z.re, z.im) ∈ Ω} ∧
      ∀ p ∈ Ω,
        let γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ complexToEuclidean2 (F ⟨s.1, s.2⟩)
        ConformalAt F ⟨p.1, p.2⟩ ∧
          ConformalAt (γ ∘ WithLp.ofLp) (WithLp.toLp 2 p) ∧
          (∀ u v : ℝ × ℝ,
            inner ℝ (fderiv ℝ γ p u) (fderiv ℝ γ p v) = (ρ p) ^ 2 * (u.1 * v.1 + u.2 * v.2)) ∧
          inner ℝ (fderiv ℝ γ p (1, 0)) (fderiv ℝ γ p (0, 1)) = 0 ∧
          ‖fderiv ℝ γ p (1, 0)‖ = ρ p ∧
          ‖fderiv ℝ γ p (0, 1)‖ = ρ p ∧
          HasDerivAt (fun t ↦ γ (t, p.2)) (ρ p • !₂[Real.cos (θ p), Real.sin (θ p)]) p.1 ∧
          HasDerivAt (fun t ↦ γ (p.1, t)) (ρ p • !₂[-Real.sin (θ p), Real.cos (θ p)]) p.2 := by
  obtain ⟨F, hF_an, hF_deriv⟩ := exists_holomorphic_primitive_exp_conformalLogField hΩ hz₀ h
  exact ⟨F, hF_an, fun p hp ↦ thm_conformal_patch_tree (h.2.2.2.1 p hp) (hF_deriv ⟨p.1, p.2⟩ hp)⟩

end ConformalPatchTree

/-! ### Canonical Self-Similar Conformal Trees -/

section CanonicalSelfSimilar

/-- Canonical affine conformal generator field `φ(z) = A + k z`. -/
def canonicalConformalField (A k z : ℂ) : ℂ :=
  A + k * z

theorem canonicalConformalField_def (A k z : ℂ) :
    canonicalConformalField A k z = A + k * z :=
  rfl

@[simp, grind =]
theorem canonicalConformalField_apply (A k z : ℂ) :
    canonicalConformalField A k z = A + k * z :=
  rfl

/-- Canonical holomorphic patch realisation map `F(z) = (e^A / k) e^{k z} + F₀` for `k ≠ 0`. -/
def canonicalConformalMap (A k F₀ z : ℂ) : ℂ :=
  (Complex.exp A / k) * Complex.exp (k * z) + F₀

theorem canonicalConformalMap_def (A k F₀ z : ℂ) :
    canonicalConformalMap A k F₀ z = (Complex.exp A / k) * Complex.exp (k * z) + F₀ :=
  rfl

@[simp, grind =]
theorem canonicalConformalMap_apply (A k F₀ z : ℂ) :
    canonicalConformalMap A k F₀ z = (Complex.exp A / k) * Complex.exp (k * z) + F₀ :=
  rfl

/-- Canonical Self-Similar Conformal Tree Theorem: for `k ≠ 0`, `canonicalConformalMap A k F₀`
has derivative `exp (A + k z)` everywhere and satisfies `F(z + i L) = a F(z) + b` with
`a = e^{i k L} ≠ 0` and `b = (1 - a) F₀`. -/
theorem thm_canonical_selfsimilar (A k F₀ : ℂ) (L : ℝ) (hk : k ≠ 0) :
    (∀ z : ℂ, HasDerivAt (canonicalConformalMap A k F₀)
      (Complex.exp (canonicalConformalField A k z)) z) ∧
      let a := Complex.exp (Complex.I * k * L)
      let b := (1 - a) * F₀
      a ≠ 0 ∧ ∀ z : ℂ, canonicalConformalMap A k F₀ (z + Complex.I * L) =
        a * canonicalConformalMap A k F₀ z + b := by
  refine ⟨fun z ↦ ?_, Complex.exp_ne_zero _, fun z ↦ ?_⟩
  · have hkz : HasDerivAt (fun w : ℂ ↦ k * w) k z := by
      simpa using (hasDerivAt_id z).const_mul k
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (k * w)) (Complex.exp (k * z) * k) z :=
      (Complex.hasDerivAt_exp (k * z)).comp z hkz
    have hmul : HasDerivAt (fun w : ℂ ↦ (Complex.exp A / k) * Complex.exp (k * w))
        ((Complex.exp A / k) * (Complex.exp (k * z) * k)) z :=
      hexp.const_mul (Complex.exp A / k)
    have hadd : HasDerivAt (canonicalConformalMap A k F₀)
        ((Complex.exp A / k) * (Complex.exp (k * z) * k)) z :=
      hmul.add_const F₀
    refine hadd.congr_deriv ?_
    rw [canonicalConformalField_apply, Complex.exp_add]
    have hdiv : Complex.exp A / k * (Complex.exp (k * z) * k) =
        (Complex.exp A / k * k) * Complex.exp (k * z) := by ring
    rw [hdiv, div_mul_cancel₀ _ hk]
  · simp only [canonicalConformalMap_apply]
    have hexp_shift : Complex.exp (k * (z + Complex.I * L)) =
        Complex.exp (Complex.I * k * L) * Complex.exp (k * z) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp_shift]
    ring

/-- Contraction condition for the canonical self-similar similarity factor `a = e^{i k L}`:
`‖e^{i k L}‖ = e^{-Im(k) L}`, so for `L > 0` the similarity is strictly contractive iff
`Im(k) > 0`. -/
theorem thm_canonical_selfsimilar_contractive (k : ℂ) (L : ℝ) :
    ‖Complex.exp (Complex.I * k * L)‖ = Real.exp (-k.im * L) ∧
      (0 < L → (‖Complex.exp (Complex.I * k * L)‖ < 1 ↔ 0 < k.im)) := by
  have hnorm : ‖Complex.exp (Complex.I * k * L)‖ = Real.exp (-k.im * L) := by
    rw [Complex.norm_exp]
    simp [mul_assoc]
  refine ⟨hnorm, fun hL ↦ ?_⟩
  rw [hnorm, Real.exp_lt_one_iff]
  constructor
  · intro hneg
    have hpos : 0 < k.im * L := by linarith
    exact (mul_pos_iff_of_pos_right hL).mp hpos
  · intro hkim
    have hpos : 0 < k.im * L := mul_pos hkim hL
    linarith

/-- Fixed point of the canonical similarity `w ↦ a w + b` with `a = e^{i k L} ≠ 1` and
`b = (1 - a) F₀`: `b / (1 - a) = F₀` and `F₀` is the unique fixed point. -/
theorem thm_canonical_selfsimilar_fixedPoint (k F₀ : ℂ) (L : ℝ)
    (ha : Complex.exp (Complex.I * k * L) ≠ 1) :
    let a := Complex.exp (Complex.I * k * L)
    let b := (1 - a) * F₀
    (1 - a) * F₀ / (1 - a) = F₀ ∧ a * F₀ + b = F₀ ∧ ∀ w : ℂ, a * w + b = w ↔ w = F₀ := by
  intro a b
  have hsub : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  refine ⟨mul_div_cancel_left₀ F₀ hsub, by dsimp [b]; ring, fun w ↦ ?_⟩
  constructor
  · intro hw
    have hdiff : (1 - a) * (w - F₀) = 0 := by
      dsimp [b] at hw
      linear_combination -hw
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact absurd h1 hsub
    · exact sub_eq_zero.mp h2
  · rintro rfl
    dsimp [b]
    ring

/-- Fixed point corollary in the contractive regime `Im(k) > 0` and `L > 0`. -/
theorem thm_canonical_selfsimilar_fixedPoint_of_contractive (k F₀ : ℂ) (L : ℝ)
    (hk : 0 < k.im) (hL : 0 < L) :
    let a := Complex.exp (Complex.I * k * L)
    let b := (1 - a) * F₀
    (1 - a) * F₀ / (1 - a) = F₀ ∧ a * F₀ + b = F₀ ∧ ∀ w : ℂ, a * w + b = w ↔ w = F₀ := by
  have ha_lt : ‖Complex.exp (Complex.I * k * L)‖ < 1 :=
    ((thm_canonical_selfsimilar_contractive k L).2 hL).mpr hk
  have ha_ne : Complex.exp (Complex.I * k * L) ≠ 1 := by
    intro h1
    rw [h1, norm_one] at ha_lt
    exact lt_irrefl 1 ha_lt
  exact thm_canonical_selfsimilar_fixedPoint k F₀ L ha_ne

/-- Base interface geometry, circular arc (`Re(k) = 0`) and logarithmic spiral representations,
generation iterates `Γₙ(s₁) = F₀ + a^n (Γ₀(s₁) - F₀)`, and convergence `Γₙ(s₁) → F₀` when
`Im(k) > 0` and `L > 0`. -/
theorem rem_canonical_base_interface_arc_spiral_and_iterates (A k F₀ : ℂ) (L : ℝ) :
    let Γ : ℕ → ℝ → ℂ := fun n s₁ ↦
      canonicalConformalMap A k F₀ ((s₁ : ℂ) + (n : ℂ) * (Complex.I * (L : ℂ)))
    let a := Complex.exp (Complex.I * k * L)
    (∀ s₁ : ℝ, Γ 0 s₁ = canonicalConformalMap A k F₀ s₁ ∧
      Γ 0 s₁ = F₀ + (Complex.exp A / k) * Complex.exp (k * s₁)) ∧
      (k.re = 0 → ∀ s₁ : ℝ, ‖Γ 0 s₁ - F₀‖ = ‖Complex.exp A / k‖) ∧
      (∀ s₁ : ℝ, Γ 0 s₁ = F₀ + (Complex.exp A / k) * (Real.exp (k.re * s₁) : ℂ) *
        Complex.exp (Complex.I * (k.im * s₁))) ∧
      (∀ (n : ℕ) (s₁ : ℝ), Γ n s₁ = F₀ + a ^ n * (Γ 0 s₁ - F₀)) ∧
      (0 < k.im → 0 < L → ∀ s₁ : ℝ, Tendsto (fun n ↦ Γ n s₁) atTop (𝓝 F₀)) := by
  intro Γ a
  have hbase : ∀ s₁ : ℝ, Γ 0 s₁ = canonicalConformalMap A k F₀ s₁ ∧
      Γ 0 s₁ = F₀ + (Complex.exp A / k) * Complex.exp (k * s₁) := by
    intro s₁
    refine ⟨?_, ?_⟩
    · simp [Γ]
    · simp only [Γ, canonicalConformalMap_apply, Nat.cast_zero, zero_mul, add_zero]
      ring
  have harc : k.re = 0 → ∀ s₁ : ℝ, ‖Γ 0 s₁ - F₀‖ = ‖Complex.exp A / k‖ := by
    intro hre s₁
    rw [(hbase s₁).2, add_sub_cancel_left, norm_mul, Complex.norm_exp]
    simp [hre]
  have hspiral : ∀ s₁ : ℝ, Γ 0 s₁ = F₀ + (Complex.exp A / k) * (Real.exp (k.re * s₁) : ℂ) *
      Complex.exp (Complex.I * (k.im * s₁)) := by
    intro s₁
    rw [(hbase s₁).2, Complex.ofReal_exp]
    have hsplit : k * (s₁ : ℂ) = ((k.re * s₁ : ℝ) : ℂ) + Complex.I * (k.im * s₁) := by
      nth_rw 1 [← Complex.re_add_im k]
      push_cast
      ring
    rw [hsplit, Complex.exp_add]
    ring
  have hiter : ∀ (n : ℕ) (s₁ : ℝ), Γ n s₁ = F₀ + a ^ n * (Γ 0 s₁ - F₀) := by
    intro n s₁
    induction n with
    | zero =>
      simp [Γ, add_comm]
    | succ n ih =>
      have hstep : Γ (n + 1) s₁ - F₀ = a * (Γ n s₁ - F₀) := by
        simp only [Γ, canonicalConformalMap_apply, add_sub_cancel_right]
        have hexp_step : Complex.exp (k * ((s₁ : ℂ) + ((n + 1 : ℕ) : ℂ) * (Complex.I * L))) =
            a * Complex.exp (k * ((s₁ : ℂ) + (n : ℂ) * (Complex.I * L))) := by
          dsimp [a]
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_step]
        ring
      calc
        Γ (n + 1) s₁ = F₀ + (Γ (n + 1) s₁ - F₀) := by ring
        _ = F₀ + a * (Γ n s₁ - F₀) := by rw [hstep]
        _ = F₀ + a * (F₀ + a ^ n * (Γ 0 s₁ - F₀) - F₀) := by rw [ih]
        _ = F₀ + a ^ (n + 1) * (Γ 0 s₁ - F₀) := by rw [pow_succ']; ring
  have hconv : 0 < k.im → 0 < L → ∀ s₁ : ℝ, Tendsto (fun n ↦ Γ n s₁) atTop (𝓝 F₀) := by
    intro hk hL s₁
    have ha_lt : ‖a‖ < 1 := ((thm_canonical_selfsimilar_contractive k L).2 hL).mpr hk
    have hpow : Tendsto (fun n : ℕ ↦ ‖a‖ ^ n * ‖Γ 0 s₁ - F₀‖) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha_lt).mul_const ‖Γ 0 s₁ - F₀‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow
    rw [hiter n s₁, add_sub_cancel_left, norm_mul, norm_pow]
  exact ⟨hbase, harc, hspiral, hiter, hconv⟩

end CanonicalSelfSimilar

/-! ### Conformal Classification Links and Zero-Gradient Counterexample -/

section ClassificationAndErrata

/-- Progression-rate field `ρ(s₁, s₂) = exp(Re(A) + Re(k) s₁ - Im(k) s₂)` of the canonical
affine conformal generator `φ(z) = A + k z`. -/
def canonicalRho (A k : ℂ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (A.re + k.re * p.1 - k.im * p.2)

theorem canonicalRho_def (A k : ℂ) (p : ℝ × ℝ) :
    canonicalRho A k p = Real.exp (A.re + k.re * p.1 - k.im * p.2) :=
  rfl

@[simp, grind =]
theorem canonicalRho_apply (A k : ℂ) (p : ℝ × ℝ) :
    canonicalRho A k p = Real.exp (A.re + k.re * p.1 - k.im * p.2) :=
  rfl

/-- Orientation field `θ(s₁, s₂) = Im(A) + Im(k) s₁ + Re(k) s₂` of the canonical affine
conformal generator `φ(z) = A + k z`. -/
def canonicalTheta (A k : ℂ) (p : ℝ × ℝ) : ℝ :=
  A.im + k.im * p.1 + k.re * p.2

theorem canonicalTheta_def (A k : ℂ) (p : ℝ × ℝ) :
    canonicalTheta A k p = A.im + k.im * p.1 + k.re * p.2 :=
  rfl

@[simp, grind =]
theorem canonicalTheta_apply (A k : ℂ) (p : ℝ × ℝ) :
    canonicalTheta A k p = A.im + k.im * p.1 + k.re * p.2 :=
  rfl

/-- Identification `conformalLogField (canonicalRho A k) (canonicalTheta A k) z = A + k z`. -/
theorem conformalLogField_canonical (A k z : ℂ) :
    conformalLogField (canonicalRho A k) (canonicalTheta A k) z =
      canonicalConformalField A k z := by
  simp only [conformalLogField_apply, canonicalRho_apply, canonicalTheta_apply,
    Real.log_exp, canonicalConformalField_apply]
  apply Complex.ext <;> simp <;> ring

/-- The canonical fields `(canonicalRho A k, canonicalTheta A k)` satisfy the log-polar
Cauchy–Riemann system on all of `ℝ × ℝ`, embedding canonical self-similar conformal trees inside
the class of conformal patch trees. -/
theorem satisfiesLogPolarCR_canonical (A k : ℂ) :
    SatisfiesLogPolarCR (canonicalRho A k) (canonicalTheta A k) Set.univ := by
  have hfst : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ p.1) Set.univ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ
  have hsnd : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ p.2) Set.univ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ
  have hlin_ρ : AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ A.re + k.re * p.1 - k.im * p.2) Set.univ :=
    ((analyticOnNhd_const.add (analyticOnNhd_const.mul hfst)).sub
      (analyticOnNhd_const.mul hsnd))
  have hθ_an : AnalyticOnNhd ℝ (canonicalTheta A k) Set.univ :=
    ((analyticOnNhd_const.add (analyticOnNhd_const.mul hfst)).add
      (analyticOnNhd_const.mul hsnd))
  have hρ_an : AnalyticOnNhd ℝ (canonicalRho A k) Set.univ :=
    fun p hp ↦ (hlin_ρ p hp).rexp'
  refine ⟨isOpen_univ, hρ_an, hθ_an, fun p _ ↦ Real.exp_pos _, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · have hd₁ : HasDerivAt (fun s₁ : ℝ ↦ Real.log (canonicalRho A k (s₁, p.2))) k.re p.1 := by
      simp only [canonicalRho_apply, Real.log_exp]
      simpa using ((hasDerivAt_id p.1).const_mul k.re).const_add A.re |>.sub_const (k.im * p.2)
    have hd₂ : HasDerivAt (fun s₂ : ℝ ↦ canonicalTheta A k (p.1, s₂)) k.re p.2 := by
      simp only [canonicalTheta_apply]
      simpa using ((hasDerivAt_id p.2).const_mul k.re).const_add (A.im + k.im * p.1)
    rw [hd₁.deriv, hd₂.deriv]
  · have hd₁ : HasDerivAt (fun s₂ : ℝ ↦ Real.log (canonicalRho A k (p.1, s₂))) (-k.im) p.2 := by
      simp only [canonicalRho_apply, Real.log_exp]
      simpa using (((hasDerivAt_id p.2).const_mul k.im).const_sub (A.re + k.re * p.1))
    have hd₂ : HasDerivAt (fun s₁ : ℝ ↦ canonicalTheta A k (s₁, p.2)) k.im p.1 := by
      simp only [canonicalTheta_apply]
      simpa using (((hasDerivAt_id p.1).const_mul k.im).const_add A.im).add_const (k.re * p.2)
    rw [hd₁.deriv, hd₂.deriv]

/-- Every canonical self-similar conformal map (`k ≠ 0`) defines a conformal patch realisation
everywhere on `ℝ × ℝ` with conformal factor `λ(p) = exp(Re(A) + Re(k) p₁ - Im(k) p₂)`. -/
theorem canonical_is_conformal_patch_tree (A k F₀ : ℂ) (hk : k ≠ 0) (p : ℝ × ℝ) :
    let γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ complexToEuclidean2 (canonicalConformalMap A k F₀ ⟨s.1, s.2⟩)
    ConformalAt (canonicalConformalMap A k F₀) ⟨p.1, p.2⟩ ∧
      ConformalAt (γ ∘ WithLp.ofLp) (WithLp.toLp 2 p) ∧
      (∀ u v : ℝ × ℝ,
        inner ℝ (fderiv ℝ γ p u) (fderiv ℝ γ p v) =
          (canonicalRho A k p) ^ 2 * (u.1 * v.1 + u.2 * v.2)) ∧
      inner ℝ (fderiv ℝ γ p (1, 0)) (fderiv ℝ γ p (0, 1)) = 0 ∧
      ‖fderiv ℝ γ p (1, 0)‖ = canonicalRho A k p ∧
      ‖fderiv ℝ γ p (0, 1)‖ = canonicalRho A k p := by
  have hF : HasDerivAt (canonicalConformalMap A k F₀)
      (Complex.exp (conformalLogField (canonicalRho A k) (canonicalTheta A k) ⟨p.1, p.2⟩))
      ⟨p.1, p.2⟩ := by
    rw [conformalLogField_canonical]
    exact (thm_canonical_selfsimilar A k F₀ 1 hk).1 ⟨p.1, p.2⟩
  rcases thm_conformal_patch_tree (Real.exp_pos _) hF with
    ⟨h1, h2, h3, h4, h5, h6, _, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Planar complex similarity transformation `w ↦ a w + b`. -/
def complexSimilarity (a b w : ℂ) : ℂ :=
  a * w + b

theorem complexSimilarity_def (a b w : ℂ) :
    complexSimilarity a b w = a * w + b :=
  rfl

@[simp, grind =]
theorem complexSimilarity_apply (a b w : ℂ) :
    complexSimilarity a b w = a * w + b :=
  rfl

/-- For `a ≠ 0`, `complexSimilarity a b` is conformal everywhere on `ℂ`. -/
theorem complexSimilarity_conformalAt {a b : ℂ} (ha : a ≠ 0) (w : ℂ) :
    ConformalAt (complexSimilarity a b) w := by
  have hd : HasDerivAt (complexSimilarity a b) a w := by
    have h0 : HasDerivAt (fun u : ℂ ↦ a * u + b) (a * 1) w :=
      ((hasDerivAt_id w).const_mul a).add_const b
    change HasDerivAt (fun u : ℂ ↦ a * u + b) a w
    simpa only [mul_one] using h0
  exact hd.differentiableAt.conformalAt (by rw [hd.deriv]; exact ha)

/-- Distance scaling `dist (a w₁ + b) (a w₂ + b) = ‖a‖ * dist w₁ w₂` for `complexSimilarity`. -/
theorem complexSimilarity_dist (a b w₁ w₂ : ℂ) :
    dist (complexSimilarity a b w₁) (complexSimilarity a b w₂) = ‖a‖ * dist w₁ w₂ := by
  simp only [complexSimilarity_apply, dist_eq_norm]
  rw [show a * w₁ + b - (a * w₂ + b) = a * (w₁ - w₂) by ring, norm_mul]

/-- In a canonical self-similar conformal tree, the interface evolution operator acts on the
inherited interface sequence `Γₙ(s₁) = F(s₁ + i n L)` by the similarity `complexSimilarity a b`,
so all generations belong to a single similarity class. -/
theorem canonical_interface_evolution_similarity (A k F₀ : ℂ) (L : ℝ) (n : ℕ) (s₁ : ℝ) :
    let Γ : ℕ → ℝ → ℂ := fun m s ↦
      canonicalConformalMap A k F₀ ((s : ℂ) + (m : ℂ) * (Complex.I * (L : ℂ)))
    let a := Complex.exp (Complex.I * k * L)
    let b := (1 - a) * F₀
    Γ (n + 1) s₁ = complexSimilarity a b (Γ n s₁) ∧
      Γ n s₁ = complexSimilarity (a ^ n) ((1 - a ^ n) * F₀) (Γ 0 s₁) := by
  intro Γ a b
  have hiter : ∀ m s, Γ m s = F₀ + a ^ m * (Γ 0 s - F₀) :=
    (rem_canonical_base_interface_arc_spiral_and_iterates A k F₀ L).2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [hiter (n + 1) s₁, hiter n s₁]
    simp only [complexSimilarity_apply]
    dsimp [b]
    rw [pow_succ']
    ring
  · rw [hiter n s₁]
    simp only [complexSimilarity_apply]
    ring

/-- Counterexample at `k = 0`: for `L > 0`, any holomorphic primitive `F` of
`z ↦ exp (canonicalConformalField A 0 z) = exp A` satisfies `F(z + i L) = F(z) + i L e^A`
(translation, as in interface-preserving trees), which differs from `a F(z) + b = F(z)` where
`a = e^{i · 0 · L} = 1` and `b = (1 - a) F₀ = 0`. -/
theorem counterexample_canonical_selfsimilar_k_zero (A F₀ z : ℂ) (L : ℝ) (hL : 0 < L)
    (F : ℂ → ℂ)
    (hF : ∀ w : ℂ, HasDerivAt F (Complex.exp (canonicalConformalField A 0 w)) w) :
    let a := Complex.exp (Complex.I * 0 * L)
    let b := (1 - a) * F₀
    a = 1 ∧ b = 0 ∧ F (z + Complex.I * L) = F z + Complex.I * L * Complex.exp A ∧
      F (z + Complex.I * L) ≠ a * F z + b := by
  intro a b
  have ha : a = 1 := by simp [a]
  have hb : b = 0 := by simp [b, ha]
  let g : ℂ → ℂ := F - fun w ↦ Complex.exp A * w + F 0
  have hg_diff : Differentiable ℂ g := by
    intro w
    exact ((hF w).differentiableAt).sub
      (((differentiableAt_id.const_mul (Complex.exp A)).add_const (F 0)))
  have hg_deriv : ∀ w : ℂ, deriv g w = 0 := by
    intro w
    have h1 : HasDerivAt F (Complex.exp A) w := by
      simpa [canonicalConformalField] using hF w
    have h2 : HasDerivAt (fun u : ℂ ↦ Complex.exp A * u + F 0) (Complex.exp A) w := by
      simpa using ((hasDerivAt_id w).const_mul (Complex.exp A)).add_const (F 0)
    exact ((h1.sub h2).congr_deriv (sub_self _)).deriv
  have hg_const : g (z + Complex.I * L) = g z :=
    is_const_of_deriv_eq_zero hg_diff hg_deriv (z + Complex.I * L) z
  have hshift : F (z + Complex.I * L) = F z + Complex.I * L * Complex.exp A := by
    simp only [g, Pi.sub_apply] at hg_const
    linear_combination hg_const
  have hne : F (z + Complex.I * L) ≠ a * F z + b := by
    rw [hshift, ha, hb, one_mul, add_zero]
    intro heq
    have hzero : Complex.I * (L : ℂ) * Complex.exp A = 0 := by
      linear_combination heq
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hL_ne) (Complex.exp_ne_zero A) hzero
  exact ⟨ha, hb, hshift, hne⟩

/-- Explicit linear primitive witness `F(w) = e^A w + F₀` instantiating
`counterexample_canonical_selfsimilar_k_zero`. -/
theorem counterexample_canonical_selfsimilar_k_zero_witness (A F₀ z : ℂ) (L : ℝ) (hL : 0 < L) :
    let F : ℂ → ℂ := fun w ↦ Complex.exp A * w + F₀
    let a := Complex.exp (Complex.I * 0 * L)
    let b := (1 - a) * F₀
    (∀ w : ℂ, HasDerivAt F (Complex.exp (canonicalConformalField A 0 w)) w) ∧
      F (z + Complex.I * L) = F z + Complex.I * L * Complex.exp A ∧
      F (z + Complex.I * L) ≠ a * F z + b := by
  intro F a b
  have hF : ∀ w : ℂ, HasDerivAt F (Complex.exp (canonicalConformalField A 0 w)) w := by
    intro w
    simpa [F, canonicalConformalField] using
      ((hasDerivAt_id w).const_mul (Complex.exp A)).add_const F₀
  rcases counterexample_canonical_selfsimilar_k_zero A F₀ z L hL F hF with ⟨_, _, h1, h2⟩
  exact ⟨hF, h1, h2⟩

end ClassificationAndErrata

end Papers.arxiv_2606_06400
