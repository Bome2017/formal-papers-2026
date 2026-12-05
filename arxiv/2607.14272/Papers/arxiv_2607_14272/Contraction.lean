module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sublevel Sets and Gain-Hessian Contraction Theory (`arXiv:2607.14272v1`)

Formalization of potential sublevel sets, directional-derivative contraction on convex sets,
gain-Hessian contraction for guided vector fields `f(x) = u(x) - K(x) ∇V(x)`, and product
positivity for commuting positive self-adjoint Hilbert-space operators in Appendix B-D of
Jingdong Zhang, Xinze Li, Yize Jiang, Luan Yang, Minkai Xu, and Junhong Liu, *Lyapunov Guidance: A
Unified Framework for Stabilizing Generative Flows* (`arXiv:2607.14272v1`).

## Main declarations

- **Sublevel sets**:
  - `sublevelSet`, `sublevelSet_def`, `mem_sublevelSet_iff`, `sublevelSet_mono`,
    `isClosed_sublevelSet`, `measurableSet_sublevelSet`.
- **Directional-derivative and gain-Hessian contraction**:
  - `contraction_of_fderiv_bound`, `contraction_of_gain_hessian`,
    `contraction_of_const_gain_hessian`, `contraction_of_scalar_gain_hessian`.
- **Commuting self-adjoint gain-Hessian contraction**:
  - `inner_comp_nonneg_of_commute`, `mul_norm_sq_le_inner_comp_of_commute`,
    `isSelfAdjoint_fderiv_gradient`, `contraction_of_commuting_gain_hessian`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`), Appendix B-D, Lemma 1
  (`\label{lem:lyap-to-contract}`, lines 1162–1217).

## Formalization Notes

In Lemma `\label{lem:lyap-to-contract}` (lines 1162–1217), the proof infers `K_t ∇² V ⪰ κ m I` from
`K_t ⪰ κ I` and `∇² V ⪰ m I`, which fails when the symmetric positive-definite operators `K_t(x)`
and `∇² V(x)` do not commute (`erratum_lem_lyap_to_contract_noncommuting` in
`Papers.arxiv_2607_14272.Errata`). `contraction_of_gain_hessian` assumes the symmetrized
lower bound `μ * ‖v‖ ^ 2 ≤ ⟪v, K z (fderiv ℝ (∇ V) z v)⟫_ℝ`, and
`contraction_of_commuting_gain_hessian` proves `μ = κ * m` when `K z` is self-adjoint and commutes
with `fderiv ℝ (∇ V) z` (including scalar gains in `contraction_of_scalar_gain_hessian`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter Function MeasureTheory Set Topology
open scoped Gradient InnerProductSpace NNReal

/-! ### 1. Sublevel Sets -/

section Sublevel

/-- Sublevel set `{x | V x ≤ ρ}` of a real-valued potential `V : E → ℝ` at level `ρ : ℝ`. -/
@[expose]
def sublevelSet {E : Type*} (V : E → ℝ) (ρ : ℝ) : Set E :=
  {x | V x ≤ ρ}

/-- Definitional equation for `sublevelSet`. -/
lemma sublevelSet_def {E : Type*} (V : E → ℝ) (ρ : ℝ) :
    sublevelSet V ρ = {x | V x ≤ ρ} := by
  rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {E : Type*} {V : E → ℝ} {ρ : ℝ} {x : E} :
    x ∈ sublevelSet V ρ ↔ V x ≤ ρ := by
  rfl

/-- Monotonicity of `sublevelSet` with respect to the threshold `ρ`. -/
theorem sublevelSet_mono {E : Type*} (V : E → ℝ) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    sublevelSet V ρ₁ ⊆ sublevelSet V ρ₂ :=
  fun _ hx ↦ hx.trans h

/-- A sublevel set of a continuous function is closed. -/
theorem isClosed_sublevelSet {E : Type*} [TopologicalSpace E] {V : E → ℝ} (hV : Continuous V)
    (ρ : ℝ) : IsClosed (sublevelSet V ρ) :=
  isClosed_le hV continuous_const

/-- A sublevel set of a continuous function is Borel measurable. -/
theorem measurableSet_sublevelSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {V : E → ℝ} (hV : Continuous V) (ρ : ℝ) :
    MeasurableSet (sublevelSet V ρ) :=
  (isClosed_sublevelSet hV ρ).measurableSet

end Sublevel

/-! ### 2. Directional-Derivative and Gain-Hessian Contraction -/

section FDerivContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma intervalIntegrable_of_hasDerivAt_le_const {F F' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hF : ∀ θ ∈ Icc a b, HasDerivAt F (F' θ) θ) (hC : ∀ θ ∈ Icc a b, F' θ ≤ C) :
    IntervalIntegrable F' volume a b := by
  let H : ℝ → ℝ := fun θ ↦ C * θ - F θ
  let H' : ℝ → ℝ := fun θ ↦ C - F' θ
  have hH : ∀ θ ∈ Icc a b, HasDerivAt H (H' θ) θ := fun θ hθ ↦
    ((hasDerivAt_id θ).const_mul C |>.congr_deriv (mul_one C)).sub (hF θ hθ)
  have hH_mono : MonotoneOn H (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (HasDerivAt.continuousOn hH)
      (fun θ hθ ↦ (hH θ (interior_subset hθ)).hasDerivWithinAt)
      (fun θ hθ ↦ sub_nonneg.2 (hC θ (interior_subset hθ)))
  have h_img_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (H '' Icc a b) := by
    have hsub : H '' Icc a b ⊆ Icc (H a) (H b) := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨hH_mono (left_mem_Icc.2 hab) hθ hθ.1, hH_mono hθ (right_mem_Icc.2 hab) hθ.2⟩
    exact (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono_set hsub
  have hH'_int : IntegrableOn H' (Icc a b) := by
    have h := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Icc
      (fun θ hθ ↦ (hH θ hθ).hasDerivWithinAt) hH_mono (fun _ ↦ (1 : ℝ))).1
      (by simpa only [smul_eq_mul, mul_one] using h_img_int)
    simpa only [smul_eq_mul, mul_one] using h
  have hF'_int : IntegrableOn F' (Icc a b) := by
    have heq : (fun θ ↦ C - H' θ) = F' := funext fun θ ↦ by dsimp [H']; ring
    rw [← heq]
    exact (integrableOn_const (C := C) measure_Icc_lt_top.ne).sub hH'_int
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hF'_int

/-- **Directional derivative contraction criterion**: on any convex set `S`, if `f : E → E` is
Fréchet differentiable at every point of `S` and satisfies
`⟪v, fderiv ℝ f z v⟫_ℝ ≤ -δ * ‖v‖ ^ 2` for all `z ∈ S` and `v : E`, then
`⟪x - y, f x - f y⟫_ℝ ≤ -δ * ‖x - y‖ ^ 2` for all `x, y ∈ S`. -/
theorem contraction_of_fderiv_bound {S : Set E} (hS : Convex ℝ S) {f : E → E} {δ : ℝ}
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hbound : ∀ z ∈ S, ∀ v, ⟪v, fderiv ℝ f z v⟫_ℝ ≤ -δ * ‖v‖ ^ 2) :
    ∀ x ∈ S, ∀ y ∈ S, ⟪x - y, f x - f y⟫_ℝ ≤ -δ * ‖x - y‖ ^ 2 := by
  intro x hx y hy
  let v : E := x - y
  let γ : ℝ → E := fun θ ↦ y + θ • v
  have hγ_mem : ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ S := fun θ hθ ↦
    hS.add_smul_sub_mem hy hx hθ
  let g : ℝ → ℝ := fun θ ↦ ⟪v, f (γ θ)⟫_ℝ
  let g' : ℝ → ℝ := fun θ ↦ ⟪v, fderiv ℝ f (γ θ) v⟫_ℝ
  have hg_deriv : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' θ) θ := by
    intro θ hθ
    have hγ_d : HasDerivAt γ v θ := by
      simpa [γ] using ((hasDerivAt_id θ).smul_const v).const_add y
    have hf_d : HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ θ) v) θ :=
      (hf (γ θ) (hγ_mem θ hθ)).hasFDerivAt.comp_hasDerivAt θ hγ_d
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt θ hf_d
  have hg_int : IntervalIntegrable g' volume 0 1 :=
    intervalIntegrable_of_hasDerivAt_le_const zero_le_one hg_deriv
      (fun θ hθ ↦ hbound (γ θ) (hγ_mem θ hθ) v)
  have hftc : ∫ θ in (0 : ℝ)..1, g' θ = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hg_deriv θ ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hθ)) hg_int
  have hg_sub : g 1 - g 0 = ⟪x - y, f x - f y⟫_ℝ := by
    simp [g, γ, v, inner_sub_right]
  have hint_le : ∫ θ in (0 : ℝ)..1, g' θ ≤ ∫ _ in (0 : ℝ)..1, (-δ * ‖v‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one hg_int intervalIntegrable_const
      (fun θ hθ ↦ hbound (γ θ) (hγ_mem θ hθ) v)
  rw [hftc, hg_sub] at hint_le
  simpa [v] using hint_le

end FDerivContraction

section GainHessianContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem contraction_of_gain_hessian_aux {S : Set E} (hS : Convex ℝ S)
    {u : E → E} {V : E → ℝ} {K : E → (E →L[ℝ] E)} {L μ ε : ℝ}
    (hu : ∀ z ∈ S, DifferentiableAt ℝ u z)
    (hu_bound : ∀ z ∈ S, ∀ v, ⟪v, fderiv ℝ u z v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hgV : ∀ z ∈ S, DifferentiableAt ℝ (∇ V) z)
    (hKH : ∀ z ∈ S, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, K z (fderiv ℝ (∇ V) z v)⟫_ℝ)
    (hK : ∀ z ∈ S, DifferentiableAt ℝ K z)
    (hK_err : ∀ z ∈ S, ∀ v, ‖(fderiv ℝ K z v) (∇ V z)‖ ≤ ε * ‖v‖) :
    ∀ x ∈ S, ∀ y ∈ S,
      ⟪x - y, (u x - K x (∇ V x)) - (u y - K y (∇ V y))⟫_ℝ ≤
        -(μ - L - ε) * ‖x - y‖ ^ 2 := by
  let f : E → E := fun z ↦ u z - K z (∇ V z)
  have hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z := fun z hz ↦
    (hu z hz).sub ((hK z hz).clm_apply (hgV z hz))
  refine contraction_of_fderiv_bound hS hf_diff fun z hz v ↦ ?_
  have hfd : HasFDerivAt f
      (fderiv ℝ u z - ((K z).comp (fderiv ℝ (∇ V) z) + (fderiv ℝ K z).flip (∇ V z))) z :=
    (hu z hz).hasFDerivAt.sub ((hK z hz).hasFDerivAt.clm_apply (hgV z hz).hasFDerivAt)
  rw [hfd.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, inner_sub_right, inner_add_right]
  have h1 : ⟪v, fderiv ℝ u z v⟫_ℝ ≤ L * ‖v‖ ^ 2 := hu_bound z hz v
  have h2 : μ * ‖v‖ ^ 2 ≤ ⟪v, K z (fderiv ℝ (∇ V) z v)⟫_ℝ := hKH z hz v
  have h3 : -⟪v, (fderiv ℝ K z v) (∇ V z)⟫_ℝ ≤ ε * ‖v‖ ^ 2 := by
    have hcs : |⟪v, (fderiv ℝ K z v) (∇ V z)⟫_ℝ| ≤ ‖v‖ * ‖(fderiv ℝ K z v) (∇ V z)‖ :=
      abs_real_inner_le_norm _ _
    have herr := mul_le_mul_of_nonneg_left (hK_err z hz v) (norm_nonneg v)
    linarith [(abs_le.1 hcs).1, show ‖v‖ * (ε * ‖v‖) = ε * ‖v‖ ^ 2 by ring]
  linarith

/-- **Gain-Hessian contraction lemma**: for a guided vector field `f x = u x - K x (∇ V x)` on a
convex set `S`, if `u` has one-sided directional derivative upper bound `L`, the gain-Hessian
product satisfies `μ * ‖v‖ ^ 2 ≤ ⟪v, K z (fderiv ℝ (∇ V) z v)⟫_ℝ`, `‖fderiv ℝ K z‖ ≤ B`, and
`‖∇ V z‖ ≤ G` on `S`, then `f` is contracting on `S` with rate `μ - L - B * G`. -/
theorem contraction_of_gain_hessian {S : Set E} (hS : Convex ℝ S)
    {u : E → E} {V : E → ℝ} {K : E → (E →L[ℝ] E)} {L μ B G : ℝ}
    (hu : ∀ z ∈ S, DifferentiableAt ℝ u z)
    (hu_bound : ∀ z ∈ S, ∀ v, ⟪v, fderiv ℝ u z v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hgV : ∀ z ∈ S, DifferentiableAt ℝ (∇ V) z)
    (hKH : ∀ z ∈ S, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, K z (fderiv ℝ (∇ V) z v)⟫_ℝ)
    (hK : ∀ z ∈ S, DifferentiableAt ℝ K z)
    (hK_bound : ∀ z ∈ S, ‖fderiv ℝ K z‖ ≤ B)
    (hgV_bound : ∀ z ∈ S, ‖∇ V z‖ ≤ G) :
    ∀ x ∈ S, ∀ y ∈ S,
      ⟪x - y, (u x - K x (∇ V x)) - (u y - K y (∇ V y))⟫_ℝ ≤
        -(μ - L - B * G) * ‖x - y‖ ^ 2 := by
  refine contraction_of_gain_hessian_aux hS hu hu_bound hgV hKH hK fun z hz v ↦ ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hK_bound z hz)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hgV_bound z hz)
  calc ‖(fderiv ℝ K z v) (∇ V z)‖
      ≤ ‖fderiv ℝ K z v‖ * ‖∇ V z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ K z‖ * ‖v‖) * ‖∇ V z‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (B * ‖v‖) * G :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hK_bound z hz) (norm_nonneg v))
          (hgV_bound z hz) (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg v))
    _ = (B * G) * ‖v‖ := by ring

/-- **Constant-gain Hessian contraction**: specialization of `contraction_of_gain_hessian` to a
spatially constant operator `K : E →L[ℝ] E`, where `B = 0` and no bound on `‖∇ V‖` is needed. -/
theorem contraction_of_const_gain_hessian {S : Set E} (hS : Convex ℝ S)
    {u : E → E} {V : E → ℝ} (K : E →L[ℝ] E) {L μ : ℝ}
    (hu : ∀ z ∈ S, DifferentiableAt ℝ u z)
    (hu_bound : ∀ z ∈ S, ∀ v, ⟪v, fderiv ℝ u z v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hgV : ∀ z ∈ S, DifferentiableAt ℝ (∇ V) z)
    (hKH : ∀ z ∈ S, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, K (fderiv ℝ (∇ V) z v)⟫_ℝ) :
    ∀ x ∈ S, ∀ y ∈ S,
      ⟪x - y, (u x - K (∇ V x)) - (u y - K (∇ V y))⟫_ℝ ≤ -(μ - L) * ‖x - y‖ ^ 2 := by
  have h := contraction_of_gain_hessian_aux hS (K := fun _ ↦ K) (ε := 0)
    hu hu_bound hgV hKH (fun _ _ ↦ differentiableAt_const K)
    (fun z _ v ↦ by simp)
  simpa only [sub_zero] using h

/-- **Scalar-gain Hessian contraction**: when `K z = κ z • id` with `0 ≤ κ₀ ≤ κ z`,
`‖fderiv ℝ κ z‖ ≤ B`, and `V` is `m`-strongly convex on `S` (`0 ≤ m`), the guided field
`u x - κ x • ∇ V x` contracts on `S` with rate `κ₀ * m - L - B * G`. -/
theorem contraction_of_scalar_gain_hessian {S : Set E} (hS : Convex ℝ S)
    {u : E → E} {V : E → ℝ} {κ : E → ℝ} {L κ₀ m B G : ℝ}
    (hκ₀ : 0 ≤ κ₀) (hm : 0 ≤ m)
    (hu : ∀ z ∈ S, DifferentiableAt ℝ u z)
    (hu_bound : ∀ z ∈ S, ∀ v, ⟪v, fderiv ℝ u z v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hgV : ∀ z ∈ S, DifferentiableAt ℝ (∇ V) z)
    (hV_sc : ∀ z ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ V) z v⟫_ℝ)
    (hκ : ∀ z ∈ S, DifferentiableAt ℝ κ z)
    (hκ_low : ∀ z ∈ S, κ₀ ≤ κ z)
    (hκ_bound : ∀ z ∈ S, ‖fderiv ℝ κ z‖ ≤ B)
    (hgV_bound : ∀ z ∈ S, ‖∇ V z‖ ≤ G) :
    ∀ x ∈ S, ∀ y ∈ S,
      ⟪x - y, (u x - κ x • ∇ V x) - (u y - κ y • ∇ V y)⟫_ℝ ≤
        -(κ₀ * m - L - B * G) * ‖x - y‖ ^ 2 := by
  let K : E → (E →L[ℝ] E) := fun z ↦ κ z • ContinuousLinearMap.id ℝ E
  have hfd : ∀ z ∈ S, HasFDerivAt K ((fderiv ℝ κ z).smulRight (ContinuousLinearMap.id ℝ E)) z :=
    fun z hz ↦ (hκ z hz).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ E)
  have hKH : ∀ z ∈ S, ∀ v, (κ₀ * m) * ‖v‖ ^ 2 ≤ ⟪v, K z (fderiv ℝ (∇ V) z v)⟫_ℝ := by
    intro z hz v
    simp only [K, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right]
    rw [mul_assoc]
    exact mul_le_mul (hκ_low z hz) (hV_sc z hz v) (mul_nonneg hm (sq_nonneg _))
      (hκ₀.trans (hκ_low z hz))
  refine contraction_of_gain_hessian_aux hS hu hu_bound hgV hKH
    (fun z hz ↦ (hfd z hz).differentiableAt) fun z hz v ↦ ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hκ_bound z hz)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hgV_bound z hz)
  rw [(hfd z hz).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply,
    norm_smul]
  calc ‖fderiv ℝ κ z v‖ * ‖∇ V z‖
      ≤ (‖fderiv ℝ κ z‖ * ‖v‖) * ‖∇ V z‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (B * ‖v‖) * G :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hκ_bound z hz) (norm_nonneg v))
          (hgV_bound z hz) (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg v))
    _ = (B * G) * ‖v‖ := by ring

end GainHessianContraction

/-! ### 3. Commuting Positive Self-Adjoint Operators -/

section PolyHelpers

private noncomputable def sqrtSeriesPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | n + 1 => (1 / 2 : ℝ) • (Polynomial.X + sqrtSeriesPoly n ^ 2)

private lemma poly_eval_nonneg_of_coeff_nonneg {P : Polynomial ℝ} (hP : ∀ k, 0 ≤ P.coeff k)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hP k) (pow_nonneg hx k)

private lemma sqrtSeriesPoly_coeff_nonneg (n k : ℕ) : 0 ≤ (sqrtSeriesPoly n).coeff k := by
  induction n generalizing k with
  | zero => simp [sqrtSeriesPoly]
  | succ n ih =>
      simp only [sqrtSeriesPoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        Polynomial.coeff_add, Polynomial.coeff_X, sq, Polynomial.coeff_mul]
      refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
      · split_ifs <;> norm_num
      · exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (ih ij.1) (ih ij.2)

private lemma sqrtSeriesPoly_sub_coeff_nonneg (n k : ℕ) :
    0 ≤ (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n).coeff k := by
  induction n generalizing k with
  | zero =>
      simp only [sqrtSeriesPoly, sub_zero, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Polynomial.coeff_X]
      split_ifs <;> norm_num
  | succ n ih =>
      have hdiff : sqrtSeriesPoly (n + 2) - sqrtSeriesPoly (n + 1) =
          (1 / 2 : ℝ) • ((sqrtSeriesPoly (n + 1) + sqrtSeriesPoly n) *
            (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n)) := by
        simp only [sqrtSeriesPoly, Algebra.smul_def]
        ring
      rw [hdiff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_mul]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ij _ ↦ mul_nonneg ?_ (ih ij.2))
      rw [Polynomial.coeff_add]
      exact add_nonneg (sqrtSeriesPoly_coeff_nonneg (n + 1) ij.1)
        (sqrtSeriesPoly_coeff_nonneg n ij.1)

private lemma sqrtSeriesPoly_eval_one_mono : Monotone fun n ↦ (sqrtSeriesPoly n).eval 1 := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [← sub_nonneg, ← Polynomial.eval_sub]
  exact poly_eval_nonneg_of_coeff_nonneg (sqrtSeriesPoly_sub_coeff_nonneg n) zero_le_one

private lemma sqrtSeriesPoly_eval_one_le (n : ℕ) : (sqrtSeriesPoly n).eval 1 ≤ 1 := by
  induction n with
  | zero => simp [sqrtSeriesPoly]
  | succ n ih =>
      rw [sqrtSeriesPoly, Algebra.smul_def, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_pow, ← Polynomial.C_eq_algebraMap, Polynomial.eval_C]
      have hnn : 0 ≤ (sqrtSeriesPoly n).eval 1 :=
        poly_eval_nonneg_of_coeff_nonneg (sqrtSeriesPoly_coeff_nonneg n) zero_le_one
      nlinarith

private lemma tendsto_sqrtSeriesPoly_sub_eval_one :
    Tendsto (fun n ↦ (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n).eval 1) atTop (𝓝 0) := by
  have hconv : Tendsto (fun n ↦ (sqrtSeriesPoly n).eval 1) atTop
      (𝓝 (⨆ n, (sqrtSeriesPoly n).eval 1)) :=
    tendsto_atTop_ciSup sqrtSeriesPoly_eval_one_mono
      ⟨1, Set.forall_mem_range.2 sqrtSeriesPoly_eval_one_le⟩
  have hconv1 : Tendsto (fun n ↦ (sqrtSeriesPoly (n + 1)).eval 1) atTop
      (𝓝 (⨆ n, (sqrtSeriesPoly n).eval 1)) :=
    (tendsto_add_atTop_iff_nat 1).2 hconv
  simpa only [Polynomial.eval_sub, sub_self] using hconv1.sub hconv

private lemma opNorm_aeval_le_eval_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) (Q : Polynomial ℝ)
    (hQ : ∀ k, 0 ≤ Q.coeff k) : ‖Polynomial.aeval T Q‖ ≤ Q.eval 1 := by
  have hpow_le : ∀ k : ℕ, ‖T ^ k‖ ≤ 1 := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    | succ k ih =>
        rw [pow_succ]
        calc ‖T ^ k * T‖ ≤ ‖T ^ k‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * 1 := mul_le_mul ih hT (norm_nonneg T) zero_le_one
          _ = 1 := one_mul 1
  have hsum := Q.as_sum_support_C_mul_X_pow
  have haeval : Polynomial.aeval T Q = ∑ k ∈ Q.support, Q.coeff k • T ^ k := by
    conv_lhs => rw [hsum]
    simp [Algebra.smul_def]
  have heval : Q.eval 1 = ∑ k ∈ Q.support, Q.coeff k := by
    conv_lhs => rw [hsum, ← Polynomial.coe_evalRingHom]
    simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_one, one_pow]
  rw [haeval, heval]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hQ k)]
  exact mul_le_of_le_one_right (hQ k) (hpow_le k)

private lemma isSymmetric_aeval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : T.IsSymmetric) (Q : Polynomial ℝ) :
    (Polynomial.aeval T Q).IsSymmetric := by
  have hpow : ∀ n : ℕ, (T ^ n).IsSymmetric := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        intro x y
        change ⟪(T ^ n * T) x, y⟫_ℝ = ⟪x, (T ^ n * T) y⟫_ℝ
        have hcomm : T ^ n * T = T * T ^ n := Commute.pow_left rfl n
        calc ⟪(T ^ n * T) x, y⟫_ℝ
            = ⟪(T ^ n) (T x), y⟫_ℝ := rfl
          _ = ⟪T x, (T ^ n) y⟫_ℝ := ih (T x) y
          _ = ⟪x, T ((T ^ n) y)⟫_ℝ := hT x ((T ^ n) y)
          _ = ⟪x, (T * T ^ n) y⟫_ℝ := rfl
          _ = ⟪x, (T ^ n * T) y⟫_ℝ := by rw [hcomm]
  refine Polynomial.induction_on' Q (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · rw [map_add]
    exact hp.add hq
  · rw [Polynomial.aeval_monomial]
    intro x y
    change ⟪a • (T ^ n) x, y⟫_ℝ = ⟪x, a • (T ^ n) y⟫_ℝ
    have htn : ⟪(T ^ n) x, y⟫_ℝ = ⟪x, (T ^ n) y⟫_ℝ := hpow n x y
    rw [real_inner_smul_left, real_inner_smul_right, htn]

end PolyHelpers

section CommutingOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Product of commuting positive operators**: on a real Hilbert space `E`, if `A : E →L[ℝ] E` is
self-adjoint, `Commute A B`, and `0 ≤ ⟪w, A w⟫_ℝ` and `0 ≤ ⟪w, B w⟫_ℝ` for all `w : E`, then
`0 ≤ ⟪v, A (B v)⟫_ℝ` for all `v : E`. -/
theorem inner_comp_nonneg_of_commute {A B : E →L[ℝ] E}
    (hA_sa : IsSelfAdjoint A) (hcomm : Commute A B)
    (hA_pos : ∀ w, 0 ≤ ⟪w, A w⟫_ℝ) (hB_pos : ∀ w, 0 ≤ ⟪w, B w⟫_ℝ) (v : E) :
    0 ≤ ⟪v, A (B v)⟫_ℝ := by
  have hA_sym : A.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA_sa
  let M : ℝ := ‖A‖ + 1
  have hM : 0 < M := by positivity
  let T : E →L[ℝ] E := 1 - M⁻¹ • A
  have hT_sym : T.IsSymmetric := fun x y ↦ by
    change ⟪x - M⁻¹ • A x, y⟫_ℝ = ⟪x, y - M⁻¹ • A y⟫_ℝ
    have hAxy : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := hA_sym x y
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hAxy]
  have hT_quad : ∀ w, 0 ≤ ⟪w, T w⟫_ℝ ∧ ⟪w, T w⟫_ℝ ≤ ‖w‖ ^ 2 := by
    intro w
    have heq : ⟪w, T w⟫_ℝ = ‖w‖ ^ 2 - M⁻¹ * ⟪w, A w⟫_ℝ := by
      simp [T, inner_sub_right, real_inner_smul_right]
    rw [heq]
    have hAw_le : ⟪w, A w⟫_ℝ ≤ M * ‖w‖ ^ 2 := by
      calc ⟪w, A w⟫_ℝ ≤ ‖w‖ * ‖A w‖ := real_inner_le_norm _ _
        _ ≤ ‖w‖ * (‖A‖ * ‖w‖) := mul_le_mul_of_nonneg_left (A.le_opNorm w) (norm_nonneg w)
        _ = ‖A‖ * ‖w‖ ^ 2 := by ring
        _ ≤ M * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hinv_le : M⁻¹ * ⟪w, A w⟫_ℝ ≤ ‖w‖ ^ 2 := by
      calc M⁻¹ * ⟪w, A w⟫_ℝ ≤ M⁻¹ * (M * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hAw_le (inv_nonneg.2 hM.le)
        _ = ‖w‖ ^ 2 := by field_simp [hM.ne']
    exact ⟨sub_nonneg.2 hinv_le, sub_le_self _ (mul_nonneg (inv_nonneg.2 hM.le) (hA_pos w))⟩
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    rcases eq_or_ne (T y) 0 with hTy | hTy
    · simp [hTy]
    · have hy : y ≠ 0 := fun hy0 ↦ hTy (by simp [hy0])
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hTy_pos : 0 < ‖T y‖ := norm_pos_iff.2 hTy
      let x : E := (‖y‖ / ‖T y‖) • T y
      have hx_norm : ‖x‖ = ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hy_pos.le hTy_pos.le),
          div_mul_cancel₀ _ hTy_pos.ne']
      have hpol : 4 * ⟪x, T y⟫_ℝ = ⟪x + y, T (x + y)⟫_ℝ - ⟪x - y, T (x - y)⟫_ℝ := by
        have hxy : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by
          calc ⟪y, T x⟫_ℝ = ⟪(T : E →ₗ[ℝ] E) x, y⟫_ℝ := real_inner_comm _ _
            _ = ⟪x, (T : E →ₗ[ℝ] E) y⟫_ℝ := hT_sym x y
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        rw [hxy]
        ring
      have hle4 : 4 * ⟪x, T y⟫_ℝ ≤ 4 * ‖y‖ ^ 2 := by
        calc 4 * ⟪x, T y⟫_ℝ
            = ⟪x + y, T (x + y)⟫_ℝ - ⟪x - y, T (x - y)⟫_ℝ := hpol
          _ ≤ ‖x + y‖ ^ 2 - 0 := sub_le_sub (hT_quad (x + y)).2 (hT_quad (x - y)).1
          _ ≤ (‖x‖ + ‖y‖) ^ 2 := by
              rw [sub_zero]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
          _ = 4 * ‖y‖ ^ 2 := by rw [hx_norm]; ring
      have hlhs : 4 * ⟪x, T y⟫_ℝ = (4 * ‖y‖) * ‖T y‖ := by
        simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hTy_pos.ne']
      rw [hlhs, sq, ← mul_assoc] at hle4
      exact le_of_mul_le_mul_left hle4 (by positivity)
  have hTB_comm : Commute T B := (Commute.one_left B).sub_left (hcomm.smul_left M⁻¹)
  have h1T_nonneg : 0 ≤ ⟪v, (1 - T) (B v)⟫_ℝ := by
    have hlim : Tendsto (fun n : ℕ ↦ ⟪v, (1 - T) (B v)⟫_ℝ +
        2 * ⟪v, Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) (B v)⟫_ℝ)
        atTop (𝓝 ⟪v, (1 - T) (B v)⟫_ℝ) := by
      have hrem : Tendsto (fun n : ℕ ↦
          ⟪v, Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) (B v)⟫_ℝ)
          atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero
          (g := fun n ↦ ‖v‖ * ((sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n).eval 1 * ‖B v‖))
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
        · calc ‖⟪v, Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) (B v)⟫_ℝ‖
              ≤ ‖v‖ * ‖Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) (B v)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖v‖ * (‖Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n)‖ *
                ‖B v‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
            _ ≤ ‖v‖ * ((sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n).eval 1 * ‖B v‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (opNorm_aeval_le_eval_one hT_norm _ (sqrtSeriesPoly_sub_coeff_nonneg n))
                  (norm_nonneg _)) (norm_nonneg v)
        · simpa using (tendsto_const_nhds (x := ‖v‖)).mul
            (tendsto_sqrtSeriesPoly_sub_eval_one.mul (tendsto_const_nhds (x := ‖B v‖)))
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hrem)
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hpoly : (1 - Polynomial.X : Polynomial ℝ) =
        (1 - sqrtSeriesPoly n) ^ 2 - 2 * (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) := by
      have h2 : (2 : Polynomial ℝ) * sqrtSeriesPoly (n + 1) =
          Polynomial.X + sqrtSeriesPoly n ^ 2 := by
        rw [sqrtSeriesPoly, Algebra.smul_def, ← mul_assoc,
          show (2 : Polynomial ℝ) = algebraMap ℝ (Polynomial ℝ) 2 from rfl,
          ← RingHom.map_mul]
        norm_num
      calc (1 - Polynomial.X : Polynomial ℝ)
          = (1 - sqrtSeriesPoly n) ^ 2 -
              ((Polynomial.X + sqrtSeriesPoly n ^ 2) - 2 * sqrtSeriesPoly n) := by ring
        _ = (1 - sqrtSeriesPoly n) ^ 2 -
              (2 * sqrtSeriesPoly (n + 1) - 2 * sqrtSeriesPoly n) := by rw [← h2]
        _ = (1 - sqrtSeriesPoly n) ^ 2 - 2 * (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) := by
            ring
    have haeval_eq : (1 - T : E →L[ℝ] E) =
        Polynomial.aeval T (1 - sqrtSeriesPoly n) ^ 2 -
          2 * Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) := by
      have h := congrArg (Polynomial.aeval T) hpoly
      simpa only [map_sub, map_one, Polynomial.aeval_X, map_pow, map_mul, map_ofNat] using h
    let S : E →L[ℝ] E := Polynomial.aeval T (1 - sqrtSeriesPoly n)
    have hS_sym : S.IsSymmetric := isSymmetric_aeval hT_sym _
    have hSB_apply : S (B v) = B (S v) := by
      have haeval_comm : ∀ Q : Polynomial ℝ,
          Polynomial.aeval T Q (B v) = B (Polynomial.aeval T Q v) := by
        intro Q
        refine Polynomial.induction_on' Q (fun p q hp hq ↦ ?_) (fun k a ↦ ?_)
        · rw [map_add]
          change Polynomial.aeval T p (B v) + Polynomial.aeval T q (B v) =
            B (Polynomial.aeval T p v + Polynomial.aeval T q v)
          rw [hp, hq, map_add]
        · rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
          change (a • (T ^ k)) (B v) = B ((a • (T ^ k)) v)
          rw [smul_apply, smul_apply, map_smul]
          congr 1
          exact DFunLike.congr_fun (hTB_comm.pow_left k).eq v
      exact haeval_comm (1 - sqrtSeriesPoly n)
    have hS2_nonneg : 0 ≤ ⟪v, (S ^ 2) (B v)⟫_ℝ := by
      have hmul : (S ^ 2) (B v) = S (S (B v)) := rfl
      have hsym : ⟪v, S (S (B v))⟫_ℝ = ⟪S v, S (B v)⟫_ℝ := (hS_sym v (S (B v))).symm
      rw [hmul, hsym, hSB_apply]
      exact hB_pos (S v)
    have hsplit : ⟪v, (1 - T) (B v)⟫_ℝ =
        ⟪v, (S ^ 2) (B v)⟫_ℝ -
          2 * ⟪v, Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) (B v)⟫_ℝ := by
      rw [haeval_eq]
      change ⟪v, (S ^ 2) (B v) -
          (2 : ℕ) • Polynomial.aeval T (sqrtSeriesPoly (n + 1) - sqrtSeriesPoly n) (B v)⟫_ℝ = _
      rw [two_smul, inner_sub_right, inner_add_right]
      ring
    linarith
  have h1T_eq : (1 - T : E →L[ℝ] E) = M⁻¹ • A := by
    ext w
    simp [T]
  rw [h1T_eq, smul_apply, real_inner_smul_right] at h1T_nonneg
  have hres := mul_le_mul_of_nonneg_left h1T_nonneg hM.le
  rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hres
  exact hres

/-- **Lower bound for commuting positive operators**: on a real Hilbert space `E`, if `K` is
self-adjoint, `Commute K H`, `κ * ‖w‖ ^ 2 ≤ ⟪w, K w⟫_ℝ` (`0 ≤ κ`), and
`m * ‖w‖ ^ 2 ≤ ⟪w, H w⟫_ℝ` (`0 ≤ m`), then `κ * m * ‖v‖ ^ 2 ≤ ⟪v, K (H v)⟫_ℝ` for all `v : E`. -/
theorem mul_norm_sq_le_inner_comp_of_commute {K H : E →L[ℝ] E} {κ m : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    (hK_sa : IsSelfAdjoint K) (hcomm : Commute K H)
    (hK_low : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪w, K w⟫_ℝ)
    (hH_low : ∀ w, m * ‖w‖ ^ 2 ≤ ⟪w, H w⟫_ℝ) (v : E) :
    κ * m * ‖v‖ ^ 2 ≤ ⟪v, K (H v)⟫_ℝ := by
  let A : E →L[ℝ] E := K - κ • 1
  let B : E →L[ℝ] E := H - m • 1
  have hK_sym : K.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hK_sa
  have hA_sa : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y ↦ by
    change ⟪K x - κ • x, y⟫_ℝ = ⟪x, K y - κ • y⟫_ℝ
    have hKxy : ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ := hK_sym x y
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hKxy]
  have hAB_comm : Commute A B :=
    (hcomm.sub_right (Commute.one_right K |>.smul_right m)).sub_left
      ((Commute.one_left H |>.smul_left κ).sub_right
        ((Commute.one_left (1 : E →L[ℝ] E)).smul_left κ |>.smul_right m))
  have hA_pos : ∀ w, 0 ≤ ⟪w, A w⟫_ℝ := fun w ↦ by
    simp only [A, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg]
    exact hK_low w
  have hB_pos : ∀ w, 0 ≤ ⟪w, B w⟫_ℝ := fun w ↦ by
    simp only [B, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg]
    exact hH_low w
  have hAB_pos := inner_comp_nonneg_of_commute hA_sa hAB_comm hA_pos hB_pos v
  have hexpand : ⟪v, A (B v)⟫_ℝ =
      (⟪v, K (H v)⟫_ℝ - κ * m * ‖v‖ ^ 2) -
        m * (⟪v, K v⟫_ℝ - κ * ‖v‖ ^ 2) -
        κ * (⟪v, H v⟫_ℝ - m * ‖v‖ ^ 2) := by
    simp only [A, B, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hm_term : 0 ≤ m * (⟪v, K v⟫_ℝ - κ * ‖v‖ ^ 2) :=
    mul_nonneg hm (sub_nonneg.2 (hK_low v))
  have hκ_term : 0 ≤ κ * (⟪v, H v⟫_ℝ - m * ‖v‖ ^ 2) :=
    mul_nonneg hκ (sub_nonneg.2 (hH_low v))
  linarith

/-- For a `C^2` potential `V : E → ℝ` on a real Hilbert space, the Fréchet derivative
`fderiv ℝ (∇ V) x` of its gradient is self-adjoint. -/
theorem isSelfAdjoint_fderiv_gradient {V : E → ℝ} (hV : ContDiff ℝ 2 V) (x : E) :
    IsSelfAdjoint (fderiv ℝ (∇ V) x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  have hsym := (hV.contDiffAt (x := x)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) u v
  let L : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ V) x
  have hgrad_eq : ∇ V = fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V y) := rfl
  have hfd_grad : HasFDerivAt (∇ V)
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp L)
      x := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasFDerivAt.comp x
      ((hV.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt
  have hev (w₁ w₂ : E) : ⟪fderiv ℝ (∇ V) x w₁, w₂⟫_ℝ = L w₁ w₂ := by
    rw [hfd_grad.fderiv]
    simp [L]
  have h1 : ⟪(fderiv ℝ (∇ V) x : E →ₗ[ℝ] E) u, v⟫_ℝ = L u v := hev u v
  have h2 : ⟪(fderiv ℝ (∇ V) x : E →ₗ[ℝ] E) v, u⟫_ℝ = L v u := hev v u
  rw [h1, hsym, ← h2, real_inner_comm]

/-- **Commuting SPD gain-Hessian contraction**: on a convex set `S`, if `K z` is self-adjoint and
commutes with `H z := fderiv ℝ (∇ V) z` (`Commute (K z) (H z)`) with
`κ * ‖v‖ ^ 2 ≤ ⟪v, K z v⟫_ℝ` (`0 ≤ κ`) and `m * ‖v‖ ^ 2 ≤ ⟪v, H z v⟫_ℝ` (`0 ≤ m`), then
`f x = u x - K x (∇ V x)` is contracting on `S` with rate `κ * m - L - B * G`. -/
theorem contraction_of_commuting_gain_hessian {S : Set E} (hS : Convex ℝ S)
    {u : E → E} {V : E → ℝ} {K : E → (E →L[ℝ] E)} {L κ m B G : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    (hu : ∀ z ∈ S, DifferentiableAt ℝ u z)
    (hu_bound : ∀ z ∈ S, ∀ v, ⟪v, fderiv ℝ u z v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hgV : ∀ z ∈ S, DifferentiableAt ℝ (∇ V) z)
    (hK_sa : ∀ z ∈ S, IsSelfAdjoint (K z))
    (hcomm : ∀ z ∈ S, Commute (K z) (fderiv ℝ (∇ V) z))
    (hK_low : ∀ z ∈ S, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, K z v⟫_ℝ)
    (hH_low : ∀ z ∈ S, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ V) z v⟫_ℝ)
    (hK : ∀ z ∈ S, DifferentiableAt ℝ K z)
    (hK_bound : ∀ z ∈ S, ‖fderiv ℝ K z‖ ≤ B)
    (hgV_bound : ∀ z ∈ S, ‖∇ V z‖ ≤ G) :
    ∀ x ∈ S, ∀ y ∈ S,
      ⟪x - y, (u x - K x (∇ V x)) - (u y - K y (∇ V y))⟫_ℝ ≤
        -(κ * m - L - B * G) * ‖x - y‖ ^ 2 :=
  contraction_of_gain_hessian hS hu hu_bound hgV
    (fun z hz v ↦ mul_norm_sq_le_inner_comp_of_commute hκ hm (hK_sa z hz)
      (hcomm z hz) (hK_low z hz) (hH_low z hz) v)
    hK hK_bound hgV_bound

end CommutingOperators

end Papers.arxiv_2607_14272

end
