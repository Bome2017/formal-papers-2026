module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.Endpoint
public import Papers.arxiv_2610_10813.Separation
public import Papers.arxiv_2610_10813.Smoothness

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Strictly Singular Rank-2 Witness (`arXiv:2610.10813`)

Explicit rank-2 sub-Riemannian Liu-Sussmann-type witness on `EuclideanSpace ℝ (Fin 3)` verifying
joint satisfiability of the standing hypotheses (smoothness, linear independence, Hörmander
bracket-generating condition, controlled unit-speed curve, strictly singular abnormal lift,
Goh condition, and strong generalized Legendre condition with constant `c = 2`) and instantiating
`theoremA_regularity`, `theoremB_separation`, and `theoremC_minimality`, using standard Lean
axioms.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

public section

/-! ### 1. Witness frame, control, curve, covector, and adjoint lift -/

/-- Rank-2 frame on `ℝ³`: `X₀(x) = (0, exp(x₀), x₀²)` and `X₁(x) = (1, 0, 0)`. -/
def witnessFrame :
    Fin 2 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  fun i ↦ if i = 0 then fun x ↦ WithLp.toLp 2 ![0, Real.exp (x 0), (x 0) ^ 2]
    else fun _ ↦ WithLp.toLp 2 ![1, 0, 0]

lemma witnessFrame_def : witnessFrame = fun i : Fin 2 ↦
    if i = 0 then fun x : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![0, Real.exp (x 0), (x 0) ^ 2]
      else fun _ ↦ WithLp.toLp 2 ![1, 0, 0] := by rfl

@[simp] lemma witnessFrame_zero (x : EuclideanSpace ℝ (Fin 3)) :
    witnessFrame 0 x = WithLp.toLp 2 ![0, Real.exp (x 0), (x 0) ^ 2] := by rfl

@[simp] lemma witnessFrame_one (x : EuclideanSpace ℝ (Fin 3)) :
    witnessFrame 1 x = WithLp.toLp 2 ![1, 0, 0] := by rfl

/-- Constant unit-speed control `u(t) = e₁ = (1, 0) ∈ ℝ²`. -/
def witnessControl : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e1Vec 2

lemma witnessControl_def : witnessControl = fun _ : ℝ ↦ e1Vec 2 := by rfl
@[simp] lemma witnessControl_apply (t : ℝ) : witnessControl t = e1Vec 2 := by rfl

/-- Straight-line abnormal trajectory `q(t) = (0, t, 0) ∈ ℝ³`. -/
def witnessCurve : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, t, 0]

lemma witnessCurve_def : witnessCurve = fun t : ℝ ↦ WithLp.toLp 2 ![0, t, 0] := by rfl
@[simp] lemma witnessCurve_apply (t : ℝ) : witnessCurve t = WithLp.toLp 2 ![0, t, 0] := by rfl

/-- Constant covector `v ↦ v₂` annihilating `span{X₀, X₁}` along `witnessCurve`. -/
def witnessCovector : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj 2

lemma witnessCovector_def :
    witnessCovector = (EuclideanSpace.proj 2 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) := by rfl

@[simp] lemma witnessCovector_apply (v : EuclideanSpace ℝ (Fin 3)) : witnessCovector v = v 2 := by
  rfl

/-- Adjoint lift `λ(t) = (q(t), witnessCovector) ∈ T*ℝ³`. -/
def witnessLift :
    ℝ → TauCeti.CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  fun t ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (witnessCurve t) witnessCovector

lemma witnessLift_def : witnessLift = fun t ↦
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (witnessCurve t) witnessCovector := by rfl

@[simp] lemma witnessLift_apply (t : ℝ) : witnessLift t =
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (witnessCurve t) witnessCovector := by rfl

/-! ### 2. Smoothness, linear independence, controlled curve, and unit speed -/

private lemma contMDiff_tangent_of_contDiff
    (V : (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
    (hV : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (V x : EuclideanSpace ℝ (Fin 3)))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% V) := by
  have hpair : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x, (V x : EuclideanSpace ℝ (Fin 3)))) :=
    contMDiff_id.prodMk hV.contMDiff
  rw [chartedSpaceSelf_prod] at hpair
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (n := ∞)).comp hpair

/-- Both vector fields in `witnessFrame` are `C^∞`. -/
theorem contMDiff_witnessFrame : ∀ i : Fin 2, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% (witnessFrame i)) := fun i ↦ by
  fin_cases i
  · have hpi : ContDiff ℝ ∞ (fun t : ℝ ↦ (![0, Real.exp t, t ^ 2] : Fin 3 → ℝ)) :=
      contDiff_pi.mpr fun j ↦ by
        fin_cases j <;> [exact contDiff_const; exact Real.contDiff_exp; exact contDiff_id.pow 2]
    exact contMDiff_tangent_of_contDiff (witnessFrame 0)
      (((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi).comp
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)
  · exact contMDiff_tangent_of_contDiff (witnessFrame 1) contDiff_const

/-- `witnessFrame 0 x` and `witnessFrame 1 x` are everywhere linearly independent. -/
theorem linearIndependent_witnessFrame (x : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ witnessFrame i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc' : (c 0 • !₂[0, Real.exp (x 0), (x 0) ^ 2] + c 1 • !₂[1, 0, 0] :
      EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [Fin.sum_univ_two, witnessFrame_zero, witnessFrame_one] at hc
    exact hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc'
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hc0 : c 0 = 0 := by
    rw [mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Real.exp_ne_zero _)
  intro i; fin_cases i <;> [exact hc0; simpa using h0]

private lemma hasDerivAt_witnessCurve (τ : ℝ) :
    HasDerivAt witnessCurve (WithLp.toLp 2 ![0, 1, 0]) τ := by
  have hpi : HasDerivAt (fun t : ℝ ↦ (![0, t, 0] : Fin 3 → ℝ)) ![0, 1, 0] τ :=
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> [simpa using hasDerivAt_const τ (0 : ℝ);
        simpa using hasDerivAt_id' τ; simpa using hasDerivAt_const τ (0 : ℝ)]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    τ hpi

private lemma controlField_witness_eq (τ : ℝ) :
    controlField witnessFrame (witnessControl τ) = witnessFrame 0 := by
  ext x; rw [witnessControl_apply, e1Vec_def]
  simp only [Nat.ofNat_pos, ↓reduceDIte]; exact controlField_single witnessFrame 0 x

private lemma witnessFrame_zero_witnessCurve (τ : ℝ) : witnessFrame 0 (witnessCurve τ) =
    (WithLp.toLp 2 ![0, 1, 0] :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessCurve τ)) := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;> simp [witnessFrame_zero, witnessCurve_apply]

/-- `witnessCurve` is controlled by `witnessControl` from `0` on `[0, 1]`. -/
theorem isControlledCurve_witness : IsControlledCurve witnessFrame
    (0 : EuclideanSpace ℝ (Fin 3)) witnessControl 0 1 witnessCurve := by
  rw [isControlledCurve_iff]
  have hcont : Continuous witnessCurve :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_witnessCurve τ).continuousAt
  refine ⟨zero_le_one, memLp_const _, ?_, hcont.continuousOn, ?_⟩
  · ext i; fin_cases i <;> simp [witnessCurve_apply]
  · intro f hf s _
    have hf_cd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf
    let g : ℝ → ℝ := fun τ ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f (witnessCurve τ)
      (controlField witnessFrame (witnessControl τ) (witnessCurve τ))
    have hg_eq : g = fun τ ↦ fderiv ℝ f (witnessCurve τ) (WithLp.toLp 2 ![0, 1, 0]) := by
      ext τ; dsimp only [g]
      rw [TauCeti.mvfderiv_eq_fderiv_apply, controlField_witness_eq τ,
        witnessFrame_zero_witnessCurve τ]
    have hg_cont : Continuous g := by
      rw [hg_eq]
      exact ((hf_cd.continuous_fderiv (by simp)).comp hcont).clm_apply continuous_const
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) s, HasDerivAt (fun t ↦ f (witnessCurve t)) (g τ) τ := by
      intro τ _; rw [congrFun hg_eq τ]
      exact (hf_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ
        (hasDerivAt_witnessCurve τ)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable 0 s)
    have hq0 : witnessCurve 0 = (0 : EuclideanSpace ℝ (Fin 3)) := by
      ext i; fin_cases i <;> simp [witnessCurve_apply]
    change ∫ τ in (0 : ℝ)..s, g τ = f (witnessCurve s) - f (witnessCurve 0) at hint
    rw [hq0] at hint; linarith

/-- `witnessControl` has unit speed on `[0, 1]`. -/
theorem isUnitSpeedOn_witness : IsUnitSpeedOn witnessControl 0 1 := by
  rw [isUnitSpeedOn_iff]; exact Filter.Eventually.of_forall fun _ ↦ norm_e1Vec (by norm_num)

/-! ### 3. Explicit Lie brackets and Hörmander condition -/

private lemma mlieBracket_const_e0_left (g h : ℝ → ℝ) {g' h' : ℝ}
    {W : (y : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y}
    (hW : ∀ y, W y = WithLp.toLp 2 ![0, g (y 0), h (y 0)]) (x : EuclideanSpace ℝ (Fin 3))
    (hg : HasDerivAt g g' (x 0)) (hh : HasDerivAt h h' (x 0)) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1) W x =
      WithLp.toLp 2 ![0, g', h'] := by
  let X1 : (y : EuclideanSpace ℝ (Fin 3)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
  have h1 : witnessFrame 1 = X1 := funext witnessFrame_one
  rw [h1, VectorField.mlieBracket_const_left_model_space]
  have hW' : (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun y ↦ WithLp.toLp 2 ![0, g (y 0), h (y 0)] := funext hW
  change fderiv ℝ (W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x
    (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![0, g', h']
  have hpi : HasDerivAt (fun t : ℝ ↦ (![0, g t, h t] : Fin 3 → ℝ)) ![0, g', h'] (x 0) :=
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i <;> [simpa using hasDerivAt_const (x 0) (0 : ℝ); simpa using hg; simpa using hh]
  have hφ := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt (x 0) hpi
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![0, g (y 0), h (y 0)])
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![0, g', h'])).comp L)
      x := hφ.hasFDerivAt.comp x L.hasFDerivAt
  rw [hW', hcomp.fderiv]; simp [L]

/-- Explicit Lie bracket `[X₁, X₀](x) = (0, exp(x₀), 2 x₀)`. -/
theorem mlieBracket_witness_1_0 (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1) (witnessFrame 0) x =
      WithLp.toLp 2 ![0, Real.exp (x 0), 2 * x 0] :=
  mlieBracket_const_e0_left Real.exp (fun t ↦ t ^ 2) witnessFrame_zero x
    (Real.hasDerivAt_exp (x 0)) (by simpa using hasDerivAt_pow 2 (x 0))

/-- Explicit Lie bracket `[X₀, X₁](x) = (0, -exp(x₀), -2 x₀)`. -/
theorem mlieBracket_witness_0_1 (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 0) (witnessFrame 1) x =
      WithLp.toLp 2 ![0, -Real.exp (x 0), -(2 * x 0)] := by
  rw [VectorField.mlieBracket_swap_apply, mlieBracket_witness_1_0]
  change -(!₂[0, Real.exp (x 0), 2 * x 0] : EuclideanSpace ℝ (Fin 3)) =
    !₂[0, -Real.exp (x 0), -(2 * x 0)]
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- Explicit Lie bracket `[X₁, [X₁, X₀]](x) = (0, exp(x₀), 2)`. -/
theorem mlieBracket_witness_1_1_0 (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1)
      (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1) (witnessFrame 0))
      x = WithLp.toLp 2 ![0, Real.exp (x 0), 2] :=
  mlieBracket_const_e0_left Real.exp (fun t ↦ 2 * t) mlieBracket_witness_1_0 x
    (Real.hasDerivAt_exp (x 0)) (by simpa using (hasDerivAt_id' (x 0)).const_mul (2 : ℝ))

/-- Explicit Lie bracket `[X₁, [X₁, [X₁, X₀]]](x) = (0, exp(x₀), 0)`. -/
theorem mlieBracket_witness_1_1_1_0 (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1)
      (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1)
        (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (witnessFrame 1) (witnessFrame 0))) x =
      WithLp.toLp 2 ![0, Real.exp (x 0), 0] :=
  mlieBracket_const_e0_left Real.exp (fun _ ↦ (2 : ℝ)) mlieBracket_witness_1_1_0 x
    (Real.hasDerivAt_exp (x 0)) (hasDerivAt_const (x 0) (2 : ℝ))

/-- Explicit Lie bracket `[[X₀, X₁], X₁](x) = (0, exp(x₀), 2)`. -/
theorem mlieBracket_witness_0_1_1 (x : EuclideanSpace ℝ (Fin 3)) :
    VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 0) (witnessFrame 1))
      (witnessFrame 1) x = WithLp.toLp 2 ![0, Real.exp (x 0), 2] := by
  have hswap : VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 0)
      (witnessFrame 1) = -VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (witnessFrame 1) (witnessFrame 0) :=
    funext fun y ↦ VectorField.mlieBracket_swap_apply
  rw [VectorField.mlieBracket_swap_apply, hswap, VectorField.mlieBracket_neg_right, neg_neg]
  exact mlieBracket_witness_1_1_0 x

/-- `witnessFrame` satisfies the Hörmander bracket-generating condition everywhere on `ℝ³`. -/
theorem satisfiesHormander_witness : SatisfiesHormander witnessFrame := by
  rw [satisfiesHormander_iff]; intro p; rw [eq_top_iff]; intro v _
  let V₁ := VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (witnessFrame 1) (witnessFrame 0)
  let V₂ := VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1) V₁
  let V₃ := VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessFrame 1) V₂
  have h0 : witnessFrame 0 ∈ iteratedLieSet witnessFrame 0 := by
    rw [iteratedLieSet_zero]; exact ⟨0, rfl⟩
  have h1 : witnessFrame 1 ∈ iteratedLieSet witnessFrame 0 := by
    rw [iteratedLieSet_zero]; exact ⟨1, rfl⟩
  have hV₁ : V₁ ∈ iteratedLieSet witnessFrame 1 := by
    rw [iteratedLieSet_succ]; exact Or.inr ⟨1, witnessFrame 0, h0, rfl⟩
  have hV₂ : V₂ ∈ iteratedLieSet witnessFrame 2 := by
    rw [iteratedLieSet_succ]; exact Or.inr ⟨1, V₁, hV₁, rfl⟩
  have hV₃ : V₃ ∈ iteratedLieSet witnessFrame 3 := by
    rw [iteratedLieSet_succ]; exact Or.inr ⟨1, V₂, hV₂, rfl⟩
  let S := Submodule.span ℝ {w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p |
    ∃ k, ∃ V ∈ iteratedLieSet witnessFrame k, V p = w}
  have hm₁ : (WithLp.toLp 2 ![1, 0, 0] : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) ∈ S :=
    Submodule.subset_span ⟨0, witnessFrame 1, h1, witnessFrame_one p⟩
  have hm₂ : V₂ p ∈ S := Submodule.subset_span ⟨2, V₂, hV₂, rfl⟩
  have hm₃ : V₃ p ∈ S := Submodule.subset_span ⟨3, V₃, hV₃, rfl⟩
  have he₁ : (WithLp.toLp 2 ![0, 1, 0] : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) ∈ S := by
    have hsm := Submodule.smul_mem S (Real.exp (p 0))⁻¹ hm₃
    have heq : (Real.exp (p 0))⁻¹ • V₃ p =
        (WithLp.toLp 2 ![0, 1, 0] : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) := by
      change (Real.exp (p 0))⁻¹ • (V₃ p : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 1, 0]
      dsimp only [V₃]; rw [mlieBracket_witness_1_1_1_0 p]
      change (Real.exp (p 0))⁻¹ • (!₂[0, Real.exp (p 0), 0] : EuclideanSpace ℝ (Fin 3)) =
        !₂[0, 1, 0]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    rwa [heq] at hsm
  have he₂ : (WithLp.toLp 2 ![0, 0, 1] : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) ∈ S := by
    have hsm := Submodule.smul_mem S (1 / 2 : ℝ) (Submodule.sub_mem S hm₂ hm₃)
    have heq : (1 / 2 : ℝ) • (V₂ p - V₃ p) =
        (WithLp.toLp 2 ![0, 0, 1] : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) := by
      change (1 / 2 : ℝ) • ((V₂ p : EuclideanSpace ℝ (Fin 3)) - V₃ p) = WithLp.toLp 2 ![0, 0, 1]
      dsimp only [V₂, V₃]; rw [mlieBracket_witness_1_1_0 p, mlieBracket_witness_1_1_1_0 p]
      change (1 / 2 : ℝ) • ((!₂[0, Real.exp (p 0), 2] : EuclideanSpace ℝ (Fin 3)) -
        !₂[0, Real.exp (p 0), 0]) = !₂[0, 0, 1]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    rwa [heq] at hsm
  let v' : EuclideanSpace ℝ (Fin 3) := v
  have hv_eq : v = v' 0 • (WithLp.toLp 2 ![1, 0, 0] :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) +
      v' 1 • (WithLp.toLp 2 ![0, 1, 0] : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) +
      v' 2 • (WithLp.toLp 2 ![0, 0, 1] : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p) := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [v']
  rw [hv_eq]
  exact Submodule.add_mem S (Submodule.add_mem S (Submodule.smul_mem S _ hm₁)
    (Submodule.smul_mem S _ he₁)) (Submodule.smul_mem S _ he₂)

/-! ### 4. Adjoint lift, abnormality, strict singularity, Goh, and strong Legendre -/

private lemma witnessLift_snd_apply (t : ℝ)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessCurve t)) :
    (witnessLift t).2 v = witnessCovector v := by rfl

private lemma continuous_witnessLift : Continuous witnessLift := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(hasDerivAt_witnessCurve t₀).continuousAt, ?_⟩
  have hconst : (fun t ↦ (trivializationAt (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ)
      (witnessLift t₀).proj (witnessLift t)).2) = fun _ ↦ witnessCovector := by
    ext t v
    simp only [witnessLift_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
    change witnessCovector ((trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (witnessCurve t₀)).symmL ℝ
      (witnessCurve t) v) = witnessCovector v
    rw [TangentBundle.symmL_model_space]; rfl
  rw [hconst]; exact continuousAt_const

/-- `witnessLift` is an adjoint lift along `(witnessCurve, witnessControl)` on `[0, 1]`. -/
theorem isAdjointLift_witness :
    IsAdjointLift witnessFrame witnessCurve witnessControl 0 1 witnessLift := by
  rw [isAdjointLift_def]
  refine ⟨zero_le_one, memLp_const _, fun _ _ ↦ rfl, continuous_witnessLift.continuousOn,
    fun Y hY t _ ↦ ?_⟩
  have hY_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (Y x : EuclideanSpace ℝ (Fin 3))) := contMDiff_iff_contDiff.mp
    ((contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (n := ∞)).comp hY)
  have hf_X0 : ∀ τ : ℝ, witnessCovector (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (witnessFrame 0 x : EuclideanSpace ℝ (Fin 3))) (witnessCurve τ)
      (Y (witnessCurve τ))) = 0 := fun τ ↦ by
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hcomp_eq : (⇑witnessCovector ∘ fun x : EuclideanSpace ℝ (Fin 3) ↦
        (witnessFrame 0 x : EuclideanSpace ℝ (Fin 3))) = fun x ↦ (p0 x) ^ 2 := by
      ext x; simp [p0, witnessCovector_apply, witnessFrame_zero]
    have hdiff0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (witnessFrame 0 x : EuclideanSpace ℝ (Fin 3))) (witnessCurve τ) :=
      (contMDiff_iff_contDiff.mp ((contMDiff_snd_tangentBundle_modelSpace _
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).comp (contMDiff_witnessFrame 0))).differentiable
        (by simp) _
    have hfd_eq := (witnessCovector.hasFDerivAt.comp (witnessCurve τ) hdiff0.hasFDerivAt).fderiv
    have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ (p0 x) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (witnessCurve τ) := by
      simpa [p0, witnessCurve_apply] using (p0.hasFDerivAt (x := witnessCurve τ)).pow 2
    let v : EuclideanSpace ℝ (Fin 3) := Y (witnessCurve τ)
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L v) hfd_eq
    rw [hcomp_eq, hsq.fderiv, zero_apply] at hval; exact hval.symm
  let g : ℝ → ℝ := fun τ ↦ witnessCovector (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
    (Y x : EuclideanSpace ℝ (Fin 3))) (witnessCurve τ) (WithLp.toLp 2 ![0, 1, 0]))
  have hg_eq : ∀ τ : ℝ, (witnessLift τ).2 (VectorField.mlieBracket
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (controlField witnessFrame (witnessControl τ)) Y
      (witnessCurve τ)) = g τ := fun τ ↦ by
    rw [controlField_witness_eq τ, witnessLift_snd_apply, VectorField.mlieBracket_eq_lieBracket]
    change witnessCovector (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (Y x : EuclideanSpace ℝ (Fin 3))) (witnessCurve τ) (witnessFrame 0 (witnessCurve τ)) -
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (witnessFrame 0 x : EuclideanSpace ℝ (Fin 3))) (witnessCurve τ)
        (Y (witnessCurve τ))) = g τ
    rw [map_sub, witnessFrame_zero_witnessCurve τ, hf_X0 τ, sub_zero]
  have hg_cont : Continuous g := witnessCovector.continuous.comp
    (((hY_cd.continuous_fderiv (by simp)).comp (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_witnessCurve s).continuousAt)).clm_apply continuous_const)
  have hfun : (fun s ↦ (witnessLift s).2 (Y (witnessCurve s))) =
      fun s ↦ witnessCovector (Y (witnessCurve s)) := funext fun s ↦ witnessLift_snd_apply s _
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ (witnessLift s).2 (Y (witnessCurve s))) (g τ) τ := fun τ _ ↦ by
    rw [hfun]; exact (witnessCovector.hasFDerivAt.comp (witnessCurve τ)
      (hY_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ
      (hasDerivAt_witnessCurve τ)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hg_cont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_congr fun τ _ ↦ hg_eq τ, hint]; ring

/-- `witnessLift` is a nonzero abnormal lift along `(witnessCurve, witnessControl)`. -/
theorem isAbnormalLift_witness :
    IsAbnormalLift witnessFrame witnessCurve witnessControl witnessLift := by
  rw [isAbnormalLift_def]
  refine ⟨isAdjointLift_witness, fun t _ h0 ↦ ?_, fun t _ i ↦ ?_⟩
  · have h1 : (witnessLift t).2 (!₂[0, 0, 1] :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (witnessLift t).proj) = 0 := by
      rw [h0]; rfl
    change witnessCovector !₂[0, 0, 1] = 0 at h1; simp at h1
  · rw [witnessLift_snd_apply]
    fin_cases i <;> simp [witnessFrame_zero, witnessFrame_one, witnessCurve_apply]

/-- `witnessControl` is strictly singular along `witnessCurve`. -/
theorem isStrictlySingularControl_witness :
    IsStrictlySingularControl witnessFrame witnessCurve witnessControl := by
  rw [isStrictlySingularControl_iff, isSingularControl_iff]
  refine ⟨⟨witnessLift, isAbnormalLift_witness⟩, fun lam' lam₀ hpm ↦ ?_⟩
  rw [isPontryaginMultiplier_iff] at hpm; rcases hpm with ⟨hlam', hae⟩
  rcases (isAdjointLift_def _ _ _ _ _ _).mp hlam' with ⟨_, _, hproj, hcont, heq⟩
  have hae1 : (fun τ ↦ (lam' τ).2 (witnessFrame 1 (witnessCurve τ))) =ᵐ[volume.restrict
      (Icc 0 1)] 0 := by
    filter_upwards [hae] with τ hτ
    have hc1 : witnessControl τ 1 = 0 := by
      simp [witnessControl_apply, e1Vec_def, EuclideanSpace.single]
    have h1 := hτ 1; rw [hc1, mul_zero, add_zero] at h1; exact h1
  have hphi : ContinuousOn (fun τ ↦ (lam' τ).2 (witnessFrame 1 (lam' τ).proj)) (Icc 0 1) := by
    intro τ hτ
    have hZ_c : ContinuousWithinAt
        (fun s ↦ (T% (witnessFrame 1)) (lam' s).proj) (Icc 0 1) τ :=
      ((contMDiff_witnessFrame 1).continuous.comp (FiberBundle.continuous_proj
        (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) _)).continuousAt.continuousWithinAt.comp
        (hcont τ hτ) (mapsTo_univ _ _)
    exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd
      (EuclideanSpace ℝ (Fin 3)) ℝ).continuous).continuousAt.comp_continuousWithinAt
      ((hcont τ hτ).clm_bundle_apply
        (E₂ := Bundle.Trivial (EuclideanSpace ℝ (Fin 3)) ℝ) hZ_c)
  have hY1_zero : ∀ t ∈ Icc (0 : ℝ) 1, (lam' t).2 (witnessFrame 1 (witnessCurve t)) = 0 :=
    Measure.eqOn_of_ae_eq hae1 (hphi.congr fun τ hτ ↦ by rw [← hproj τ hτ]) continuousOn_const
      (by rw [interior_Icc, closure_Ioo zero_ne_one])
  have heq1 := heq (witnessFrame 1) (contMDiff_witnessFrame 1) 1 ⟨zero_le_one, le_rfl⟩
  rw [hY1_zero 1 ⟨zero_le_one, le_rfl⟩, hY1_zero 0 ⟨le_rfl, zero_le_one⟩, zero_add] at heq1
  have hae0 : ∀ᵐ τ ∂volume, τ ∈ uIoc (0 : ℝ) 1 → (lam' τ).2 (VectorField.mlieBracket
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (controlField witnessFrame (witnessControl τ))
      (witnessFrame 1) (witnessCurve τ)) = lam₀ := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hae,
      ae_restrict_mem measurableSet_Ioc] with τ hτ hτ_mem
    have h0 := hτ 0
    have hc0 : witnessControl τ 0 = 1 := by
      simp [witnessControl_apply, e1Vec_def, EuclideanSpace.single]
    rw [hc0, mul_one] at h0
    have hbr : VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (controlField witnessFrame (witnessControl τ)) (witnessFrame 1) (witnessCurve τ) =
        -(witnessFrame 0 (witnessCurve τ)) := by
      rw [controlField_witness_eq τ, mlieBracket_witness_0_1, witnessFrame_zero_witnessCurve τ]
      change (!₂[0, -Real.exp (witnessCurve τ 0), -(2 * witnessCurve τ 0)] :
        EuclideanSpace ℝ (Fin 3)) = -!₂[0, 1, 0]
      rw [witnessCurve_apply]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
    have hneg : (lam' τ).2 (-(witnessFrame 0 (witnessCurve τ))) =
        -((lam' τ).2 (witnessFrame 0 (witnessCurve τ))) := by
      have hp := hproj τ (Ioc_subset_Icc_self hτ_mem)
      rcases hlam : lam' τ with ⟨x, φ⟩; simp only [hlam] at hp ⊢; subst hp; exact map_neg φ _
    rw [hbr, hneg]; linarith
  rw [intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_const, sub_zero,
    one_smul] at heq1; exact heq1.symm

/-- `witnessLift` satisfies the Goh condition along `witnessCurve`. -/
theorem satisfiesGoh_witness : SatisfiesGoh witnessFrame witnessCurve witnessLift := by
  rw [satisfiesGoh_iff]; intro t _ i j; rw [witnessLift_snd_apply]
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [VectorField.mlieBracket_self]; exact map_zero _)
    | simp [mlieBracket_witness_0_1, mlieBracket_witness_1_0, witnessCurve_apply]

/-- `witnessLift` satisfies the strong generalized Legendre condition with constant `c = 2`. -/
theorem satisfiesStrongLegendre_witness :
    SatisfiesStrongLegendre witnessFrame witnessControl witnessLift 2 := by
  rw [satisfiesStrongLegendre_def]; refine ⟨by norm_num, fun t _ w hw ↦ ?_⟩
  have hw0 : w 0 = 0 := by
    have h := (inner_e1Vec_eq_zero_iff (by norm_num : 0 < 2) w).mp hw
    rwa [splitFirst_apply (by norm_num : 0 < 2)] at h
  have hnorm : ‖w‖ ^ 2 = (w 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hw0]; ring
  have hw_eq : w = w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [hw0, EuclideanSpace.single]
  have hu_eq : witnessControl t = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [witnessControl_apply, e1Vec_def]; simp
  have hleg : legendreFormAt witnessFrame (witnessLift t) (witnessControl t) w =
      2 * (w 1) ^ 2 := by
    rw [legendreFormAt_def, hu_eq]; nth_rw 1 [hw_eq]; nth_rw 2 [hw_eq]
    rw [bracketTrilinear_smul_mid contMDiff_witnessFrame,
      bracketTrilinear_smul_right contMDiff_witnessFrame, bracketTrilinear_def,
      show controlField witnessFrame (EuclideanSpace.single 0 (1 : ℝ)) = witnessFrame 0 from
        funext (controlField_single witnessFrame 0),
      show controlField witnessFrame (EuclideanSpace.single 1 (1 : ℝ)) = witnessFrame 1 from
        funext (controlField_single witnessFrame 1)]
    change (w 1) * ((w 1) * (witnessLift t).2 (VectorField.mlieBracket
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (VectorField.mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (witnessFrame 0) (witnessFrame 1)) (witnessFrame 1) (witnessCurve t))) = 2 * (w 1) ^ 2
    rw [witnessLift_snd_apply, mlieBracket_witness_0_1_1]; simp; ring
  rw [hnorm, hleg]

/-! ### 5. Joint hypotheses and Theorem A instantiation -/

/-- Joint satisfiability of all standing hypotheses on the strictly singular rank-2 witness. -/
theorem witness_joint_hypotheses :
    (∀ i : Fin 2, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).tangent ∞ (T% (witnessFrame i))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ (fun i : Fin 2 ↦ witnessFrame i x)) ∧
    SatisfiesHormander witnessFrame ∧ IsControlledCurve witnessFrame
      (0 : EuclideanSpace ℝ (Fin 3)) witnessControl 0 1 witnessCurve ∧
    IsUnitSpeedOn witnessControl 0 1 ∧
    IsAbnormalLift witnessFrame witnessCurve witnessControl witnessLift ∧
    IsStrictlySingularControl witnessFrame witnessCurve witnessControl ∧
    SatisfiesGoh witnessFrame witnessCurve witnessLift ∧
    SatisfiesStrongLegendre witnessFrame witnessControl witnessLift 2 :=
  ⟨contMDiff_witnessFrame, linearIndependent_witnessFrame, satisfiesHormander_witness,
    isControlledCurve_witness, isUnitSpeedOn_witness, isAbnormalLift_witness,
    isStrictlySingularControl_witness, satisfiesGoh_witness, satisfiesStrongLegendre_witness⟩

/-- Instantiation of `theoremA_regularity` on
`(witnessFrame, witnessControl, witnessCurve, witnessLift, 2)`. -/
theorem witness_theoremA :
    continuousControl witnessFrame witnessControl witnessLift 2 =ᵐ[volume.restrict (Icc 0 1)]
      witnessControl ∧
    ContDiffOn ℝ ∞ (continuousControl witnessFrame witnessControl witnessLift 2) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ‖continuousControl witnessFrame witnessControl witnessLift 2 t‖ = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, gohMap witnessFrame (witnessLift t)
      (continuousControl witnessFrame witnessControl witnessLift 2 t) = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖w‖ = 1 → gohMap witnessFrame (witnessLift t) w = 0 →
      (∀ y : EuclideanSpace ℝ (Fin 2), y ≠ 0 → ⟪y, w⟫_ℝ = 0 →
        0 < legendreFormAt witnessFrame (witnessLift t) w y) →
      w = continuousControl witnessFrame witnessControl witnessLift 2 t) ∧
    (∀ t₀ ∈ Icc (0 : ℝ) 1,
      ∃ V : Set (TauCeti.CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))),
      IsOpen V ∧ witnessLift t₀ ∈ V ∧
      ∃ W : TauCeti.CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) →
        EuclideanSpace ℝ (Fin 2),
        ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ W V ∧
        (∀ z ∈ V, ‖W z‖ = 1 ∧ (legendreMatrix witnessFrame z (W z)) *ᵥ (W z).ofLp = 0) ∧
        ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ),
          continuousControl witnessFrame witnessControl witnessLift 2 t = W (witnessLift t)) :=
  theoremA_regularity (le_refl 2) contMDiff_witnessFrame isControlledCurve_witness
    isUnitSpeedOn_witness isAdjointLift_witness satisfiesGoh_witness
    satisfiesStrongLegendre_witness

/-- Instantiation of `theoremB_separation` on
`(witnessFrame, witnessControl, witnessCurve, witnessLift, 2)`. -/
theorem witness_theoremB :
    ∃ A : AdaptedNormalization witnessFrame (0 : EuclideanSpace ℝ (Fin 3))
        witnessControl witnessCurve witnessLift 2,
      ∃ t_star ∈ Ioc (0 : ℝ) A.t₀, ∃ η > 0, ∃ C₄ > 0,
        ∀ t ∈ Ioc (0 : ℝ) t_star, ∀ v : ℝ → EuclideanSpace ℝ (Fin 2),
          IsAdmissibleVariation t v →
            η * hNormSq t (primitive v) - C₄ * ‖centeredEndpoint A t v‖ ^ 2 ≤
              A.chartCovector t (centeredEndpoint A t v) ∧
            η * hNormSq t (primitive v) ≤
              A.C_ell * ‖centeredEndpoint A t v‖ + C₄ * ‖centeredEndpoint A t v‖ ^ 2 :=
  theoremB_separation (le_refl 2) contMDiff_witnessFrame (linearIndependent_witnessFrame 0)
    isControlledCurve_witness isUnitSpeedOn_witness isAbnormalLift_witness
    satisfiesGoh_witness satisfiesStrongLegendre_witness

/-- Instantiation of `theoremC_minimality` on
`(witnessFrame, witnessControl, witnessCurve, witnessLift, 2)`. -/
theorem witness_theoremC :
    ∃ A : AdaptedNormalization witnessFrame (0 : EuclideanSpace ℝ (Fin 3))
        witnessControl witnessCurve witnessLift 2,
      ∃ t_star ∈ Ioc (0 : ℝ) A.t₀,
        (∀ t ∈ Ioc (0 : ℝ) t_star, ∀ v : ℝ → EuclideanSpace ℝ (Fin 2),
          IsAdmissibleVariation t v → centeredEndpoint A t v = 0 →
            v =ᵐ[volume.restrict (Icc 0 t)] 0) ∧
        (∀ t ∈ Ioc (0 : ℝ) t_star, ∀ (u_tilde : ℝ → EuclideanSpace ℝ (Fin 2))
          (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsControlledCurve witnessFrame (0 : EuclideanSpace ℝ (Fin 3)) u_tilde 0 t γ →
          γ t = witnessCurve t → controlLength t u_tilde ≤ t →
            controlLength t u_tilde = t ∧
            (∃ φ : ℝ → ℝ, MonotoneOn φ (Icc 0 t) ∧
              AbsolutelyContinuousOnInterval φ 0 t ∧
              SurjOn φ (Icc 0 t) (Icc 0 t) ∧ φ 0 = 0 ∧ φ t = t ∧
              ∀ τ ∈ Icc 0 t, γ τ = witnessCurve (φ τ)) ∧
            ((∃ c_spd : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u_tilde τ‖ = c_spd) →
              (∀ τ ∈ Icc 0 t, γ τ = witnessCurve τ) ∧
              u_tilde =ᵐ[volume.restrict (Icc 0 t)] witnessControl)) :=
  theoremC_minimality (le_refl 2) contMDiff_witnessFrame (linearIndependent_witnessFrame 0)
    isControlledCurve_witness isUnitSpeedOn_witness isAbnormalLift_witness
    satisfiesGoh_witness satisfiesStrongLegendre_witness

end
end Papers.arxiv_2610_10813
