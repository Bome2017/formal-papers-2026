module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.LiftedMarkovOperators

import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Lifted Matrix Multiplication Operators, Exponential Step Multiplier, and Normal Half-Step

Formalization of the Section 3 operator-valued multiplication operators `M_A` and `M_{L,R}` on
`LiftedL2 d π`, the exponential step multiplier `M_{t,φ}(θ) = M_{exp(θ T_{t,φ})}`, and the
normal half-step operator `E_t` satisfying `E_t† E_t = E_t E_t† = M_{t,φ}(θ)` from Oleksii
Kachaiev, *"A short operator proof of Hoeffding inequalities for Markov chains"*
(`arXiv:2609.23098v1`).

## Main declarations

* `liftedMulOp`, `liftedMulOp_ae_eq`, `liftedMulOp_mul`, `liftedMulOp_adjoint`,
  `isSelfAdjoint_liftedMulOp`: operator-valued multiplication `(M_A G)(x) = A(x) G(x)` on
  `LiftedL2 d π`.
* `twoSidedMulOp`, `twoSidedMulOp_ae_eq`, `twoSidedMulOp_mul`, `adjoint_twoSidedMulOp`:
  two-sided matrix multiplication `(M_{L,R} G)(x) = L(x) G(x) R(x)` on `LiftedL2 d π`.
* `stepExpMulOp`, `isSelfAdjoint_stepExpMulOp`, `stepExpMulOp_half_mul_self`: the exponential
  step multiplier `M_{t,φ}(θ) = M_{exp(θ T_{t,φ})}`, its self-adjointness, and half-angle
  square identity `M_{t,φ}(θ / 2)^2 = M_{t,φ}(θ)`.
* `halfStepMat`, `halfStepOp`, `halfStepOp_adjoint_mul_self`, `halfStepOp_mul_adjoint`: the
  half-step matrix exponential `B_{t,φ,θ}(x) = exp((θ e^{iφ} / 4) F_t(x))` and normal
  half-step operator `E_t` satisfying `E_t† E_t = M_{t,φ}(θ)` and `E_t E_t† = M_{t,φ}(θ)`.

## Source correspondence

* Section 3, Notation & Setup (`main.tex`, lines 641–646):
  `liftedMulOp`, `twoSidedMulOp`, `stepExpMulOp`, `isSelfAdjoint_stepExpMulOp`,
  `stepExpMulOp_half_mul_self`.
* Section 3, Operator-product bound proof (`\label{lem:matrix-op-bound}`,
  `main.tex`, lines 739–748):
  `halfStepMat`, `halfStepOp`, `halfStepOp_adjoint_mul_self`, `halfStepOp_mul_adjoint`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct Matrix.Norms.Elementwise

section LiftedMulOperators

/-- Local rational normed-algebra structure on complex continuous endomorphisms. -/
local instance instNormedAlgebraRatCLMMul (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
/-- Upgrade a uniform norm bound `∃ C, ∀ x, ‖A x‖ ≤ C` to a nonnegative bound `0 ≤ C`. -/
lemma exists_nonneg_op_bound {E : Type*} [NormedAddCommGroup E]
    {A : 𝒳 → E} (hb : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖A x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

private lemma memLp_liftedMulFun_and_norm_le {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) {A : 𝒳 → (HSMatrix d →L[ℂ] HSMatrix d)}
    (hA : AEStronglyMeasurable A π) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖A x‖ ≤ C)
    (G : LiftedL2 d π) :
    MemLp (fun x ↦ A x (G x)) 2 π ∧
      eLpNorm (fun x ↦ A x (G x)) 2 π ≤ ENNReal.ofReal C * eLpNorm G 2 π := by
  have hm : AEStronglyMeasurable (fun x ↦ A x (G x)) π :=
    (ContinuousLinearMap.id ℂ (HSMatrix d →L[ℂ] HSMatrix d)).aestronglyMeasurable_comp₂
      hA (Lp.aestronglyMeasurable G)
  have hpt (x : 𝒳) : ‖A x (G x)‖ ≤ C * ‖G x‖ :=
    ((A x).le_opNorm (G x)).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  refine ⟨(Lp.memLp G).of_le_mul hm (Eventually.of_forall hpt), ?_⟩
  have hsmul : eLpNorm ((C : ℂ) • (G : 𝒳 → HSMatrix d)) 2 π = ENNReal.ofReal C * eLpNorm G 2 π := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC0]
  rw [← hsmul]
  refine eLpNorm_mono_ae hm (Eventually.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC0]
  exact hpt x

/-- Operator-valued multiplication operator `(M_A G)(x) = A(x) G(x)` on `LiftedL2 d π` for a
bounded a.e.-strongly-measurable map `A : 𝒳 → (HSMatrix d →L[ℂ] HSMatrix d)`. -/
def liftedMulOp (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (A : 𝒳 → (HSMatrix d →L[ℂ] HSMatrix d))
    {hA : AEStronglyMeasurable A π} {hb : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C} :
    LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  let hC := Classical.choose_spec (exists_nonneg_op_bound hb)
  LinearMap.mkContinuous
    { toFun := fun G ↦ (memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G).1.toLp (fun x ↦ A x (G x))
      map_add' := fun G₁ G₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 (G₁ + G₂)).1.coeFn_toLp,
          Lp.coeFn_add
            ((memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G₁).1.toLp (fun x ↦ A x (G₁ x)))
            ((memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G₂).1.toLp (fun x ↦ A x (G₂ x))),
          (memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G₁).1.coeFn_toLp,
          (memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G₂).1.coeFn_toLp,
          Lp.coeFn_add G₁ G₂] with x hx12 hxadd hx1 hx2 hsum
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2, hsum, Pi.add_apply, map_add]
      map_smul' := fun c G ↦ by
        apply Lp.ext
        filter_upwards [(memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 (c • G)).1.coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G).1.toLp (fun x ↦ A x (G x))),
          (memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G).1.coeFn_toLp,
          Lp.coeFn_smul c G] with x hxc hxsmul hxG hsmul
        simp only [RingHom.id_apply] at hxc ⊢
        rw [hxc, hxsmul, Pi.smul_apply, hxG, hsmul, Pi.smul_apply, map_smul] }
    (Classical.choose (exists_nonneg_op_bound hb)) fun G ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top G))
        (memLp_liftedMulFun_and_norm_le π hA hC.1 hC.2 G).2).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.1])

/-- Almost-everywhere pointwise representation `(liftedMulOp d π A G)(x) = A x (G x)`. -/
theorem liftedMulOp_ae_eq (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (A : 𝒳 → (HSMatrix d →L[ℂ] HSMatrix d))
    {hA : AEStronglyMeasurable A π} {hb : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C} (G : LiftedL2 d π) :
    (liftedMulOp d π A (hA := hA) (hb := hb) G : 𝒳 → HSMatrix d) =ᵐ[π] fun x ↦ A x (G x) :=
  (memLp_liftedMulFun_and_norm_le π hA
    (Classical.choose_spec (exists_nonneg_op_bound hb)).1
    (Classical.choose_spec (exists_nonneg_op_bound hb)).2 G).1.coeFn_toLp

/-- Composition of two lifted multiplication operators composes their operator symbols pointwise. -/
theorem liftedMulOp_mul (d : Type*) [Fintype d] [DecidableEq d] (π : Measure 𝒳)
    (A₁ A₂ : 𝒳 → (HSMatrix d →L[ℂ] HSMatrix d))
    {hA₁ : AEStronglyMeasurable A₁ π} {hb₁ : ∃ C : ℝ, ∀ x, ‖A₁ x‖ ≤ C}
    {hA₂ : AEStronglyMeasurable A₂ π} {hb₂ : ∃ C : ℝ, ∀ x, ‖A₂ x‖ ≤ C}
    {hA₁₂ : AEStronglyMeasurable (fun x ↦ A₁ x * A₂ x) π}
    {hb₁₂ : ∃ C : ℝ, ∀ x, ‖A₁ x * A₂ x‖ ≤ C} :
    liftedMulOp d π A₁ (hA := hA₁) (hb := hb₁) * liftedMulOp d π A₂ (hA := hA₂) (hb := hb₂) =
      liftedMulOp d π (fun x ↦ A₁ x * A₂ x) (hA := hA₁₂) (hb := hb₁₂) := by
  ext G
  filter_upwards [liftedMulOp_ae_eq d π A₁ (hA := hA₁) (hb := hb₁)
      (liftedMulOp d π A₂ (hA := hA₂) (hb := hb₂) G),
    liftedMulOp_ae_eq d π A₂ (hA := hA₂) (hb := hb₂) G,
    liftedMulOp_ae_eq d π (fun x ↦ A₁ x * A₂ x) (hA := hA₁₂) (hb := hb₁₂) G] with x hx1 hx2 hx12
  change ((liftedMulOp d π A₁ (hA := hA₁) (hb := hb₁)
    (liftedMulOp d π A₂ (hA := hA₂) (hb := hb₂) G) : LiftedL2 d π) : 𝒳 → HSMatrix d) x = _
  rw [hx1, hx2, hx12]
  rfl

/-- The adjoint of `liftedMulOp d π A` is `liftedMulOp` of the pointwise adjoint `x ↦ (A x)†`. -/
theorem liftedMulOp_adjoint (d : Type*) [Fintype d] [DecidableEq d] (π : Measure 𝒳)
    (A : 𝒳 → (HSMatrix d →L[ℂ] HSMatrix d))
    {hA : AEStronglyMeasurable A π} {hb : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C} :
    ContinuousLinearMap.adjoint (liftedMulOp d π A (hA := hA) (hb := hb)) =
      liftedMulOp d π (fun x ↦ ContinuousLinearMap.adjoint (A x))
        (hA := ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA)
        (hb := let ⟨C, hC⟩ := hb
          ⟨C, fun x ↦ by rw [LinearIsometryEquiv.norm_map]; exact hC x⟩) := by
  ext U : 1
  refine ext_inner_right ℂ fun V ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [liftedMulOp_ae_eq d π A (hA := hA) (hb := hb) V,
    liftedMulOp_ae_eq d π (fun x ↦ ContinuousLinearMap.adjoint (A x)) U] with x hxV hxU
  rw [hxV, hxU, ContinuousLinearMap.adjoint_inner_left]

/-- If `A x` is self-adjoint for every `x`, then `liftedMulOp d π A` is self-adjoint. -/
theorem isSelfAdjoint_liftedMulOp (d : Type*) [Fintype d] [DecidableEq d] (π : Measure 𝒳)
    (A : 𝒳 → (HSMatrix d →L[ℂ] HSMatrix d))
    {hA : AEStronglyMeasurable A π} {hb : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C}
    (hsa : ∀ x, IsSelfAdjoint (A x)) :
    IsSelfAdjoint (liftedMulOp d π A (hA := hA) (hb := hb)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', liftedMulOp_adjoint]
  congr 1
  ext x : 1
  exact (hsa x).adjoint_eq

private lemma liftedMulOp_eq_of_eq {d : Type*} [Fintype d] [DecidableEq d] (π : Measure 𝒳)
    {A₁ A₂ : 𝒳 → HSMatrix d →L[ℂ] HSMatrix d}
    {hA₁ : AEStronglyMeasurable A₁ π} {hb₁ : ∃ C, ∀ x, ‖A₁ x‖ ≤ C}
    {hA₂ : AEStronglyMeasurable A₂ π} {hb₂ : ∃ C, ∀ x, ‖A₂ x‖ ≤ C}
    (h : A₁ = A₂) :
    liftedMulOp d π A₁ (hA := hA₁) (hb := hb₁) =
      liftedMulOp d π A₂ (hA := hA₂) (hb := hb₂) := by
  subst h
  rfl

omit [MeasurableSpace 𝒳] in
private lemma bounded_twoSidedMulCLM {d : Type*} [Fintype d] [DecidableEq d]
    {L R : 𝒳 → HSMatrix d} (hbL : ∃ C : ℝ, ∀ x, ‖L x‖ ≤ C)
    (hbR : ∃ C : ℝ, ∀ x, ‖R x‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖twoSidedMulCLM (L x) (R x)‖ ≤ C := by
  obtain ⟨CL, hCL0, hCL⟩ := exists_nonneg_op_bound hbL
  obtain ⟨CR, _, hCR⟩ := exists_nonneg_op_bound hbR
  exact ⟨CL * CR, fun x ↦ (norm_twoSidedMulCLM_le _ _).trans
    (mul_le_mul (hCL x) (hCR x) (norm_nonneg _) hCL0)⟩

/-- Two-sided multiplication operator `(M_{L,R} G)(x) = L(x) G(x) R(x)` on `LiftedL2 d π`. -/
def twoSidedMulOp (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (L R : 𝒳 → HSMatrix d)
    {hL : Measurable L} {hbL : ∃ C : ℝ, ∀ x, ‖L x‖ ≤ C}
    {hR : Measurable R} {hbR : ∃ C : ℝ, ∀ x, ‖R x‖ ≤ C} :
    LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  liftedMulOp d π (fun x ↦ twoSidedMulCLM (L x) (R x))
    (hA := by
      simp_rw [← twoSidedMulBilin_apply]
      exact (twoSidedMulBilin d).continuous₂.comp_aestronglyMeasurable₂
        hL.aestronglyMeasurable hR.aestronglyMeasurable)
    (hb := bounded_twoSidedMulCLM hbL hbR)

/-- Almost-everywhere pointwise representation `(twoSidedMulOp d π L R G)(x) = L x * G x * R x`. -/
theorem twoSidedMulOp_ae_eq (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (L R : 𝒳 → HSMatrix d)
    {hL : Measurable L} {hbL : ∃ C : ℝ, ∀ x, ‖L x‖ ≤ C}
    {hR : Measurable R} {hbR : ∃ C : ℝ, ∀ x, ‖R x‖ ≤ C} (G : LiftedL2 d π) :
    (twoSidedMulOp d π L R (hL := hL) (hbL := hbL) (hR := hR) (hbR := hbR) G :
      𝒳 → HSMatrix d) =ᵐ[π] fun x ↦ L x * G x * R x := by
  rw [twoSidedMulOp]
  filter_upwards [liftedMulOp_ae_eq d π (fun x ↦ twoSidedMulCLM (L x) (R x)) G] with x hx
  exact hx.trans (twoSidedMulCLM_apply (L x) (R x) (G x))

/-- Composition of two-sided multiplication operators on `LiftedL2 d π`. -/
theorem twoSidedMulOp_mul (d : Type*) [Fintype d] [DecidableEq d] (π : Measure 𝒳)
    (L₁ R₁ L₂ R₂ : 𝒳 → HSMatrix d)
    {hL₁ : Measurable L₁} {hbL₁ : ∃ C : ℝ, ∀ x, ‖L₁ x‖ ≤ C}
    {hR₁ : Measurable R₁} {hbR₁ : ∃ C : ℝ, ∀ x, ‖R₁ x‖ ≤ C}
    {hL₂ : Measurable L₂} {hbL₂ : ∃ C : ℝ, ∀ x, ‖L₂ x‖ ≤ C}
    {hR₂ : Measurable R₂} {hbR₂ : ∃ C : ℝ, ∀ x, ‖R₂ x‖ ≤ C} :
    twoSidedMulOp d π L₁ R₁ (hL := hL₁) (hbL := hbL₁) (hR := hR₁) (hbR := hbR₁) *
      twoSidedMulOp d π L₂ R₂ (hL := hL₂) (hbL := hbL₂) (hR := hR₂) (hbR := hbR₂) =
      twoSidedMulOp d π (fun x ↦ L₁ x * L₂ x) (fun x ↦ R₂ x * R₁ x)
        (hL := hL₁.mul hL₂)
        (hbL := let ⟨C₁, hC₁0, hC₁⟩ := exists_nonneg_op_bound hbL₁
          let ⟨C₂, _, hC₂⟩ := exists_nonneg_op_bound hbL₂
          ⟨C₁ * C₂, fun x ↦ (norm_mul_le _ _).trans
            (mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁0)⟩)
        (hR := hR₂.mul hR₁)
        (hbR := let ⟨C₁, _, hC₁⟩ := exists_nonneg_op_bound hbR₁
          let ⟨C₂, hC₂0, hC₂⟩ := exists_nonneg_op_bound hbR₂
          ⟨C₂ * C₁, fun x ↦ (norm_mul_le _ _).trans
            (mul_le_mul (hC₂ x) (hC₁ x) (norm_nonneg _) hC₂0)⟩) := by
  set T₁ := twoSidedMulOp d π L₁ R₁ (hL := hL₁) (hbL := hbL₁) (hR := hR₁) (hbR := hbR₁)
  set T₂ := twoSidedMulOp d π L₂ R₂ (hL := hL₂) (hbL := hbL₂) (hR := hR₂) (hbR := hbR₂)
  set T₁₂ := twoSidedMulOp d π (fun x ↦ L₁ x * L₂ x) (fun x ↦ R₂ x * R₁ x)
    (hL := hL₁.mul hL₂)
    (hbL := let ⟨C₁, hC₁0, hC₁⟩ := exists_nonneg_op_bound hbL₁
      let ⟨C₂, _, hC₂⟩ := exists_nonneg_op_bound hbL₂
      ⟨C₁ * C₂, fun x ↦ (norm_mul_le _ _).trans
        (mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁0)⟩)
    (hR := hR₂.mul hR₁)
    (hbR := let ⟨C₁, _, hC₁⟩ := exists_nonneg_op_bound hbR₁
      let ⟨C₂, hC₂0, hC₂⟩ := exists_nonneg_op_bound hbR₂
      ⟨C₂ * C₁, fun x ↦ (norm_mul_le _ _).trans
        (mul_le_mul (hC₂ x) (hC₁ x) (norm_nonneg _) hC₂0)⟩)
  ext G : 1
  apply Lp.ext
  filter_upwards [twoSidedMulOp_ae_eq d π L₁ R₁ (T₂ G),
    twoSidedMulOp_ae_eq d π L₂ R₂ G,
    twoSidedMulOp_ae_eq d π (fun x ↦ L₁ x * L₂ x) (fun x ↦ R₂ x * R₁ x) G] with x h1 h2 h12
  change (T₁ (T₂ G) : 𝒳 → HSMatrix d) x = (T₁₂ G : 𝒳 → HSMatrix d) x
  rw [h1, h2, h12]
  simp only [mul_assoc]

/-- Adjoint of `twoSidedMulOp d π L R`:
`(twoSidedMulOp d π L R)† = twoSidedMulOp d π (star ∘ L) (star ∘ R)`. -/
theorem adjoint_twoSidedMulOp (d : Type*) [Fintype d] [DecidableEq d] (π : Measure 𝒳)
    (L R : 𝒳 → HSMatrix d)
    {hL : Measurable L} {hbL : ∃ C : ℝ, ∀ x, ‖L x‖ ≤ C}
    {hR : Measurable R} {hbR : ∃ C : ℝ, ∀ x, ‖R x‖ ≤ C} :
    ContinuousLinearMap.adjoint
      (twoSidedMulOp d π L R (hL := hL) (hbL := hbL) (hR := hR) (hbR := hbR)) =
      twoSidedMulOp d π (fun x ↦ star (L x)) (fun x ↦ star (R x))
        (hL := continuous_star.measurable.comp hL)
        (hbL := let ⟨C, hC⟩ := hbL; ⟨C, fun x ↦ by rw [HSMatrix.norm_star]; exact hC x⟩)
        (hR := continuous_star.measurable.comp hR)
        (hbR := let ⟨C, hC⟩ := hbR; ⟨C, fun x ↦ by rw [HSMatrix.norm_star]; exact hC x⟩) := by
  rw [twoSidedMulOp, twoSidedMulOp]
  refine (liftedMulOp_adjoint d π (fun x ↦ twoSidedMulCLM (L x) (R x))).trans
    (liftedMulOp_eq_of_eq π ?_)
  ext x : 1
  exact adjoint_twoSidedMulCLM (L x) (R x)

/-! ### Exponential step multiplier `M_{t,φ}(θ)` and normal half-step operator `E_t` -/

private lemma norm_exp_le_max_one_mul_real_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ max ‖(1 : 𝔸)‖ 1 * Real.exp ‖x‖ := by
  set C₁ := max ‖(1 : 𝔸)‖ 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁_nonneg : 0 ≤ C₁ := le_trans zero_le_one hC₁_ge1
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x)).trans ?_
  refine (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x).tsum_le_tsum (fun n ↦ ?_)
    ((NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖).mul_left C₁)
  simp only [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  cases n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one]
    exact le_max_left _ _
  | succ m =>
    have hpow := norm_pow_le' x m.succ_pos
    have hfac : 0 ≤ ((m + 1).factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left hpow hfac).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hC₁_ge1 (by positivity)))

private def leftMulCLM {d : Type*} [Fintype d] [DecidableEq d] (A : HSMatrix d) :
    HSMatrix d →L[ℂ] HSMatrix d :=
  twoSidedMulCLM A 1

private def rightMulCLM {d : Type*} [Fintype d] [DecidableEq d] (B : HSMatrix d) :
    HSMatrix d →L[ℂ] HSMatrix d :=
  twoSidedMulCLM 1 B

private lemma exp_leftMulCLM {d : Type*} [Fintype d] [DecidableEq d] (A : HSMatrix d) :
    NormedSpace.exp (leftMulCLM A) = leftMulCLM (NormedSpace.exp A) := by
  let L : HSMatrix d →L[ℂ] (HSMatrix d →L[ℂ] HSMatrix d) :=
    LinearMap.mkContinuous
      { toFun := leftMulCLM
        map_add' := fun _ _ ↦ by ext Z : 1; simp [leftMulCLM, add_mul]
        map_smul' := fun _ _ ↦ by ext Z : 1; simp [leftMulCLM] }
      ‖(1 : HSMatrix d)‖ fun A₁ ↦ by rw [mul_comm]; exact norm_twoSidedMulCLM_le A₁ 1
  have hpow : ∀ k : ℕ, L (A ^ k) = (leftMulCLM A) ^ k := by
    intro k
    induction k with
    | zero => ext Z : 1; change leftMulCLM 1 Z = Z; simp [leftMulCLM]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext Z : 1
      change leftMulCLM (A ^ k * A) Z = leftMulCLM (A ^ k) (leftMulCLM A Z)
      simp only [leftMulCLM, twoSidedMulCLM_apply, mul_one, mul_assoc]
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  change ∑' (n : ℕ), ((n.factorial : ℂ))⁻¹ • leftMulCLM A ^ n =
    L (∑' (n : ℕ), ((n.factorial : ℂ))⁻¹ • A ^ n)
  rw [L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) A)]
  exact tsum_congr fun k ↦ by rw [map_smul, hpow]

private lemma exp_rightMulCLM {d : Type*} [Fintype d] [DecidableEq d] (B : HSMatrix d) :
    NormedSpace.exp (rightMulCLM B) = rightMulCLM (NormedSpace.exp B) := by
  let R : HSMatrix d →L[ℂ] (HSMatrix d →L[ℂ] HSMatrix d) :=
    LinearMap.mkContinuous
      { toFun := rightMulCLM
        map_add' := fun _ _ ↦ by ext Z : 1; simp [rightMulCLM, mul_add]
        map_smul' := fun _ _ ↦ by ext Z : 1; simp [rightMulCLM] }
      ‖(1 : HSMatrix d)‖ fun B₁ ↦ norm_twoSidedMulCLM_le 1 B₁
  have hpow : ∀ k : ℕ, R (B ^ k) = (rightMulCLM B) ^ k := by
    intro k
    induction k with
    | zero => ext Z : 1; change rightMulCLM 1 Z = Z; simp [rightMulCLM]
    | succ k ih =>
      rw [pow_succ', pow_succ', ← ih]
      ext Z : 1
      change rightMulCLM (B * B ^ k) Z = rightMulCLM B (rightMulCLM (B ^ k) Z)
      simp only [rightMulCLM, twoSidedMulCLM_apply, one_mul, mul_assoc]
      rw [← pow_succ', ← pow_succ]
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  change ∑' (n : ℕ), ((n.factorial : ℂ))⁻¹ • rightMulCLM B ^ n =
    R (∑' (n : ℕ), ((n.factorial : ℂ))⁻¹ • B ^ n)
  rw [R.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) B)]
  exact tsum_congr fun k ↦ by rw [map_smul, hpow]

private lemma exp_symAnticommOp_eq {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • symAnticommOp F φ) =
      twoSidedMulCLM
        (NormedSpace.exp (((θ * Real.cos φ / 2 : ℝ) : ℂ) • (⟨F⟩ : HSMatrix d)))
        (NormedSpace.exp (((θ * Real.cos φ / 2 : ℝ) : ℂ) • (⟨F⟩ : HSMatrix d))) := by
  set A : HSMatrix d := ((θ * Real.cos φ / 2 : ℝ) : ℂ) • (⟨F⟩ : HSMatrix d)
  have hsplit : (θ : ℂ) • symAnticommOp F φ = leftMulCLM A + rightMulCLM A := by
    ext Z : 1
    simp only [smul_apply, symAnticommOp_apply, add_apply, leftMulCLM, rightMulCLM,
      twoSidedMulCLM_apply, one_mul, mul_one, A, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    push_cast
    ring_nf
  have hcomm : Commute (leftMulCLM A) (rightMulCLM A) := by
    ext Z : 1
    change leftMulCLM A (rightMulCLM A Z) = rightMulCLM A (leftMulCLM A Z)
    simp only [leftMulCLM, rightMulCLM, twoSidedMulCLM_apply, one_mul, mul_one, mul_assoc]
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, exp_leftMulCLM, exp_rightMulCLM]
  ext Z : 1
  change leftMulCLM (NormedSpace.exp A) (rightMulCLM (NormedSpace.exp A) Z) =
    twoSidedMulCLM (NormedSpace.exp A) (NormedSpace.exp A) Z
  simp only [leftMulCLM, rightMulCLM, twoSidedMulCLM_apply, one_mul, mul_one, mul_assoc]

private lemma aestronglyMeasurable_symAnticommOp {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) {F : 𝒳 → Matrix d d ℂ}
    (hF : ∀ i j, Measurable (fun x ↦ F x i j)) (φ : ℝ) :
    AEStronglyMeasurable (fun x ↦ symAnticommOp (F x) φ) π := by
  simp_rw [symAnticommOp_def]
  have hmk : Measurable (fun x ↦ (⟨F x⟩ : HSMatrix d)) := HSMatrix.measurable_mk hF
  have h1 : AEStronglyMeasurable (fun x ↦ twoSidedMulCLM (⟨F x⟩ : HSMatrix d) 1) π := by
    simp_rw [← twoSidedMulBilin_apply]
    exact (twoSidedMulBilin d).continuous₂.comp_aestronglyMeasurable₂
      hmk.aestronglyMeasurable aestronglyMeasurable_const
  have h2 :
      AEStronglyMeasurable (fun x ↦ twoSidedMulCLM (1 : HSMatrix d) (⟨F x⟩ : HSMatrix d)) π := by
    simp_rw [← twoSidedMulBilin_apply]
    exact (twoSidedMulBilin d).continuous₂.comp_aestronglyMeasurable₂
      aestronglyMeasurable_const hmk.aestronglyMeasurable
  exact (h1.add h2).const_smul ((Real.cos φ / 2 : ℝ) : ℂ)

omit [MeasurableSpace 𝒳] in
private lemma bounded_exp_symAnticommOp {d : Type*} [Fintype d] [DecidableEq d]
    {F : 𝒳 → Matrix d d ℂ} (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (φ θ : ℝ) :
    ∃ B : ℝ, ∀ x, ‖NormedSpace.exp ((θ : ℂ) • symAnticommOp (F x) φ)‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_op_bound hb
  refine ⟨max ‖(1 : HSMatrix d →L[ℂ] HSMatrix d)‖ 1 *
    Real.exp (|θ| * (|Real.cos φ| * ((Fintype.card d : ℝ) * C))), fun x ↦
    (norm_exp_le_max_one_mul_real_exp _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))⟩
  have hnorm_sym : ‖symAnticommOp (F x) φ‖ ≤ |Real.cos φ| * ((Fintype.card d : ℝ) * C) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC0)) fun Z ↦ ?_
    rw [symAnticommOp_apply, norm_smul, Complex.norm_real, norm_div, Real.norm_ofNat]
    have hF_le : ‖(⟨F x⟩ : HSMatrix d)‖ ≤ (Fintype.card d : ℝ) * C :=
      (HSMatrix.norm_mk_le_card_mul (F x)).trans
        (mul_le_mul_of_nonneg_left (hC x) (Nat.cast_nonneg _))
    have hmul : ‖(⟨F x⟩ : HSMatrix d) * Z + Z * (⟨F x⟩ : HSMatrix d)‖ ≤
        2 * ((Fintype.card d : ℝ) * C) * ‖Z‖ :=
      (norm_add_le _ _).trans (by
        calc
          ‖(⟨F x⟩ : HSMatrix d) * Z‖ + ‖Z * (⟨F x⟩ : HSMatrix d)‖ ≤
              ‖(⟨F x⟩ : HSMatrix d)‖ * ‖Z‖ + ‖Z‖ * ‖(⟨F x⟩ : HSMatrix d)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ ((Fintype.card d : ℝ) * C) * ‖Z‖ + ‖Z‖ * ((Fintype.card d : ℝ) * C) := by gcongr
          _ = 2 * ((Fintype.card d : ℝ) * C) * ‖Z‖ := by ring)
    exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq
      (by rw [Real.norm_eq_abs]; ring)
  rw [norm_smul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left hnorm_sym (abs_nonneg θ)

/-- Exponential step multiplication operator `M_{t,φ}(θ) = M_{exp(θ T_{t,φ})}` on
`LiftedL2 d π` (`main.tex`, line 645). -/
def stepExpMulOp (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C} :
    LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  liftedMulOp d π (fun x ↦ NormedSpace.exp ((θ : ℂ) • symAnticommOp (F t x) φ))
    (hA := NormedSpace.exp_continuous.comp_aestronglyMeasurable
      ((aestronglyMeasurable_symAnticommOp π (hF_meas t) φ).const_smul (θ : ℂ)))
    (hb := bounded_exp_symAnticommOp (hF_bound t) φ θ)

/-- Almost-everywhere pointwise representation
`(stepExpMulOp d π F t φ θ G)(x) = NormedSpace.exp ((θ : ℂ) • symAnticommOp (F t x) φ) (G x)`. -/
theorem stepExpMulOp_ae_eq (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C} (G : LiftedL2 d π) :
    (stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) G :
      𝒳 → HSMatrix d) =ᵐ[π] fun x ↦
      NormedSpace.exp ((θ : ℂ) • symAnticommOp (F t x) φ) (G x) := by
  rw [stepExpMulOp]
  exact liftedMulOp_ae_eq d π (fun x ↦ NormedSpace.exp ((θ : ℂ) • symAnticommOp (F t x) φ)) G

/-- `stepExpMulOp d π F t φ θ` is self-adjoint when `F t x` is Hermitian for all `x`. -/
theorem isSelfAdjoint_stepExpMulOp (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (hF_herm : ∀ x, (F t x).IsHermitian) :
    IsSelfAdjoint (stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)) := by
  rw [stepExpMulOp]
  refine isSelfAdjoint_liftedMulOp d π _ fun x ↦ IsSelfAdjoint.exp ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_ofReal,
    (isSelfAdjoint_symAnticommOp (hF_herm x) φ).adjoint_eq]

/-- Squaring `M_{t,φ}(θ / 2)` yields `M_{t,φ}(θ)`. -/
theorem stepExpMulOp_half_mul_self (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C} :
    stepExpMulOp d π F t φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound) *
      stepExpMulOp d π F t φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound) =
      stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) := by
  set M_half := stepExpMulOp d π F t φ (θ / 2) (hF_meas := hF_meas) (hF_bound := hF_bound)
  set M_full := stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)
  ext G : 1
  apply Lp.ext
  filter_upwards [stepExpMulOp_ae_eq d π F t φ (θ / 2) (M_half G),
    stepExpMulOp_ae_eq d π F t φ (θ / 2) G,
    stepExpMulOp_ae_eq d π F t φ θ G] with x h1 h2 h12
  change (M_half (M_half G) : 𝒳 → HSMatrix d) x = (M_full G : 𝒳 → HSMatrix d) x
  rw [h1, h2, h12, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
  congr 2
  push_cast
  ring_nf

/-- Half-step matrix exponential `B_{t,φ,θ}(x) = exp((θ e^{iφ} / 4) F_t(x))` in `HSMatrix d`. -/
def halfStepMat {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ θ : ℝ) : HSMatrix d :=
  NormedSpace.exp
    (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (4 : ℂ)) • (⟨F⟩ : HSMatrix d))

/-- Definition lemma for `halfStepMat`. -/
theorem halfStepMat_def {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ) (φ θ : ℝ) :
    halfStepMat F φ θ =
      NormedSpace.exp
        (((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (4 : ℂ)) • (⟨F⟩ : HSMatrix d)) :=
  (rfl)

/-- Measurability of `x ↦ halfStepMat (F x) φ θ` from entrywise measurability of `F`. -/
theorem measurable_halfStepMat {d : Type*} [Fintype d] [DecidableEq d]
    {F : 𝒳 → Matrix d d ℂ} (hF : ∀ i j, Measurable (fun x ↦ F x i j)) (φ θ : ℝ) :
    Measurable (fun x ↦ halfStepMat (F x) φ θ) :=
  NormedSpace.exp_continuous.measurable.comp
    ((HSMatrix.measurable_mk hF).const_smul
      ((θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (4 : ℂ)))

omit [MeasurableSpace 𝒳] in
/-- Uniform norm bound on `x ↦ halfStepMat (F x) φ θ` from a uniform entrywise bound on `F`. -/
theorem bounded_halfStepMat {d : Type*} [Fintype d] [DecidableEq d]
    {F : 𝒳 → Matrix d d ℂ} (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) (φ θ : ℝ) :
    ∃ B : ℝ, ∀ x, ‖halfStepMat (F x) φ θ‖ ≤ B := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_op_bound hb
  set α : ℂ := (θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (4 : ℂ)
  refine ⟨max ‖(1 : HSMatrix d)‖ 1 * Real.exp (‖α‖ * ((Fintype.card d : ℝ) * C)), fun x ↦
    (norm_exp_le_max_one_mul_real_exp _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((HSMatrix.norm_mk_le_card_mul (F x)).trans
    (mul_le_mul_of_nonneg_left (hC x) (Nat.cast_nonneg _))) (norm_nonneg α)

/-- Normal half-step two-sided multiplication operator `(E_t G)(x) = B_t(x) G(x) B_t(x)ᴴ` on
`LiftedL2 d π` (`main.tex`, line 741). -/
def halfStepOp (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C} :
    LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  twoSidedMulOp d π (fun x ↦ halfStepMat (F t x) φ θ) (fun x ↦ star (halfStepMat (F t x) φ θ))
    (hL := measurable_halfStepMat (hF_meas t) φ θ)
    (hbL := bounded_halfStepMat (hF_bound t) φ θ)
    (hR := continuous_star.measurable.comp (measurable_halfStepMat (hF_meas t) φ θ))
    (hbR := let ⟨B, hB⟩ := bounded_halfStepMat (hF_bound t) φ θ
      ⟨B, fun x ↦ by rw [HSMatrix.norm_star]; exact hB x⟩)

/-- Almost-everywhere pointwise representation
`(halfStepOp d π F t φ θ G)(x) = halfStepMat (F t x) φ θ * G x * star (halfStepMat (F t x) φ θ)`. -/
theorem halfStepOp_ae_eq (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C} (G : LiftedL2 d π) :
    (halfStepOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) G :
      𝒳 → HSMatrix d) =ᵐ[π] fun x ↦
      halfStepMat (F t x) φ θ * G x * star (halfStepMat (F t x) φ θ) := by
  rw [halfStepOp]
  exact twoSidedMulOp_ae_eq d π (fun x ↦ halfStepMat (F t x) φ θ)
    (fun x ↦ star (halfStepMat (F t x) φ θ)) G

private lemma halfStepMat_star_mul_self_and_mul_star {d : Type*} [Fintype d] [DecidableEq d]
    {F : Matrix d d ℂ} (hF : F.IsHermitian) (φ θ : ℝ) :
    star (halfStepMat F φ θ) * halfStepMat F φ θ =
      NormedSpace.exp (((θ * Real.cos φ / 2 : ℝ) : ℂ) • (⟨F⟩ : HSMatrix d)) ∧
    halfStepMat F φ θ * star (halfStepMat F φ θ) =
      NormedSpace.exp (((θ * Real.cos φ / 2 : ℝ) : ℂ) • (⟨F⟩ : HSMatrix d)) := by
  set α : ℂ := (θ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) / (4 : ℂ)
  have hstarF : star (⟨F⟩ : HSMatrix d) = ⟨F⟩ := by apply HSMatrix.ext; exact hF.eq
  have hstarB : star (halfStepMat F φ θ) = NormedSpace.exp (star α • (⟨F⟩ : HSMatrix d)) := by
    rw [halfStepMat, NormedSpace.star_exp, star_smul, hstarF]
  have hre : star α + α = ((θ * Real.cos φ / 2 : ℝ) : ℂ) := by
    have hsum : star α + α = ((2 * α.re : ℝ) : ℂ) := by
      rw [Complex.star_def, add_comm, Complex.add_conj]
    have hare : α.re = θ * Real.cos φ / 4 := by
      dsimp [α]
      rw [div_eq_mul_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv, mul_assoc,
        Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re]
      ring
    rw [hsum, hare]
    push_cast
    ring
  have h1 : star (halfStepMat F φ θ) * halfStepMat F φ θ =
      NormedSpace.exp (((θ * Real.cos φ / 2 : ℝ) : ℂ) • (⟨F⟩ : HSMatrix d)) := by
    rw [hstarB, halfStepMat,
      ← NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _),
      ← add_smul, hre]
  refine ⟨h1, ?_⟩
  rw [hstarB, halfStepMat,
    ← NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _),
    ← add_smul, add_comm α, ← hre, add_smul,
    NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _), ← hstarB]

/-- `E_t† E_t = M_{t,φ}(θ)` (`main.tex`, line 746). -/
theorem halfStepOp_adjoint_mul_self (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (hF_herm : ∀ x, (F t x).IsHermitian) :
    ContinuousLinearMap.adjoint
      (halfStepOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)) *
      halfStepOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) =
      stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) := by
  rw [halfStepOp, adjoint_twoSidedMulOp, twoSidedMulOp_mul, twoSidedMulOp, stepExpMulOp]
  refine liftedMulOp_eq_of_eq π ?_
  funext x
  rw [star_star, (halfStepMat_star_mul_self_and_mul_star (hF_herm x) φ θ).1, exp_symAnticommOp_eq]

/-- `E_t E_t† = M_{t,φ}(θ)` (normality of `E_t`, `main.tex`, line 746). -/
theorem halfStepOp_mul_adjoint (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (F : ℕ → 𝒳 → Matrix d d ℂ) (t : ℕ) (φ θ : ℝ)
    {hF_meas : ∀ s i j, Measurable (fun x ↦ F s x i j)}
    {hF_bound : ∀ s, ∃ C : ℝ, ∀ x, ‖F s x‖ ≤ C}
    (hF_herm : ∀ x, (F t x).IsHermitian) :
    halfStepOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) *
      ContinuousLinearMap.adjoint
        (halfStepOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound)) =
      stepExpMulOp d π F t φ θ (hF_meas := hF_meas) (hF_bound := hF_bound) := by
  rw [halfStepOp, adjoint_twoSidedMulOp, twoSidedMulOp_mul, twoSidedMulOp, stepExpMulOp]
  refine liftedMulOp_eq_of_eq π ?_
  funext x
  rw [star_star, (halfStepMat_star_mul_self_and_mul_star (hF_herm x) φ θ).2, exp_symAnticommOp_eq]

end LiftedMulOperators

end

end Papers.arxiv_2609_23098
