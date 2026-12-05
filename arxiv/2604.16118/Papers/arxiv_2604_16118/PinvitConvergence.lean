module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bachmayr, Sebastian Krämer, Max
   Pfeffer, "Low-rank eigenvalue solvers for block-sparse matrix product states",
   arXiv:2604.16118v1, https://arxiv.org/abs/2604.16118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16118.RayleighBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Convergence of Inexact Preconditioned Inverse Iteration

Formalization of Sections 3.1 (`sec:construction`), 4.1–4.2 (`corfor`, `sec:conv`), and
Appendix A.1 (`perturbedq`) of Markus Bachmayr, Sebastian Krämer, and Max Pfeffer,
*Low-rank eigenvalue solvers for block-sparse matrix product states* (`arXiv:2604.16118v1`).
The 2×2 reduced eigenproblem (`omegamin`), residual truncation (`lem:truncr`), adaptive residual
summation and termination, and iterate truncation (`DeltaAcond`) live in `AdaptiveTruncation.lean`.

All results are established under standard Lean axioms on a general finite-dimensional real inner
product space `V` with symmetric positive definite linear operators `A E : V →ₗ[ℝ] V`.

## Main declarations

* `aInner`, `aNorm`, `AInnerVec`, `aInnerEquiv`, `spdInv`, `aInvNorm`: the `A`-weighted inner
  product space, inverse operator `A⁻¹`, and dual norm `‖·‖_{A⁻¹}`.
* `rayleighLambda`, `resVec`, `pinvitStep`, `forwardOp`, `forwardOpA`, `relRes`: generalized
  Rayleigh quotient `λ(x)`, residual `r(x)`, PINVIT step `Ψ(x, ω)`, forward operator
  `B = A⁻¹ ∘ E`, relative residual `ρ(x)`, forward-iteration identities (`corfor`),
  `aNorm_id_sub_smul_eq_norm`, and spectral-equivalence norm bounds.
* `rayleigh_ratio_perturbed_le`: Appendix A.1 Lemma `perturbedq`.
* `convRateQ`, `forward_pinvit_one_step_conv`, `pinvit_conv_fixed_step`,
  `pinvit_conv_fixed_step_ground`, `pinvit_conv_optimal_step`,
  `exists_rayleighLambda_min_span_pair`, `pinvit_optimal_step_exists`: self-contained proof of
  Theorem `thm:conv`(i)–(ii) and optimal step-size existence under standard Lean axioms.

## Source correspondence

Corresponds to `BKPsqpinvit.tex` (`arXiv:2604.16118v1`):
* Section 3.1 (`sec:construction`, L754–800) and Section 4.1 (`corfor`, L1026–1085): `aInner`,
  `aNorm`, `AInnerVec`, `rayleighLambda`, `resVec`, `pinvitStep`, `forwardOpA`, `relRes`.
* Section 4.2 (`sec:conv`, `thm:conv`, L1087–1140): `convRateQ`, `pinvit_conv_fixed_step`,
  `pinvit_conv_fixed_step_ground`, `pinvit_conv_optimal_step`, `pinvit_optimal_step_exists`.
* Appendix A.1 (`perturbedq`, L2140–2176): `rayleigh_ratio_perturbed_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_16118

open scoped InnerProductSpace

public section

noncomputable section

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### 1. Weighted `A`-inner product space and forward-iteration bridge -/

/-- The `A`-weighted inner product `⟪A x, y⟫_ℝ`. -/
def aInner (A : V →ₗ[ℝ] V) (x y : V) : ℝ := ⟪A x, y⟫_ℝ
theorem aInner_def (A : V →ₗ[ℝ] V) (x y : V) : aInner A x y = ⟪A x, y⟫_ℝ := by rfl

/-- The `A`-energy norm `‖x‖_A = √⟪A x, x⟫_ℝ`. -/
def aNorm (A : V →ₗ[ℝ] V) (x : V) : ℝ := Real.sqrt ⟪A x, x⟫_ℝ
theorem aNorm_def (A : V →ₗ[ℝ] V) (x : V) : aNorm A x = Real.sqrt ⟪A x, x⟫_ℝ := by rfl

theorem inner_self_nonneg_of_pos {A : V →ₗ[ℝ] V} (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    0 ≤ ⟪A x, x⟫_ℝ := by
  by_cases hx : x = 0 <;> [simp [hx]; exact le_of_lt (hAp x hx)]

/-- Wrapper around `V` equipped with the `A`-weighted inner product `⟪A x, y⟫_ℝ`. -/
@[ext]
structure AInnerVec (A : V →ₗ[ℝ] V) (hAs : A.IsSymmetric)
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) where
  /-- Underlying vector in `V`. -/
  val : V

section AInnerSpace

variable {A : V →ₗ[ℝ] V} {hAs : A.IsSymmetric} {hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ}

instance instAddCommGroupAInnerVec : AddCommGroup (AInnerVec A hAs hAp) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := AInnerVec.ext (add_assoc _ _ _); zero_add _ := AInnerVec.ext (zero_add _)
  add_zero _ := AInnerVec.ext (add_zero _); neg_add_cancel _ := AInnerVec.ext (neg_add_cancel _)
  add_comm _ _ := AInnerVec.ext (add_comm _ _)
  sub_eq_add_neg _ _ := AInnerVec.ext (sub_eq_add_neg _ _)
  nsmul_zero u := AInnerVec.ext (zero_smul ℕ u.val)
  nsmul_succ n u := AInnerVec.ext (succ_nsmul u.val n)
  zsmul_zero' u := AInnerVec.ext (zero_smul ℤ u.val)
  zsmul_succ' n u := AInnerVec.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := AInnerVec.ext (SubNegMonoid.zsmul_neg' n u.val)

instance instModuleAInnerVec : Module ℝ (AInnerVec A hAs hAp) where
  smul c u := ⟨c • u.val⟩; one_smul _ := AInnerVec.ext (one_smul ℝ _)
  mul_smul _ _ _ := AInnerVec.ext (mul_smul _ _ _); smul_zero _ := AInnerVec.ext (smul_zero _)
  smul_add _ _ _ := AInnerVec.ext (smul_add _ _ _); add_smul _ _ _ := AInnerVec.ext (add_smul _ _ _)
  zero_smul _ := AInnerVec.ext (zero_smul ℝ _)

@[simp] theorem AInnerVec.val_zero : (0 : AInnerVec A hAs hAp).val = 0 := by rfl
@[simp] theorem AInnerVec.val_add (u v : AInnerVec A hAs hAp) :
    (u + v).val = u.val + v.val := by rfl
@[simp] theorem AInnerVec.val_sub (u v : AInnerVec A hAs hAp) :
    (u - v).val = u.val - v.val := by rfl
@[simp] theorem AInnerVec.val_neg (u : AInnerVec A hAs hAp) : (-u).val = -u.val := by rfl
@[simp] theorem AInnerVec.val_smul (c : ℝ) (u : AInnerVec A hAs hAp) :
    (c • u).val = c • u.val := by rfl
theorem AInnerVec.val_eq_zero_iff (u : AInnerVec A hAs hAp) : u.val = 0 ↔ u = 0 :=
  ⟨fun h ↦ AInnerVec.ext h, fun h ↦ congrArg AInnerVec.val h⟩

/-- Core inner-product structure for `AInnerVec A hAs hAp`. -/
@[instance_reducible]
def aInnerCore (A : V →ₗ[ℝ] V) (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) :
    InnerProductSpace.Core ℝ (AInnerVec A hAs hAp) where
  inner u v := ⟪A u.val, v.val⟫_ℝ
  conj_inner_symm u v := by simp only [starRingEnd_apply, star_trivial]; rw [real_inner_comm, hAs]
  re_inner_nonneg u := inner_self_nonneg_of_pos hAp u.val
  definite u hu := by
    by_contra hne; exact ne_of_gt (hAp u.val (fun h ↦ hne (AInnerVec.ext h))) hu
  add_left u v w := by
    change ⟪A (u.val + v.val), w.val⟫_ℝ = ⟪A u.val, w.val⟫_ℝ + ⟪A v.val, w.val⟫_ℝ
    rw [map_add, inner_add_left]
  smul_left u v c := by
    change ⟪A (c • u.val), v.val⟫_ℝ = starRingEnd ℝ c * ⟪A u.val, v.val⟫_ℝ
    simp [map_smul, real_inner_smul_left]

instance instNormedAddCommGroupAInnerVec : NormedAddCommGroup (AInnerVec A hAs hAp) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := aInnerCore A hAs hAp)
instance instInnerProductSpaceAInnerVec : InnerProductSpace ℝ (AInnerVec A hAs hAp) :=
  InnerProductSpace.ofCore (aInnerCore A hAs hAp).toCore

@[simp] theorem AInnerVec.inner_eq (u v : AInnerVec A hAs hAp) :
    ⟪u, v⟫_ℝ = aInner A u.val v.val := by rfl
@[simp] theorem AInnerVec.norm_eq (u : AInnerVec A hAs hAp) : ‖u‖ = aNorm A u.val := by
  rw [norm_eq_sqrt_real_inner, AInnerVec.inner_eq, aInner_def, aNorm_def]

/-- Linear equivalence `V ≃ₗ[ℝ] AInnerVec A hAs hAp` equipping `V` with the `A`-inner product. -/
def aInnerEquiv (A : V →ₗ[ℝ] V) (hAs : A.IsSymmetric)
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) : V ≃ₗ[ℝ] AInnerVec A hAs hAp where
  toFun x := ⟨x⟩; invFun u := u.val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem aInnerEquiv_apply_val (x : V) : (aInnerEquiv A hAs hAp x).val = x := by rfl
@[simp] theorem aInnerEquiv_symm_apply (u : AInnerVec A hAs hAp) :
    (aInnerEquiv A hAs hAp).symm u = u.val := by rfl
instance instFiniteDimensionalAInnerVec [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (AInnerVec A hAs hAp) := (aInnerEquiv A hAs hAp).finiteDimensional

/-- The acute angle `∠_A(u, v) ∈ [0, π / 2]` in the `A`-weighted inner product. -/
def aAcuteAngle (A : V →ₗ[ℝ] V) (hAs : A.IsSymmetric)
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (u v : V) : ℝ :=
  acuteAngle (aInnerEquiv A hAs hAp u) (aInnerEquiv A hAs hAp v)
theorem aAcuteAngle_def (u v : V) :
    aAcuteAngle A hAs hAp u v =
      acuteAngle (aInnerEquiv A hAs hAp u) (aInnerEquiv A hAs hAp v) := by rfl

theorem aNorm_nonneg (A : V →ₗ[ℝ] V) (x : V) : 0 ≤ aNorm A x := Real.sqrt_nonneg _
theorem aNorm_sq (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) : aNorm A x ^ 2 = ⟪A x, x⟫_ℝ :=
  Real.sq_sqrt (inner_self_nonneg_of_pos hAp x)
theorem aNorm_eq_zero (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    aNorm A x = 0 ↔ x = 0 := by
  simpa [AInnerVec.norm_eq, AInnerVec.val_eq_zero_iff] using
    (norm_eq_zero (a := aInnerEquiv A hAs hAp x))
theorem aNorm_pos (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {x : V} (hx : x ≠ 0) : 0 < aNorm A x := by
  rw [aNorm_def]; exact Real.sqrt_pos.mpr (hAp x hx)
theorem aNorm_smul (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (c : ℝ) (x : V) :
    aNorm A (c • x) = |c| * aNorm A x := by
  simpa [AInnerVec.norm_eq, Real.norm_eq_abs] using _root_.norm_smul c (aInnerEquiv A hAs hAp x)
@[simp] theorem aNorm_neg (A : V →ₗ[ℝ] V) (x : V) : aNorm A (-x) = aNorm A x := by
  rw [aNorm_def, aNorm_def, map_neg, inner_neg_left, inner_neg_right, neg_neg]
theorem aNorm_add_le (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x y : V) :
    aNorm A (x + y) ≤ aNorm A x + aNorm A y := by
  simpa [AInnerVec.norm_eq] using
    _root_.norm_add_le (aInnerEquiv A hAs hAp x) (aInnerEquiv A hAs hAp y)
theorem abs_aInner_le_aNorm_mul_aNorm (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (x y : V) : |aInner A x y| ≤ aNorm A x * aNorm A y := by
  simpa [AInnerVec.inner_eq, AInnerVec.norm_eq] using
    abs_real_inner_le_norm (aInnerEquiv A hAs hAp x) (aInnerEquiv A hAs hAp y)

end AInnerSpace

private theorem injective_of_inner_pos {A : V →ₗ[ℝ] V}
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hne
  exact lt_irrefl 0 (by simpa [hx] using hAp x hne)

/-- Generalized Rayleigh quotient `λ(x) = ⟪A x, x⟫ / ⟪E x, x⟫`. -/
def rayleighLambda (A E : V →ₗ[ℝ] V) (x : V) : ℝ := ⟪A x, x⟫_ℝ / ⟪E x, x⟫_ℝ
theorem rayleighLambda_def (A E : V →ₗ[ℝ] V) (x : V) :
    rayleighLambda A E x = ⟪A x, x⟫_ℝ / ⟪E x, x⟫_ℝ := by rfl
theorem rayleighLambda_smul (A E : V →ₗ[ℝ] V) {c : ℝ} (hc : c ≠ 0) (x : V) :
    rayleighLambda A E (c • x) = rayleighLambda A E x := by
  rw [rayleighLambda_def, rayleighLambda_def, map_smul, map_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_assoc,
    mul_div_mul_left _ _ (mul_ne_zero hc hc)]
@[simp] theorem rayleighLambda_neg (A E : V →ₗ[ℝ] V) (x : V) :
    rayleighLambda A E (-x) = rayleighLambda A E x := by
  simpa using rayleighLambda_smul A E (by norm_num : (-1 : ℝ) ≠ 0) x
theorem rayleighLambda_pos {A E : V →ₗ[ℝ] V}
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ) {x : V} (hx : x ≠ 0) :
    0 < rayleighLambda A E x := div_pos (hAp x hx) (hEp x hx)
theorem rayleighLambda_eq_of_apply_eq_smul {A E : V →ₗ[ℝ] V}
    (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ) {lam : ℝ} {x : V} (hx : x ≠ 0) (hAx : A x = lam • E x) :
    rayleighLambda A E x = lam := by
  rw [rayleighLambda_def, hAx, real_inner_smul_left, mul_div_cancel_right₀ _ (ne_of_gt (hEp x hx))]

/-- Residual vector `r(x) = A x - λ(x) E x`. -/
def resVec (A E : V →ₗ[ℝ] V) (x : V) : V := A x - rayleighLambda A E x • E x
theorem resVec_def (A E : V →ₗ[ℝ] V) (x : V) :
    resVec A E x = A x - rayleighLambda A E x • E x := by rfl
theorem inner_resVec_self {A E : V →ₗ[ℝ] V} (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {x : V} (hx : x ≠ 0) : ⟪resVec A E x, x⟫_ℝ = 0 := by
  rw [resVec_def, inner_sub_left, real_inner_smul_left, rayleighLambda_def,
    div_mul_cancel₀ _ (ne_of_gt (hEp x hx)), sub_self]

/-- Unperturbed PINVIT map `Ψ(x, ω) = x - ω r(x)`. -/
def pinvitStep (A E : V →ₗ[ℝ] V) (x : V) (ω : ℝ) : V := x - ω • resVec A E x
theorem pinvitStep_def (A E : V →ₗ[ℝ] V) (x : V) (ω : ℝ) :
    pinvitStep A E x ω = x - ω • resVec A E x := by rfl

section FiniteDim

variable [FiniteDimensional ℝ V]

/-- Linear equivalence induced by a positive definite operator `A` on finite-dimensional `V`. -/
def spdEquiv (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective A
    ⟨injective_of_inner_pos hAp, LinearMap.injective_iff_surjective.mp (injective_of_inner_pos hAp)⟩

/-- The inverse linear operator `A⁻¹ : V →ₗ[ℝ] V` of a positive definite operator `A`. -/
def spdInv (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) : V →ₗ[ℝ] V :=
  (spdEquiv A hAp).symm.toLinearMap

@[simp] theorem apply_spdInv (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    A (spdInv A hAp x) = x := (spdEquiv A hAp).apply_symm_apply x
@[simp] theorem spdInv_apply (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    spdInv A hAp (A x) = x := (spdEquiv A hAp).symm_apply_apply x
theorem spdInv_ne_zero (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {x : V} (hx : x ≠ 0) :
    spdInv A hAp x ≠ 0 := fun h ↦
  hx <| by have := congrArg A h; rwa [apply_spdInv, map_zero] at this
theorem isSymmetric_spdInv {A : V →ₗ[ℝ] V} (hAs : A.IsSymmetric)
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) : (spdInv A hAp).IsSymmetric := fun x y ↦ by
  rw [← apply_spdInv A hAp y, ← hAs, apply_spdInv, apply_spdInv]
theorem inner_spdInv_pos {A : V →ₗ[ℝ] V} (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {x : V} (hx : x ≠ 0) :
    0 < ⟪spdInv A hAp x, x⟫_ℝ := by
  have h := hAp _ (spdInv_ne_zero A hAp hx); rwa [apply_spdInv, real_inner_comm] at h

/-- The dual energy norm `‖x‖_{A⁻¹} = √⟪A⁻¹ x, x⟫_ℝ`. -/
def aInvNorm (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) : ℝ :=
  aNorm (spdInv A hAp) x
theorem aInvNorm_def (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    aInvNorm A hAp x = Real.sqrt ⟪spdInv A hAp x, x⟫_ℝ := by rfl
theorem aInvNorm_nonneg (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    0 ≤ aInvNorm A hAp x := Real.sqrt_nonneg _
theorem aNorm_spdInv (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    aNorm A (spdInv A hAp x) = aInvNorm A hAp x := by
  rw [aNorm_def, aInvNorm_def, apply_spdInv, real_inner_comm]
theorem aInvNorm_apply (A : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    aInvNorm A hAp (A x) = aNorm A x := by
  rw [aInvNorm_def, aNorm_def, spdInv_apply, real_inner_comm]

/-- Forward operator `B = A⁻¹ ∘ E` on `V`. -/
def forwardOp (A E : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) : V →ₗ[ℝ] V :=
  (spdInv A hAp).comp E
@[simp] theorem forwardOp_apply (A E : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    forwardOp A E hAp x = spdInv A hAp (E x) := by rfl

/-- The forward operator `B = A⁻¹ ∘ E` viewed as a linear endomorphism of `AInnerVec A hAs hAp`. -/
def forwardOpA (A E : V →ₗ[ℝ] V) (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) :
    AInnerVec A hAs hAp →ₗ[ℝ] AInnerVec A hAs hAp :=
  (aInnerEquiv A hAs hAp).toLinearMap.comp
    ((forwardOp A E hAp).comp (aInnerEquiv A hAs hAp).symm.toLinearMap)
@[simp] theorem forwardOpA_apply_val (A E : V →ₗ[ℝ] V) (hAs : A.IsSymmetric)
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (u : AInnerVec A hAs hAp) :
    (forwardOpA A E hAs hAp u).val = forwardOp A E hAp u.val := by rfl

/-- `B = A⁻¹ ∘ E` is symmetric with respect to the `A`-inner product. -/
theorem isSymmetric_forwardOpA {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (hEs : E.IsSymmetric) :
    (forwardOpA A E hAs hAp).IsSymmetric := fun u v ↦ by
  simp only [AInnerVec.inner_eq, aInner_def, forwardOpA_apply_val, forwardOp_apply, apply_spdInv]
  rw [hEs u.val v.val, ← apply_spdInv A hAp (E v.val), ← hAs u.val _, apply_spdInv]

/-- `B = A⁻¹ ∘ E` is positive definite with respect to the `A`-inner product. -/
theorem inner_forwardOpA_pos {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ) {u : AInnerVec A hAs hAp} (hu : u ≠ 0) :
    0 < ⟪forwardOpA A E hAs hAp u, u⟫_ℝ := by
  simp only [AInnerVec.inner_eq, aInner_def, forwardOpA_apply_val, forwardOp_apply, apply_spdInv]
  exact hEp u.val (fun h ↦ hu (AInnerVec.ext h))

/-- Relative residual `ρ(x) = ‖r(x)‖_{A⁻¹} / ‖x‖_A`. -/
def relRes (A E : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) : ℝ :=
  aInvNorm A hAp (resVec A E x) / aNorm A x
theorem relRes_def (A E : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    relRes A E hAp x = aInvNorm A hAp (resVec A E x) / aNorm A x := by rfl
theorem relRes_nonneg (A E : V →ₗ[ℝ] V) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    0 ≤ relRes A E hAp x := div_nonneg (aInvNorm_nonneg A hAp _) (aNorm_nonneg A _)

/-- Forward Rayleigh quotient identity `μ_B(x) = λ(x)⁻¹`. -/
theorem rayleighMu_forwardOpA_eq_inv_rayleighLambda {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : V) :
    rayleighMu (forwardOpA A E hAs hAp) (aInnerEquiv A hAs hAp x) =
      (rayleighLambda A E x)⁻¹ := by
  rw [rayleighMu_def, rayleighLambda_def, AInnerVec.inner_eq, AInnerVec.inner_eq, aInner_def,
    aInner_def, forwardOpA_apply_val, forwardOp_apply, aInnerEquiv_apply_val, apply_spdInv, inv_div]

/-- Exact forward-iteration rewriting `Ψ(x, ω) = x + μ(x)⁻¹ • (ω • A)(B x - μ(x) • x)`. -/
theorem pinvitStep_eq_forwardStep {A E : V →ₗ[ℝ] V}
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {x : V} (hx : x ≠ 0) (ω : ℝ) :
    let μ := (rayleighLambda A E x)⁻¹
    pinvitStep A E x ω = x + μ⁻¹ • (ω • A) (forwardOp A E hAp x - μ • x) := by
  intro μ
  have hlam_ne : rayleighLambda A E x ≠ 0 := ne_of_gt (rayleighLambda_pos hAp hEp hx)
  rw [pinvitStep_def, resVec_def, LinearMap.smul_apply, map_sub, map_smul, forwardOp_apply,
    apply_spdInv]
  simp only [μ, inv_inv]
  rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_comm ω, mul_right_comm, mul_inv_cancel₀ hlam_ne, one_mul]; abel

/-- Exact identity relating the forward residual and dual-norm residual:
`‖r_B(x)‖_A / (μ(x) ‖x‖_A) = ‖r(x)‖_{A⁻¹} / ‖x‖_A`. -/
theorem resNorm_forwardOpA_div_rayleighMu_eq {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ) {x : V} (hx : x ≠ 0) :
    resNorm (forwardOpA A E hAs hAp) (aInnerEquiv A hAs hAp x) /
        rayleighMu (forwardOpA A E hAs hAp) (aInnerEquiv A hAs hAp x) =
      relRes A E hAp x := by
  have hlam_pos : 0 < rayleighLambda A E x := rayleighLambda_pos hAp hEp hx
  have hμ_pos : 0 < (rayleighLambda A E x)⁻¹ := inv_pos.mpr hlam_pos
  have hvec : (forwardOpA A E hAs hAp (aInnerEquiv A hAs hAp x) -
      rayleighMu (forwardOpA A E hAs hAp) (aInnerEquiv A hAs hAp x) •
        aInnerEquiv A hAs hAp x).val =
      (-(rayleighLambda A E x)⁻¹) • spdInv A hAp (resVec A E x) := by
    rw [AInnerVec.val_sub, AInnerVec.val_smul, forwardOpA_apply_val, aInnerEquiv_apply_val,
      forwardOp_apply, rayleighMu_forwardOpA_eq_inv_rayleighLambda, resVec_def, map_sub, map_smul,
      spdInv_apply, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ (ne_of_gt hlam_pos),
      neg_one_smul, sub_neg_eq_add, neg_smul, add_comm, ← sub_eq_add_neg]
  rw [resNorm_def, relRes_def, AInnerVec.norm_eq, AInnerVec.norm_eq, aInnerEquiv_apply_val, hvec,
    rayleighMu_forwardOpA_eq_inv_rayleighLambda, aNorm_smul hAs hAp, abs_neg,
    abs_of_pos hμ_pos, aNorm_spdInv, div_div, mul_comm (aNorm A x), ← div_div,
    mul_div_cancel_left₀ _ (ne_of_gt hμ_pos)]

/-- Lift a linear operator `T : V →ₗ[ℝ] V` to a continuous linear operator on `AInnerVec`. -/
def toAInnerCLM (A : V →ₗ[ℝ] V) (hAs : A.IsSymmetric)
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (T : V →ₗ[ℝ] V) :
    AInnerVec A hAs hAp →L[ℝ] AInnerVec A hAs hAp :=
  ((aInnerEquiv A hAs hAp).toLinearMap.comp
    (T.comp (aInnerEquiv A hAs hAp).symm.toLinearMap)).toContinuousLinearMap
@[simp] theorem toAInnerCLM_apply_val (A : V →ₗ[ℝ] V) (hAs : A.IsSymmetric)
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (T : V →ₗ[ℝ] V) (u : AInnerVec A hAs hAp) :
    (toAInnerCLM A hAs hAp T u).val = T u.val := by rfl

private theorem isSymmetric_eigenbasis_coords {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W} (hBs : B.IsSymmetric) :
    let n := Module.finrank ℝ W
    let eb := hBs.eigenvectorBasis (rfl : Module.finrank ℝ W = n)
    let ev := hBs.eigenvalues (rfl : Module.finrank ℝ W = n)
    (∀ i : Fin n, B (eb i) = ev i • eb i) ∧ (∀ i : Fin n, (eb i : W) ≠ 0) ∧
      (∀ (u : W) (i : Fin n), eb.repr (B u) i = ev i * eb.repr u i) ∧
      (∀ u : W, ‖u‖ ^ 2 = ∑ i : Fin n, (eb.repr u i) ^ 2) ∧
      (∀ u : W, ⟪B u, u⟫_ℝ = ∑ i : Fin n, ev i * (eb.repr u i) ^ 2) := by
  intro n eb ev
  have happ : ∀ i : Fin n, B (eb i) = ev i • eb i := fun i ↦ by simp [eb, ev]
  have hne : ∀ i : Fin n, (eb i : W) ≠ 0 := fun i h ↦ by
    have h1 := eb.orthonormal.1 i; rw [h, norm_zero] at h1; norm_num at h1
  have hrepr : ∀ (u : W) (i : Fin n), eb.repr (B u) i = ev i * eb.repr u i := fun u i ↦ by
    rw [eb.repr_apply_apply, ← hBs, happ i, real_inner_smul_left, ← eb.repr_apply_apply]
  have hnorm : ∀ u : W, ‖u‖ ^ 2 = ∑ i : Fin n, (eb.repr u i) ^ 2 := fun u ↦ by
    have h := eb.repr.norm_map u; rw [EuclideanSpace.norm_eq] at h
    rw [← h, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hinner : ∀ u : W, ⟪B u, u⟫_ℝ = ∑ i : Fin n, ev i * (eb.repr u i) ^ 2 := fun u ↦ by
    have h := eb.repr.inner_map_map (B u) u; rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h]; exact Finset.sum_congr rfl fun i _ ↦ by rw [star_trivial, hrepr u i]; ring
  exact ⟨happ, hne, hrepr, hnorm, hinner⟩

/-- Spectral operator-norm identity `‖I - ω A‖_A = ‖I - ω A‖`. -/
theorem aNorm_id_sub_smul_eq_norm {A : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (ω : ℝ) :
    ‖toAInnerCLM A hAs hAp (LinearMap.id - ω • A)‖ =
      ‖(LinearMap.id - ω • A).toContinuousLinearMap‖ := by
  let T : V →ₗ[ℝ] V := LinearMap.id - ω • A
  let TA := toAInnerCLM A hAs hAp T; let TV := T.toContinuousLinearMap
  let n := Module.finrank ℝ V
  let eb := hAs.eigenvectorBasis (rfl : Module.finrank ℝ V = n)
  let ev := hAs.eigenvalues (rfl : Module.finrank ℝ V = n)
  obtain ⟨happ, heb_ne, hreprA, hnorm_sq, hinnerA⟩ := isSymmetric_eigenbasis_coords hAs
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ by
    have hpos := hAp (eb i) (heb_ne i)
    rwa [happ i, real_inner_smul_left, real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow,
      mul_one] at hpos
  have hTeb : ∀ i : Fin n, T (eb i) = (1 - ω * ev i) • eb i := fun i ↦ by
    dsimp only [T]; rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, happ i,
      smul_smul, sub_smul, one_smul]
  have hrepr_T : ∀ (x : V) (i : Fin n), eb.repr (T x) i = (1 - ω * ev i) * eb.repr x i := fun x i ↦
    by dsimp only [T]; rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub,
         map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hreprA x i]; ring
  have hbound_iff : ∀ C : ℝ, 0 ≤ C → ((‖TA‖ ≤ C) ↔ (‖TV‖ ≤ C)) := fun C hC ↦ by
    have hsq_of : (∀ i : Fin n, |1 - ω * ev i| ≤ C) → ∀ i : Fin n, (1 - ω * ev i) ^ 2 ≤ C ^ 2 :=
      fun hall i ↦ by rw [← sq_abs (1 - ω * ev i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hall i) 2
    have hA_iff : ‖TA‖ ≤ C ↔ ∀ i : Fin n, |1 - ω * ev i| ≤ C := ⟨fun hTA i ↦ by
      have hle := le_trans (ContinuousLinearMap.le_opNorm TA (aInnerEquiv A hAs hAp (eb i)))
        (mul_le_mul_of_nonneg_right hTA (norm_nonneg _))
      rw [AInnerVec.norm_eq, AInnerVec.norm_eq, toAInnerCLM_apply_val, aInnerEquiv_apply_val,
        hTeb, aNorm_smul hAs hAp] at hle
      exact le_of_mul_le_mul_right hle (aNorm_pos hAp (heb_ne i)), fun hall ↦
      ContinuousLinearMap.opNorm_le_bound TA hC fun u ↦ by
        rw [AInnerVec.norm_eq, AInnerVec.norm_eq, toAInnerCLM_apply_val]
        refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC (aNorm_nonneg A u.val)) ?_
        rw [← pow_two, ← pow_two, mul_pow, aNorm_sq hAp, aNorm_sq hAp, hinnerA, hinnerA,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [hrepr_T, mul_pow]
        nlinarith [hsq_of hall i, mul_nonneg (le_of_lt (hev_pos i)) (sq_nonneg (eb.repr u.val i))]⟩
    have hV_iff : ‖TV‖ ≤ C ↔ ∀ i : Fin n, |1 - ω * ev i| ≤ C := ⟨fun hTV i ↦ by
      have hle := le_trans (ContinuousLinearMap.le_opNorm TV (eb i))
        (mul_le_mul_of_nonneg_right hTV (norm_nonneg _))
      change ‖T (eb i)‖ ≤ C * ‖(eb i : V)‖ at hle
      rwa [hTeb, norm_smul, Real.norm_eq_abs, eb.orthonormal.1 i, mul_one, mul_one] at hle,
      fun hall ↦ ContinuousLinearMap.opNorm_le_bound TV hC fun x ↦ by
        change ‖T x‖ ≤ C * ‖x‖
        refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC (norm_nonneg x)) ?_
        rw [← pow_two, ← pow_two, mul_pow, hnorm_sq (T x), hnorm_sq x, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hrepr_T, mul_pow]; nlinarith [hsq_of hall i, sq_nonneg (eb.repr x i)]⟩
    exact hA_iff.trans hV_iff.symm
  exact le_antisymm ((hbound_iff ‖TV‖ (norm_nonneg TV)).mpr le_rfl)
    ((hbound_iff ‖TA‖ (norm_nonneg TA)).mp le_rfl)

end FiniteDim

/-! #### Spectral equivalence norm comparisons -/

theorem aNorm_ge_of_specEquiv {A : V →ₗ[ℝ] V} {c : ℝ} (hc : c < 1)
    (hlow : ∀ x : V, (1 - c) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (x : V) :
    Real.sqrt (1 - c) * ‖x‖ ≤ aNorm A x := by
  rw [aNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (hlow x)

theorem aNorm_le_of_specEquiv {A : V →ₗ[ℝ] V} {c : ℝ} (hc : -1 ≤ c)
    (hup : ∀ x : V, ⟪A x, x⟫_ℝ ≤ (1 + c) * ‖x‖ ^ 2) (x : V) :
    aNorm A x ≤ Real.sqrt (1 + c) * ‖x‖ := by
  rw [aNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt (hup x)

theorem norm_le_aInvNorm_of_specEquiv [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {c : ℝ} (hc : -1 ≤ c)
    (hup : ∀ x : V, ⟪A x, x⟫_ℝ ≤ (1 + c) * ‖x‖ ^ 2) (x : V) :
    ‖x‖ ≤ Real.sqrt (1 + c) * aInvNorm A hAp x := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (aInvNorm_nonneg A hAp 0)
  · have hcs := abs_aInner_le_aNorm_mul_aNorm hAs hAp (spdInv A hAp x) x
    rw [aInner_def, apply_spdInv, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
      aNorm_spdInv] at hcs
    have hle := le_trans hcs (mul_le_mul_of_nonneg_left (aNorm_le_of_specEquiv hc hup x)
      (aInvNorm_nonneg A hAp x))
    nlinarith [norm_pos_iff.mpr hx]

theorem aInvNorm_le_norm_of_specEquiv [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {c : ℝ} (hc : c < 1)
    (hlow : ∀ x : V, (1 - c) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (x : V) :
    aInvNorm A hAp x ≤ (Real.sqrt (1 - c))⁻¹ * ‖x‖ := by
  have hspos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr (by linarith)
  rw [← inv_mul_cancel_left₀ (ne_of_gt hspos) (aInvNorm A hAp x)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hspos))
  by_cases h0 : aInvNorm A hAp x = 0
  · rw [h0, mul_zero]; exact norm_nonneg x
  · have hpos : 0 < aInvNorm A hAp x := lt_of_le_of_ne (aInvNorm_nonneg A hAp x) (Ne.symm h0)
    have hnn : 0 ≤ ⟪spdInv A hAp x, x⟫_ℝ := by
      have h := inner_self_nonneg_of_pos hAp (spdInv A hAp x)
      rwa [apply_spdInv, real_inner_comm] at h
    have hsq : aInvNorm A hAp x ^ 2 ≤ ‖spdInv A hAp x‖ * ‖x‖ := by
      rw [aInvNorm_def, Real.sq_sqrt hnn]
      exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    have hlow' := aNorm_ge_of_specEquiv hc hlow (spdInv A hAp x); rw [aNorm_spdInv] at hlow'
    nlinarith [mul_le_mul_of_nonneg_left hsq (le_of_lt hspos),
      mul_le_mul_of_nonneg_right hlow' (norm_nonneg x)]

theorem aNorm_le_aInvNorm_of_specEquiv [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {c : ℝ} (hc : -1 ≤ c)
    (hup : ∀ x : V, ⟪A x, x⟫_ℝ ≤ (1 + c) * ‖x‖ ^ 2) (x : V) :
    aNorm A x ≤ (1 + c) * aInvNorm A hAp x := by
  have h1 := aNorm_le_of_specEquiv hc hup x
  have h2 := mul_le_mul_of_nonneg_left (norm_le_aInvNorm_of_specEquiv hAs hAp hc hup x)
    (Real.sqrt_nonneg (1 + c))
  rw [← mul_assoc, Real.mul_self_sqrt (by linarith)] at h2
  exact le_trans h1 h2

/-! ### 2. Perturbed Rayleigh-quotient ratio bound (`perturbedq`) -/

/-- Perturbed Rayleigh-quotient contraction ratio bound: if `lam_k ≤ lam_y ≤ lam_x < lam_k1`,
`t ∈ [0, 1]`, `lam_z ≤ (1 - t) lam_y + t lam_x`, and
`(lam_y - lam_k) / (lam_k1 - lam_y) ≤ q² (lam_x - lam_k) / (lam_k1 - lam_x)` with `q ∈ [0, 1)`,
then `(lam_z - lam_k) / (lam_k1 - lam_z) ≤ ((1 - t) q² + t) (lam_x - lam_k) / (lam_k1 - lam_x)`. -/
theorem rayleigh_ratio_perturbed_le {lam_k lam_k1 lam_x lam_y lam_z t q : ℝ}
    (hky : lam_k ≤ lam_y) (hyx : lam_y ≤ lam_x) (hxk1 : lam_x < lam_k1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : lam_z ≤ (1 - t) * lam_y + t * lam_x)
    (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hred : (lam_y - lam_k) / (lam_k1 - lam_y) ≤ q ^ 2 * ((lam_x - lam_k) / (lam_k1 - lam_x))) :
    (lam_z - lam_k) / (lam_k1 - lam_z) ≤
      ((1 - t) * q ^ 2 + t) * ((lam_x - lam_k) / (lam_k1 - lam_x)) := by
  set m := (1 - t) * lam_y + t * lam_x
  set a := lam_y - lam_k; set b := lam_x - lam_k; set c := lam_k1 - lam_y; set d := lam_k1 - lam_x
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hd : 0 < d := sub_pos.mpr hxk1; have hc : 0 < c := by linarith
  have hmk1 : 0 < lam_k1 - m := by
    rw [show lam_k1 - m = (1 - t) * c + t * d by dsimp [m, c, d]; ring]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hc
    · nlinarith
  have hmono : (lam_z - lam_k) / (lam_k1 - lam_z) ≤ (m - lam_k) / (lam_k1 - m) := by
    rw [div_le_div_iff₀ (by linarith) hmk1]
    nlinarith [show (m - lam_k) * (lam_k1 - lam_z) - (lam_z - lam_k) * (lam_k1 - m) =
      (m - lam_z) * (lam_k1 - lam_k) by ring, sub_nonneg.mpr hz]
  have had : a * d ≤ q ^ 2 * b * c := by
    have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hred) (le_of_lt hd)
    have h2 : q ^ 2 * (b / d) * c * d = q ^ 2 * b * c := by field_simp [ne_of_gt hd]
    linarith
  have hkey2 : q ^ 2 * (1 - t) * c + t * d ≤ ((1 - t) * q ^ 2 + t) * ((1 - t) * c + t * d) := by
    have hnn : 0 ≤ t * (1 - t) * (1 - q ^ 2) * (c - d) :=
      mul_nonneg (mul_nonneg (mul_nonneg ht.1 h1t) (by nlinarith [hq.1, hq.2])) (by linarith)
    linarith [show ((1 - t) * q ^ 2 + t) * ((1 - t) * c + t * d) - (q ^ 2 * (1 - t) * c + t * d) =
      t * (1 - t) * (1 - q ^ 2) * (c - d) by ring]
  have habcd : ((1 - t) * a + t * b) / ((1 - t) * c + t * d) ≤
      ((1 - t) * q ^ 2 + t) * (b / d) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < (1 - t) * c + t * d) hd]
    nlinarith [mul_le_mul_of_nonneg_left had h1t,
      mul_le_mul_of_nonneg_right hkey2 (by linarith : 0 ≤ b)]
  exact le_trans hmono (by
    rwa [show m - lam_k = (1 - t) * a + t * b by dsimp [m, a, b]; ring,
      show lam_k1 - m = (1 - t) * c + t * d by dsimp [m, c, d]; ring])

/-! ### 3. One-step convergence of inexact PINVIT (`thm:conv`) -/

/-- Convergence factor `q(ε, lam_k, lam_k1) = 1 - (1 - ε)(1 - lam_k / lam_k1)`. -/
def convRateQ (ε lam_k lam_k1 : ℝ) : ℝ := 1 - (1 - ε) * (1 - lam_k / lam_k1)
theorem convRateQ_def (ε lam_k lam_k1 : ℝ) :
    convRateQ ε lam_k lam_k1 = 1 - (1 - ε) * (1 - lam_k / lam_k1) := by rfl

theorem convRateQ_mem_Ioo {ε lam_k lam_k1 : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hlamk : 0 < lam_k) (hgap : lam_k < lam_k1) :
    convRateQ ε lam_k lam_k1 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [convRateQ_def]
  have hrat : 0 < lam_k / lam_k1 ∧ lam_k / lam_k1 < 1 :=
    ⟨div_pos hlamk (lt_trans hlamk hgap), (div_lt_one (lt_trans hlamk hgap)).mpr hgap⟩
  exact ⟨by nlinarith [hε.1, hε.2, hrat.1, hrat.2], by nlinarith [hε.2, hrat.2]⟩

private theorem sproc_eps_zero_identity {a b μ c e β₀ : ℝ}
    (hab : a ≠ b) (hμb : μ ≠ b) (ha : a ≠ 0)
    (h1R : 1 + (b / a) ^ 2 * (a - μ) / (μ - b) ≠ 0)
    (hc : c = (a + ((b / a) ^ 2 * (a - μ) / (μ - b)) * b) /
      (1 + (b / a) ^ 2 * (a - μ) / (μ - b)))
    (hβ₀ : β₀ = ((a - c) * a ^ 2 - (b - c) * b ^ 2) / (a - b)) :
    (e - c) * e ^ 2 - β₀ * (e - μ) = (e - a) * (e - b) * (e + (a + b - c)) := by
  have hden : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hden2 : μ - b ≠ 0 := sub_ne_zero.mpr hμb
  set R₀ := (b / a) ^ 2 * (a - μ) / (μ - b)
  have hR_eq : (a - c) * (μ - b) = (b / a) ^ 2 * (a - μ) * (c - b) := by
    rw [show a - c = R₀ * (a - b) / (1 + R₀) by rw [hc]; field_simp [h1R]; ring,
      show c - b = (a - b) / (1 + R₀) by rw [hc]; field_simp [h1R]; ring]
    dsimp only [R₀]; field_simp [hden2, h1R]
  have hlin : (a - b) * ((e - c) * e ^ 2 - β₀ * (e - μ) - (e - a) * (e - b) * (e + (a + b - c))) =
      (a - c) * a ^ 2 * (μ - b) + (b - c) * b ^ 2 * (a - μ) := by
    rw [hβ₀]; field_simp [hden]; ring
  have hzero : (a - c) * a ^ 2 * (μ - b) + (b - c) * b ^ 2 * (a - μ) = 0 := by
    have hmul := congrArg (· * a ^ 2) hR_eq; rw [div_pow] at hmul; field_simp [ha] at hmul; linarith
  rw [hzero] at hlin; exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hden)

private theorem sproc_eps_pos_identity {a b μ ε e q R c d β Lμ r : ℝ}
    (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) (hμb : μ ≠ b) (hε : ε ≠ 0) (hε1 : 1 - ε ^ 2 ≠ 0)
    (hq : q ≠ 0) (h1R : 1 + R ≠ 0) (he : e + d ≠ 0) (had : a + d ≠ 0) (hbd : b + d ≠ 0)
    (hq_def : q = ε + (1 - ε) * (b / a)) (hR_def : R = q ^ 2 * (a - μ) / (μ - b))
    (hc_def : c = (a + R * b) / (1 + R)) (hd_def : d = (1 - ε) / ε * b)
    (hβ_def : β = (((a - c) * a ^ 2 / (a + d) - ε ^ 2 * (a - μ) ^ 2) -
      ((b - c) * b ^ 2 / (b + d) - ε ^ 2 * (b - μ) ^ 2)) / (a - b))
    (hLμ_def : Lμ = ε ^ 2 * (a - μ) ^ 2 * (1 - q ^ 2) / (1 + R))
    (hr_def : r = d * ε * ((a - c) / q + (c - b) - ε * (a - b)) / ((1 - ε ^ 2) * (a - b))) :
    (e + d) * (((e - c) * e ^ 2 / (e + d) - ε ^ 2 * (e - μ) ^ 2) - β * (e - μ)) =
      (e + d) * Lμ + (1 - ε ^ 2) * (e - a) * (e - b) * (e + r) := by
  let g : ℝ → ℝ := fun x ↦ (x - c) * x ^ 2 / (x + d) - ε ^ 2 * (x - μ) ^ 2
  have hden : a - b ≠ 0 := sub_ne_zero.mpr hab; have hden2 : μ - b ≠ 0 := sub_ne_zero.mpr hμb
  have hga : g a = ε * (a - c) * a / q - ε ^ 2 * (a - μ) ^ 2 := by
    dsimp only [g]; rw [show a + d = q * a / ε by rw [hd_def, hq_def]; field_simp [ha, hε]]
    field_simp [ha, hε, hq]
  have hgb : g b = ε * (b - c) * b - ε ^ 2 * (b - μ) ^ 2 := by
    dsimp only [g]; rw [show b + d = b / ε by rw [hd_def]; field_simp [hε]; ring]
    field_simp [hb, hε]
  have hac : a - c = R * (a - b) / (1 + R) := by rw [hc_def]; field_simp [h1R]; ring
  have hcb : c - b = (a - b) / (1 + R) := by rw [hc_def]; field_simp [h1R]; ring
  have haqb : a * q - b = ε * (a - b) := by rw [hq_def]; field_simp [ha]; ring
  have hval_a : g a - β * (a - μ) = Lμ := by
    have hrew : (a - b) * (g a - β * (a - μ)) = (μ - b) * g a + (a - μ) * g b := by
      rw [hβ_def]; dsimp only [g]; field_simp [hden]; ring
    have hD_eq : 1 + R = (μ - b + q ^ 2 * (a - μ)) / (μ - b) := by rw [hR_def]; field_simp [hden2]
    have hD : μ - b + q ^ 2 * (a - μ) ≠ 0 := fun h0 ↦ h1R (by rw [hD_eq, h0, zero_div])
    have h1 : (μ - b) * (ε * (a - c) * a / q) + (a - μ) * (ε * (b - c) * b) =
        ε * (a - b) * (a - μ) * (a * q - b) / (1 + R) := by
      rw [hac, show b - c = -(c - b) by ring, hcb, hD_eq, hR_def]; field_simp [hden2, hD, hq]; ring
    have hsum : (μ - b) * g a + (a - μ) * g b =
        ε * (a - b) * (a - μ) * (a * q - b) / (1 + R) -
          ε ^ 2 * (a - μ) * (μ - b) * (a - b) := by rw [hga, hgb]; linear_combination h1
    have hcalc : (μ - b) * g a + (a - μ) * g b = (a - b) * Lμ := by
      rw [hsum, haqb, hLμ_def]; apply mul_right_cancel₀ h1R
      have hμb1R : (μ - b) * (1 + R) = (μ - b) + q ^ 2 * (a - μ) := by
        rw [hR_def]; field_simp [hden2]
      rw [sub_mul, div_mul_cancel₀ _ h1R, mul_div_assoc', div_mul_cancel₀ _ h1R]
      linear_combination -ε ^ 2 * (a - μ) * (a - b) * hμb1R
    exact mul_left_cancel₀ hden (hrew.trans hcalc)
  have hval_b : g b - β * (b - μ) = Lμ := by
    have : (g b - β * (b - μ)) - (g a - β * (a - μ)) = 0 := by
      rw [hβ_def]; dsimp only [g]; field_simp [hden]; ring
    linarith
  have hcoeff2 : -c + 2 * ε ^ 2 * μ - ε ^ 2 * d - β = (1 - ε ^ 2) * (r - a - b) := by
    have hβ_eq : β = (ε * (a - c) * a / q + ε * (c - b) * b) / (a - b) -
        ε ^ 2 * (a + b - 2 * μ) := by
      rw [hβ_def, show (a - c) * a ^ 2 / (a + d) - ε ^ 2 * (a - μ) ^ 2 = g a from rfl,
        show (b - c) * b ^ 2 / (b + d) - ε ^ 2 * (b - μ) ^ 2 = g b from rfl, hga, hgb]
      field_simp [hden, hq]; ring
    have hεa : ε * a + (1 - ε) * b ≠ 0 := by
      rw [show ε * a + (1 - ε) * b = a * q by linarith [haqb]]; exact mul_ne_zero ha hq
    rw [hβ_eq, hr_def, show d * ε = (1 - ε) * b by rw [hd_def]; field_simp [hε],
      show ε ^ 2 * d = ε * (1 - ε) * b by rw [hd_def]; field_simp [hε], hq_def]
    field_simp [hden, hε1, ha, hεa]; ring
  let Q : ℝ → ℝ := fun x ↦ (x - c) * x ^ 2 -
    (x + d) * (ε ^ 2 * (x - μ) ^ 2 + β * (x - μ) + Lμ) -
    (1 - ε ^ 2) * (x - a) * (x - b) * (x + r)
  have hQa : Q a = 0 := by
    dsimp only [Q]; rw [show (a - c) * a ^ 2 = (a + d) * (g a + ε ^ 2 * (a - μ) ^ 2) by
      dsimp only [g]; field_simp [had]; ring]; linear_combination (a + d) * hval_a
  have hQb : Q b = 0 := by
    dsimp only [Q]; rw [show (b - c) * b ^ 2 = (b + d) * (g b + ε ^ 2 * (b - μ) ^ 2) by
      dsimp only [g]; field_simp [hbd]; ring]; linear_combination (b + d) * hval_b
  have hQe : Q e = 0 := by
    have hlin : (a - b) * Q e = (e - b) * Q a + (a - e) * Q b := by
      dsimp only [Q]; linear_combination (a - b) * (e - a) * (e - b) * hcoeff2
    rw [hQa, hQb, mul_zero, mul_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hden
  have hge : (e + d) * g e = (e - c) * e ^ 2 - (e + d) * (ε ^ 2 * (e - μ) ^ 2) := by
    dsimp only [g]; field_simp [he]
  dsimp only [g, Q] at hge hQe; linarith

private theorem sproc_complete_square {e c lam v w : ℝ} (hpos : 0 < e - c + lam) :
    (e - c) * lam / (e - c + lam) * v ^ 2 ≤ (e - c) * (v + w) ^ 2 + lam * w ^ 2 := by
  have hid : (e - c) * (v + w) ^ 2 + lam * w ^ 2 - (e - c) * lam / (e - c + lam) * v ^ 2 =
      (e - c + lam) * (w + (e - c) / (e - c + lam) * v) ^ 2 := by
    field_simp [ne_of_gt hpos]; ring
  nlinarith [mul_nonneg (le_of_lt hpos) (sq_nonneg (w + (e - c) / (e - c + lam) * v))]

/-- Self-contained Knyazev–Neymeyr / Rohwedder one-step convergence bound in the forward setting
on any finite-dimensional real inner product space `W`. -/
theorem forward_pinvit_one_step_conv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W}
    (hBs : B.IsSymmetric) (hBp : ∀ u ≠ 0, 0 < ⟪B u, u⟫_ℝ)
    {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hgap : ∀ (μ : ℝ) (v : W), v ≠ 0 → B v = μ • v → μ ≤ b ∨ a ≤ μ)
    {x w : W} (hx : x ≠ 0) (hμ_low : b < rayleighMu B x) (hμ_high : rayleighMu B x ≤ a)
    {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hw : ‖w‖ ≤ ε * ‖B x - rayleighMu B x • x‖) :
    let y := B x + w; let q := 1 - (1 - ε) * (1 - b / a)
    y ≠ 0 ∧ (a < rayleighMu B y ∨
      (b < rayleighMu B y ∧ rayleighMu B y ≤ a ∧
        (a - rayleighMu B y) / (rayleighMu B y - b) ≤
          q ^ 2 * ((a - rayleighMu B x) / (rayleighMu B x - b)))) := by
  intro y q
  have ha : 0 < a := lt_trans hb hba; set μ := rayleighMu B x
  have hq_eq : q = ε + (1 - ε) * (b / a) := by dsimp [q]; ring
  have hq_pos : 0 < q := by rw [hq_eq]; nlinarith [div_pos hb ha, hε.1, hε.2]
  have hq_lt1 : q < 1 := by dsimp [q]; nlinarith [(div_lt_one ha).mpr hba, hε.2]
  set R := q ^ 2 * (a - μ) / (μ - b)
  have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hμ_high))
    (le_of_lt (sub_pos.mpr hμ_low))
  have h1R_pos : 0 < 1 + R := by linarith
  set c := (a + R * b) / (1 + R)
  have hcb_pos : 0 < c - b := by
    rw [show c - b = (a - b) / (1 + R) by dsimp [c]; field_simp [ne_of_gt h1R_pos]; ring]
    exact div_pos (sub_pos.mpr hba) h1R_pos
  have hac_nn : 0 ≤ a - c := by
    rw [show a - c = R * (a - b) / (1 + R) by dsimp [c]; field_simp [ne_of_gt h1R_pos]; ring]
    exact div_nonneg (mul_nonneg hR_nn (sub_nonneg.mpr (le_of_lt hba))) (le_of_lt h1R_pos)
  let n := Module.finrank ℝ W; let eb := hBs.eigenvectorBasis (rfl : Module.finrank ℝ W = n)
  let ev := hBs.eigenvalues (rfl : Module.finrank ℝ W = n)
  obtain ⟨happ, heb_ne, hrepr_B, hnorm_sq, hinner_B⟩ := isSymmetric_eigenbasis_coords hBs
  let xr : Fin n → ℝ := fun i ↦ eb.repr x i; let wr : Fin n → ℝ := fun i ↦ eb.repr w i
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ by
    have hpos := hBp (eb i) (heb_ne i)
    rwa [happ i, real_inner_smul_left, real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow,
      mul_one] at hpos
  have hev_gap : ∀ i : Fin n, 0 ≤ (ev i - a) * (ev i - b) := fun i ↦ by
    rcases hgap (ev i) (eb i) (heb_ne i) (happ i) with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have hsum_orth : ∑ i : Fin n, (ev i - μ) * (xr i) ^ 2 = 0 := by
    rw [show ∑ i : Fin n, (ev i - μ) * (xr i) ^ 2 =
        (∑ i : Fin n, ev i * (xr i) ^ 2) - μ * (∑ i : Fin n, (xr i) ^ 2) by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      ← hinner_B x, ← hnorm_sq x, rayleighMu_mul_norm_sq B hx, sub_self]
  have hy_ne : y ≠ 0 := by
    have horth : ⟪x, B x - μ • x⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        rayleighMu_mul_norm_sq B hx, sub_self]
    have hBx_sq : ‖B x‖ ^ 2 = μ ^ 2 * ‖x‖ ^ 2 + ‖B x - μ • x‖ ^ 2 := by
      conv_lhs => rw [show B x = μ • x + (B x - μ • x) by abel]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, horth]; ring
    have hw_lt : ‖w‖ < ‖B x‖ := by
      have h1 : ‖w‖ ≤ ‖B x - μ • x‖ := le_trans hw (by nlinarith [hε.2, norm_nonneg (B x - μ • x)])
      have h2 := mul_pos (sq_pos_of_pos (lt_trans hb hμ_low)) (sq_pos_of_pos (norm_pos_iff.mpr hx))
      nlinarith [norm_nonneg w, norm_nonneg (B x), norm_nonneg (B x - μ • x)]
    intro hy0; rw [eq_neg_of_add_eq_zero_left hy0, norm_neg] at hw_lt; exact lt_irrefl _ hw_lt
  have hBy_ge : c * ‖y‖ ^ 2 ≤ ⟪B y, y⟫_ℝ := by
    suffices hnn : 0 ≤ ∑ i : Fin n, (ev i - c) * (ev i * xr i + wr i) ^ 2 by
      have hquad_y : ⟪B y, y⟫_ℝ - c * ‖y‖ ^ 2 =
          ∑ i : Fin n, (ev i - c) * (ev i * xr i + wr i) ^ 2 := by
        rw [hinner_B y, hnorm_sq y, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show eb.repr y i = ev i * xr i + wr i by
          change eb.repr (B x + w) i = _; rw [map_add, PiLp.add_apply, hrepr_B]]; ring
      linarith
    rcases eq_or_lt_of_le hε.1 with hε0 | hε_pos
    · have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm (by simpa [← hε0] using hw) (norm_nonneg w))
      have hq0 : q = b / a := by rw [hq_eq, ← hε0]; ring
      set β₀ := ((a - c) * a ^ 2 - (b - c) * b ^ 2) / (a - b)
      rw [show ∑ i : Fin n, (ev i - c) * (ev i * xr i + wr i) ^ 2 =
          ∑ i : Fin n, ((ev i - c) * (ev i) ^ 2 - β₀ * (ev i - μ)) * (xr i) ^ 2 by
        rw [show (∑ i : Fin n, ((ev i - c) * (ev i) ^ 2 - β₀ * (ev i - μ)) * (xr i) ^ 2) =
            (∑ i : Fin n, (ev i - c) * (ev i * xr i) ^ 2) -
              β₀ * (∑ i : Fin n, (ev i - μ) * (xr i) ^ 2) by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring, hsum_orth, mul_zero, sub_zero]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [wr]; rw [hw0, map_zero]; simp]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [sproc_eps_zero_identity (ne_of_gt hba) (ne_of_gt hμ_low) (ne_of_gt ha)
        (by rw [← hq0]; exact ne_of_gt h1R_pos) (by dsimp only [c, R]; rw [hq0]) rfl]
      exact mul_nonneg (mul_nonneg (hev_gap i) (by linarith [hev_pos i])) (sq_nonneg _)
    · set d := (1 - ε) / ε * b; set lam := c + d
      have hd_pos : 0 < d := mul_pos (div_pos (sub_pos.mpr hε.2) hε_pos) hb
      have h1ε2_pos : 0 < 1 - ε ^ 2 := by nlinarith only [hε_pos, hε.2]
      have hlam_pos : 0 < lam := by linarith only [hcb_pos, hb, hd_pos]
      let g : ℝ → ℝ := fun t ↦ (t - c) * t ^ 2 / (t + d) - ε ^ 2 * (t - μ) ^ 2
      set β := (g a - g b) / (a - b); set Lμ := ε ^ 2 * (a - μ) ^ 2 * (1 - q ^ 2) / (1 + R)
      set r := d * ε * ((a - c) / q + (c - b) - ε * (a - b)) / ((1 - ε ^ 2) * (a - b))
      have hLμ_nn : 0 ≤ Lμ := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg _))
        (by nlinarith only [hq_pos, hq_lt1])) (le_of_lt h1R_pos)
      have hr_pos : 0 < r := by
        have hinv_gt : ε < q⁻¹ := lt_trans hε.2 ((one_lt_inv₀ hq_pos).mpr hq_lt1)
        exact div_pos (mul_pos (mul_pos hd_pos hε_pos) (by
          rw [show (a - c) / q + (c - b) - ε * (a - b) =
            (a - b) * (R * (q⁻¹ - ε) + (1 - ε)) / (1 + R) by
            dsimp only [c]; field_simp [ne_of_gt h1R_pos, ne_of_gt hq_pos]; ring]
          exact div_pos (mul_pos (sub_pos.mpr hba)
            (by nlinarith only [hR_nn, sub_pos.mpr hinv_gt, sub_pos.mpr hε.2])) h1R_pos))
          (mul_pos h1ε2_pos (sub_pos.mpr hba))
      have hw_sq : ∑ i : Fin n, (wr i) ^ 2 ≤ ∑ i : Fin n, ε ^ 2 * (ev i - μ) ^ 2 * (xr i) ^ 2 := by
        rw [← hnorm_sq w, show ∑ i : Fin n, ε ^ 2 * (ev i - μ) ^ 2 * (xr i) ^ 2 =
          ε ^ 2 * ‖B x - μ • x‖ ^ 2 by
            rw [hnorm_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hrepr_B]; ring]
        have h2 := pow_le_pow_left₀ (norm_nonneg w) hw 2; rwa [mul_pow] at h2
      have hstep1 : lam * ∑ i : Fin n, g (ev i) * (xr i) ^ 2 ≤
          ∑ i : Fin n, (ev i - c) * (ev i * xr i + wr i) ^ 2 := by
        have hcs_sum : ∑ i : Fin n, (ev i - c) * lam / (ev i + d) * (ev i * xr i) ^ 2 ≤
            ∑ i : Fin n, ((ev i - c) * (ev i * xr i + wr i) ^ 2 + lam * (wr i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hed : ev i - c + lam = ev i + d := by dsimp [lam]; ring
            have h1 := sproc_complete_square (v := ev i * xr i) (w := wr i) (e := ev i) (c := c)
              (lam := lam) (by rw [hed]; exact add_pos (hev_pos i) hd_pos)
            rwa [hed] at h1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hcs_sum
        rw [show lam * ∑ i : Fin n, g (ev i) * (xr i) ^ 2 =
            (∑ i : Fin n, (ev i - c) * lam / (ev i + d) * (ev i * xr i) ^ 2) -
              lam * ∑ i : Fin n, ε ^ 2 * (ev i - μ) ^ 2 * (xr i) ^ 2 by
          dsimp only [g]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring]
        linarith only [hcs_sum, mul_le_mul_of_nonneg_left hw_sq (le_of_lt hlam_pos)]
      have hstep2 : 0 ≤ ∑ i : Fin n, g (ev i) * (xr i) ^ 2 := by
        rw [show ∑ i : Fin n, g (ev i) * (xr i) ^ 2 =
            ∑ i : Fin n, (g (ev i) - β * (ev i - μ)) * (xr i) ^ 2 by
          rw [show ∑ i : Fin n, (g (ev i) - β * (ev i - μ)) * (xr i) ^ 2 =
              (∑ i : Fin n, g (ev i) * (xr i) ^ 2) - β * ∑ i : Fin n, (ev i - μ) * (xr i) ^ 2 by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring, hsum_orth, mul_zero, sub_zero]]
        refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
        have hed_pos : 0 < ev i + d := add_pos (hev_pos i) hd_pos
        have hid := sproc_eps_pos_identity (a := a) (b := b) (μ := μ) (ε := ε) (e := ev i)
          (q := q) (R := R) (c := c) (d := d) (β := β) (Lμ := Lμ) (r := r)
          (ne_of_gt hba) (ne_of_gt ha) (ne_of_gt hb) (ne_of_gt hμ_low) (ne_of_gt hε_pos)
          (ne_of_gt h1ε2_pos) (ne_of_gt hq_pos) (ne_of_gt h1R_pos)
          (ne_of_gt hed_pos) (ne_of_gt (add_pos ha hd_pos)) (ne_of_gt (add_pos hb hd_pos))
          hq_eq rfl rfl rfl rfl rfl rfl
        exact nonneg_of_mul_nonneg_right (by
          dsimp only [g]; rw [hid, show (1 - ε ^ 2) * (ev i - a) * (ev i - b) * (ev i + r) =
            (1 - ε ^ 2) * ((ev i - a) * (ev i - b)) * (ev i + r) by ring]
          exact add_nonneg (mul_nonneg (le_of_lt hed_pos) hLμ_nn)
            (mul_nonneg (mul_nonneg (le_of_lt h1ε2_pos) (hev_gap i))
              (le_of_lt (add_pos (hev_pos i) hr_pos)))) hed_pos
      exact le_trans (mul_nonneg (le_of_lt hlam_pos) hstep2) hstep1
  have hc_le_μy : c ≤ rayleighMu B y := by
    rw [rayleighMu_def, real_inner_self_eq_norm_sq, le_div_iff₀ (by positivity)]; exact hBy_ge
  refine ⟨hy_ne, ?_⟩
  by_cases hgt : a < rayleighMu B y
  · exact Or.inl hgt
  · push Not at hgt
    refine Or.inr ⟨lt_of_lt_of_le (by linarith) hc_le_μy, hgt, ?_⟩
    have hR_eq : (a - c) / (c - b) = R := (div_eq_iff (ne_of_gt hcb_pos)).mpr
      (by dsimp only [c]; field_simp [ne_of_gt h1R_pos]; ring)
    rw [← mul_div_assoc]; change _ ≤ R
    rw [← hR_eq, div_le_div_iff₀ (by linarith : 0 < rayleighMu B y - b) hcb_pos]
    nlinarith [show (a - c) * (rayleighMu B y - b) - (a - rayleighMu B y) * (c - b) =
      (rayleighMu B y - c) * (a - b) by ring, sub_nonneg.mpr hc_le_μy, sub_pos.mpr hba]

/-- One-step convergence of perturbed PINVIT with fixed step size `ω_c` satisfying
`‖I - ω_c A‖_A ≤ ε_iter` and `‖x' - Ψ(x, ω_c)‖_A ≤ ε_num ‖r(x)‖_{A⁻¹}`, with
`ε = ε_iter + ε_num < 1`. -/
theorem pinvit_conv_fixed_step [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (hEs : E.IsSymmetric) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {lam_k lam_k1 : ℝ} (hlamk : 0 < lam_k) (hgap_lt : lam_k < lam_k1)
    (hgap : ∀ (lam : ℝ) (v : V), v ≠ 0 → A v = lam • E v → lam ≤ lam_k ∨ lam_k1 ≤ lam)
    {ω_c ε_iter ε_num : ℝ} (hεi : 0 ≤ ε_iter) (hεn : 0 ≤ ε_num) (hε_lt : ε_iter + ε_num < 1)
    (hprecond : ‖toAInnerCLM A hAs hAp (LinearMap.id - ω_c • A)‖ ≤ ε_iter)
    {x x' : V} (hx : x ≠ 0) (hlam_low : lam_k ≤ rayleighLambda A E x)
    (hlam_high : rayleighLambda A E x < lam_k1)
    (hpert : aNorm A (x' - pinvitStep A E x ω_c) ≤ ε_num * aInvNorm A hAp (resVec A E x)) :
    x' ≠ 0 ∧ (rayleighLambda A E x' < lam_k ∨
      (lam_k ≤ rayleighLambda A E x' ∧ rayleighLambda A E x' < lam_k1 ∧
        (rayleighLambda A E x' - lam_k) / (lam_k1 - rayleighLambda A E x') ≤
          convRateQ (ε_iter + ε_num) lam_k lam_k1 ^ 2 *
            ((rayleighLambda A E x - lam_k) / (lam_k1 - rayleighLambda A E x)))) := by
  let B := forwardOpA A E hAs hAp
  have hBs : B.IsSymmetric := isSymmetric_forwardOpA hAs hAp hEs
  have hBp : ∀ u ≠ 0, 0 < ⟪B u, u⟫_ℝ := fun _ hu ↦ inner_forwardOpA_pos hAs hAp hEp hu
  have hlamk1 : 0 < lam_k1 := lt_trans hlamk hgap_lt; set a := lam_k⁻¹; set b := lam_k1⁻¹
  have hBgap : ∀ (μ : ℝ) (u : AInnerVec A hAs hAp), u ≠ 0 → B u = μ • u → μ ≤ b ∨ a ≤ μ := by
    intro μ u hu hBu
    have hμ_pos : 0 < μ := pos_of_mul_pos_left
      (by have h := hBp u hu; rwa [hBu, real_inner_smul_left, real_inner_self_eq_norm_sq] at h)
      (sq_nonneg _)
    have hval := congrArg AInnerVec.val hBu
    rw [forwardOpA_apply_val, forwardOp_apply, AInnerVec.val_smul] at hval
    have hAu : A u.val = μ⁻¹ • E u.val := by
      have hEu : E u.val = μ • A u.val := by
        have := congrArg A hval; rwa [apply_spdInv, map_smul] at this
      rw [hEu, smul_smul, inv_mul_cancel₀ (ne_of_gt hμ_pos), one_smul]
    rcases hgap μ⁻¹ u.val (fun h ↦ hu (AInnerVec.ext h)) hAu with hle | hge
    · exact Or.inr (by simpa [a] using (inv_le_inv₀ hlamk (inv_pos.mpr hμ_pos)).mpr hle)
    · exact Or.inl (by simpa [b] using (inv_le_inv₀ (inv_pos.mpr hμ_pos) hlamk1).mpr hge)
  let xA := aInnerEquiv A hAs hAp x; have hxA : xA ≠ 0 := fun h ↦ hx (congrArg AInnerVec.val h)
  have hμx_eq : rayleighMu B xA = (rayleighLambda A E x)⁻¹ :=
    rayleighMu_forwardOpA_eq_inv_rayleighLambda hAs hAp x
  have hlamx_pos : 0 < rayleighLambda A E x := rayleighLambda_pos hAp hEp hx
  have hμ_pos : 0 < rayleighMu B xA := by rw [hμx_eq]; exact inv_pos.mpr hlamx_pos
  let rB := B xA - rayleighMu B xA • xA; let T := toAInnerCLM A hAs hAp (LinearMap.id - ω_c • A)
  let wA : AInnerVec A hAs hAp :=
    -(T rB) + rayleighMu B xA • aInnerEquiv A hAs hAp (x' - pinvitStep A E x ω_c)
  have hy_eq : B xA + wA = rayleighMu B xA • aInnerEquiv A hAs hAp x' := by
    apply AInnerVec.ext
    have hstep := pinvitStep_eq_forwardStep hAp hEp hx ω_c; dsimp only at hstep
    have hμ_step : rayleighMu B xA • pinvitStep A E x ω_c =
        forwardOp A E hAp x - (LinearMap.id - ω_c • A : V →ₗ[ℝ] V) rB.val := by
      rw [hstep, smul_add, smul_smul, hμx_eq, inv_inv, inv_mul_cancel₀ (ne_of_gt hlamx_pos),
        one_smul, show rB.val = forwardOp A E hAp x - (rayleighLambda A E x)⁻¹ • x by
          simp [rB, B, xA, hμx_eq], LinearMap.sub_apply, LinearMap.id_apply]; abel
    rw [show (B xA + wA).val = forwardOp A E hAp x - (LinearMap.id - ω_c • A : V →ₗ[ℝ] V) rB.val +
      rayleighMu B xA • (x' - pinvitStep A E x ω_c) by simp [wA, T, B, xA, sub_eq_add_neg]; abel,
      ← hμ_step, smul_sub, AInnerVec.val_smul, aInnerEquiv_apply_val]; abel
  have hrB_norm : ‖rB‖ = rayleighMu B xA * aInvNorm A hAp (resVec A E x) := by
    have h := resNorm_forwardOpA_div_rayleighMu_eq hAs hAp hEp hx; rw [resNorm_def, relRes_def] at h
    have hxA_pos : 0 < aNorm A x := aNorm_pos hAp hx
    change ‖rB‖ / ‖xA‖ / rayleighMu B xA = aInvNorm A hAp (resVec A E x) / aNorm A x at h
    rw [AInnerVec.norm_eq xA, aInnerEquiv_apply_val, div_div,
      div_eq_div_iff (mul_ne_zero (ne_of_gt hxA_pos) (ne_of_gt hμ_pos)) (ne_of_gt hxA_pos)] at h
    nlinarith
  have hw_bound : ‖wA‖ ≤ (ε_iter + ε_num) * ‖rB‖ := by
    have h1 : ‖wA‖ ≤ ‖T rB‖ + rayleighMu B xA * aNorm A (x' - pinvitStep A E x ω_c) := by
      simpa [wA, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hμ_pos, AInnerVec.norm_eq] using
        norm_add_le (-(T rB)) (rayleighMu B xA • aInnerEquiv A hAs hAp (x' - pinvitStep A E x ω_c))
    have h2 := le_trans (ContinuousLinearMap.le_opNorm T rB)
      (mul_le_mul_of_nonneg_right hprecond (norm_nonneg rB))
    have h3 := mul_le_mul_of_nonneg_left hpert (le_of_lt hμ_pos)
    rw [mul_left_comm, ← hrB_norm] at h3; linarith
  obtain ⟨hy_ne, hconv⟩ := forward_pinvit_one_step_conv hBs hBp (inv_pos.mpr hlamk1)
    ((inv_lt_inv₀ hlamk1 hlamk).mpr hgap_lt) hBgap hxA
    (by rw [hμx_eq]; exact (inv_lt_inv₀ hlamk1 hlamx_pos).mpr hlam_high)
    (by rw [hμx_eq]; exact (inv_le_inv₀ hlamx_pos hlamk).mpr hlam_low)
    ⟨add_nonneg hεi hεn, hε_lt⟩ hw_bound
  rw [hy_eq] at hy_ne hconv
  have hx'_ne : x' ≠ 0 := fun h0 ↦ hy_ne (by simp [h0])
  rw [rayleighMu_smul B (ne_of_gt hμ_pos), rayleighMu_forwardOpA_eq_inv_rayleighLambda,
    hμx_eq] at hconv
  have hlamx'_pos : 0 < rayleighLambda A E x' := rayleighLambda_pos hAp hEp hx'_ne
  refine ⟨hx'_ne, ?_⟩
  rcases hconv with hgt | ⟨hlow', hhigh', hrat⟩
  · exact Or.inl ((inv_lt_inv₀ hlamk hlamx'_pos).mp hgt)
  · have hlam'_low : lam_k ≤ rayleighLambda A E x' := (inv_le_inv₀ hlamx'_pos hlamk).mp hhigh'
    have hlam'_high : rayleighLambda A E x' < lam_k1 := (inv_lt_inv₀ hlamk1 hlamx'_pos).mp hlow'
    refine Or.inr ⟨hlam'_low, hlam'_high, ?_⟩
    have htr : ∀ t : ℝ, 0 < t → t ≠ lam_k1 →
        (a - t⁻¹) / (t⁻¹ - b) = (lam_k1 / lam_k) * ((t - lam_k) / (lam_k1 - t)) := fun t ht hne ↦ by
      dsimp only [a, b]
      have h2 : t⁻¹ - lam_k1⁻¹ ≠ 0 := fun h0 ↦ hne (inv_injective (sub_eq_zero.mp h0))
      field_simp [ne_of_gt hlamk, ne_of_gt hlamk1, ne_of_gt ht, sub_ne_zero.mpr (Ne.symm hne), h2]
    rw [htr (rayleighLambda A E x') hlamx'_pos (ne_of_lt hlam'_high),
      htr (rayleighLambda A E x) hlamx_pos (ne_of_lt hlam_high),
      show b / a = lam_k / lam_k1 by dsimp [a, b]; rw [inv_div_inv]] at hrat
    rw [convRateQ_def]; nlinarith [div_pos hlamk1 hlamk]

/-- Ground-state specialization of one-step fixed-step PINVIT convergence for the two lowest
generalized eigenvalues `0 < lam_1 < lam_2`. -/
theorem pinvit_conv_fixed_step_ground [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (hEs : E.IsSymmetric) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {lam_1 lam_2 : ℝ} (hlam1 : 0 < lam_1) (hgap_lt : lam_1 < lam_2)
    (hmin : ∀ v : V, v ≠ 0 → lam_1 ≤ rayleighLambda A E v)
    (hgap : ∀ (lam : ℝ) (v : V), v ≠ 0 → A v = lam • E v → lam ≤ lam_1 ∨ lam_2 ≤ lam)
    {ω_c ε_iter ε_num : ℝ} (hεi : 0 ≤ ε_iter) (hεn : 0 ≤ ε_num) (hε_lt : ε_iter + ε_num < 1)
    (hprecond : ‖toAInnerCLM A hAs hAp (LinearMap.id - ω_c • A)‖ ≤ ε_iter)
    {x x' : V} (hx : x ≠ 0) (hlam_high : rayleighLambda A E x < lam_2)
    (hpert : aNorm A (x' - pinvitStep A E x ω_c) ≤ ε_num * aInvNorm A hAp (resVec A E x)) :
    x' ≠ 0 ∧ lam_1 ≤ rayleighLambda A E x' ∧ rayleighLambda A E x' < lam_2 ∧
      (rayleighLambda A E x' - lam_1) / (lam_2 - rayleighLambda A E x') ≤
        convRateQ (ε_iter + ε_num) lam_1 lam_2 ^ 2 *
          ((rayleighLambda A E x - lam_1) / (lam_2 - rayleighLambda A E x)) := by
  obtain ⟨hx', hdisj⟩ := pinvit_conv_fixed_step hAs hAp hEs hEp hlam1 hgap_lt hgap hεi hεn hε_lt
    hprecond hx (hmin x hx) hlam_high hpert
  rcases hdisj with hlt | ⟨h1, h2, h3⟩
  · exact absurd hlt (not_lt.mpr (hmin x' hx'))
  · exact ⟨hx', h1, h2, h3⟩

/-- Modified contraction bound for an optimal step `x_star` and truncated iterate `x'` satisfying
the relaxed Rayleigh-quotient descent condition. -/
theorem pinvit_conv_optimal_step [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hAp : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ)
    (hEs : E.IsSymmetric) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {lam_k lam_k1 : ℝ} (hlamk : 0 < lam_k) (hgap_lt : lam_k < lam_k1)
    (hgap : ∀ (lam : ℝ) (v : V), v ≠ 0 → A v = lam • E v → lam ≤ lam_k ∨ lam_k1 ≤ lam)
    {ω_c ε_iter ε_num t_eig : ℝ} (hεi : 0 ≤ ε_iter) (hεn : 0 ≤ ε_num) (hε_lt : ε_iter + ε_num < 1)
    (ht : t_eig ∈ Set.Ioo (0 : ℝ) 1)
    (hprecond : ‖toAInnerCLM A hAs hAp (LinearMap.id - ω_c • A)‖ ≤ ε_iter)
    {x x_c x_star x' : V} (hx : x ≠ 0) (hlam_low : lam_k ≤ rayleighLambda A E x)
    (hlam_high : rayleighLambda A E x < lam_k1)
    (hpert : aNorm A (x_c - pinvitStep A E x ω_c) ≤ ε_num * aInvNorm A hAp (resVec A E x))
    (hopt_c : rayleighLambda A E x_star ≤ rayleighLambda A E x_c)
    (hopt_x : rayleighLambda A E x_star ≤ rayleighLambda A E x)
    (hmodq : rayleighLambda A E x' ≤
      rayleighLambda A E x_star + t_eig * (rayleighLambda A E x - rayleighLambda A E x_star)) :
    let q := convRateQ (ε_iter + ε_num) lam_k lam_k1
    let qtilde_sq := (1 - t_eig) * q ^ 2 + t_eig
    qtilde_sq ∈ Set.Ioo (q ^ 2) 1 ∧ rayleighLambda A E x' < lam_k1 ∧
      (rayleighLambda A E x' - lam_k) / (lam_k1 - rayleighLambda A E x') ≤
        qtilde_sq * ((rayleighLambda A E x - lam_k) / (lam_k1 - rayleighLambda A E x)) := by
  intro q qtilde_sq
  have hq_mem := convRateQ_mem_Ioo ⟨add_nonneg hεi hεn, hε_lt⟩ hlamk hgap_lt
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith [hq_mem.1, hq_mem.2]
  have hmodq' : rayleighLambda A E x' ≤
      (1 - t_eig) * rayleighLambda A E x_star + t_eig * rayleighLambda A E x := by linarith
  refine ⟨⟨by dsimp [qtilde_sq]; nlinarith [ht.1], by dsimp [qtilde_sq]; nlinarith [ht.2]⟩,
    by nlinarith [ht.1, ht.2], ?_⟩
  obtain ⟨_, hconv_c⟩ := pinvit_conv_fixed_step hAs hAp hEs hEp hlamk hgap_lt hgap hεi hεn hε_lt
    hprecond hx hlam_low hlam_high hpert
  by_cases hstar : lam_k ≤ rayleighLambda A E x_star
  · refine rayleigh_ratio_perturbed_le hstar hopt_x hlam_high ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      hmodq' ⟨le_of_lt hq_mem.1, hq_mem.2⟩ ?_
    rcases hconv_c with hlt | ⟨_, hchigh, hcred⟩
    · exact absurd hlt (not_lt.mpr (le_trans hstar hopt_c))
    · refine le_trans ?_ hcred; rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [show (rayleighLambda A E x_c - lam_k) * (lam_k1 - rayleighLambda A E x_star) -
        (rayleighLambda A E x_star - lam_k) * (lam_k1 - rayleighLambda A E x_c) =
        (rayleighLambda A E x_c - rayleighLambda A E x_star) * (lam_k1 - lam_k) by ring]
  · push Not at hstar
    exact rayleigh_ratio_perturbed_le le_rfl hlam_low hlam_high ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      (by nlinarith [ht.2]) ⟨le_of_lt hq_mem.1, hq_mem.2⟩ (by
        rw [sub_self, zero_div]
        exact mul_nonneg (sq_nonneg q)
          (div_nonneg (sub_nonneg.mpr hlam_low) (sub_pos.mpr hlam_high).le))

/-- Existence of a generalized Rayleigh-Ritz minimizer `v_star ∈ span {x, r}` for `(A, E)`. -/
theorem exists_rayleighLambda_min_span_pair [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hEs : E.IsSymmetric) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {x r : V} (hx : x ≠ 0) :
    ∃ v_star ∈ Submodule.span ℝ ({x, r} : Set V), v_star ≠ 0 ∧
      (∀ v ∈ Submodule.span ℝ ({x, r} : Set V), v ≠ 0 →
        rayleighLambda A E v_star ≤ rayleighLambda A E v) ∧
      (∀ u ∈ Submodule.span ℝ ({x, r} : Set V),
        ⟪A v_star, u⟫_ℝ = rayleighLambda A E v_star * ⟪E v_star, u⟫_ℝ) := by
  let 𝒳 : Submodule ℝ V := Submodule.span ℝ ({x, r} : Set V)
  let 𝒳E : Submodule ℝ (AInnerVec E hEs hEp) := 𝒳.map (aInnerEquiv E hEs hEp).toLinearMap
  let G : AInnerVec E hEs hEp →ₗ[ℝ] AInnerVec E hEs hEp := forwardOpA E A hEs hEp
  have hPGs : (projOp G 𝒳E).IsSymmetric :=
    isSymmetric_projOp (isSymmetric_forwardOpA hEs hEp hAs) 𝒳E
  let n := Module.finrank ℝ 𝒳E
  have hn_pos : 0 < n := by
    have : Nontrivial 𝒳E := ⟨⟨⟨aInnerEquiv E hEs hEp x, ⟨x, Submodule.subset_span (by simp), rfl⟩⟩,
      0, fun h ↦ hx <| by
        simpa [aInnerEquiv_apply_val, AInnerVec.val_zero] using congrArg (fun z : 𝒳E ↦ z.1.val) h⟩⟩
    exact Module.finrank_pos
  let eb := hPGs.eigenvectorBasis (rfl : Module.finrank ℝ 𝒳E = n)
  let ev := hPGs.eigenvalues (rfl : Module.finrank ℝ 𝒳E = n)
  obtain ⟨happ, heb_ne, _, hsum_norm, hsum_num⟩ := isSymmetric_eigenbasis_coords hPGs
  let imin : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩; let v_star : V := (eb imin).1.val
  have hv_mem : v_star ∈ 𝒳 := by
    rcases (eb imin).2 with ⟨y, hy, heq⟩
    rwa [show v_star = y by
      simpa [v_star, aInnerEquiv_apply_val] using congrArg AInnerVec.val heq.symm]
  have hv_ne : v_star ≠ 0 := fun h0 ↦ heb_ne imin (Subtype.ext (AInnerVec.ext h0))
  have hG_inner : ∀ u w : AInnerVec E hEs hEp, ⟪G u, w⟫_ℝ = ⟪A u.val, w.val⟫_ℝ := fun u w ↦ by
    simp only [G, AInnerVec.inner_eq, aInner_def, forwardOpA_apply_val, forwardOp_apply,
      apply_spdInv]
  have hμ_eq : ∀ u : 𝒳E, rayleighMu (projOp G 𝒳E) u = rayleighLambda A E u.1.val := fun u ↦ by
    rw [rayleighMu_projOp, rayleighMu_def, rayleighLambda_def, hG_inner, AInnerVec.inner_eq,
      aInner_def]
  have hlam_star : rayleighLambda A E v_star = ev imin := by
    rw [← hμ_eq (eb imin), rayleighMu_eq_of_apply_eq_smul (projOp G 𝒳E) (heb_ne imin) (happ imin)]
  refine ⟨v_star, hv_mem, hv_ne, fun v hv hvn ↦ ?_, fun u hu ↦ ?_⟩
  · let vE : 𝒳E := ⟨aInnerEquiv E hEs hEp v, ⟨v, hv, rfl⟩⟩
    have hvE_ne : vE ≠ 0 := fun h ↦ hvn <| by
      simpa [vE, aInnerEquiv_apply_val, AInnerVec.val_zero] using congrArg (fun z : 𝒳E ↦ z.1.val) h
    rw [hlam_star, ← aInnerEquiv_apply_val (A := E) (hAs := hEs) (hAp := hEp) v, ← hμ_eq vE,
      rayleighMu_def, real_inner_self_eq_norm_sq, le_div_iff₀ (by positivity),
      hsum_num vE, hsum_norm vE, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hPGs.eigenvalues_antitone rfl (Nat.le_pred_of_lt i.2))
        (sq_nonneg _)
  · let uE : 𝒳E := ⟨aInnerEquiv E hEs hEp u, ⟨u, hu, rfl⟩⟩
    have hinner := inner_projOp G 𝒳E (eb imin) uE
    rw [happ imin, real_inner_smul_left, hG_inner] at hinner
    simpa [v_star, hlam_star, AInnerVec.inner_eq, aInner_def, aInnerEquiv_apply_val, uE] using
      hinner.symm

/-- Existence of an optimal finite step size `ω_* ∈ ℝ` minimizing `ω ↦ λ(x - ω r)` whenever
`r = 0` or some finite step achieves `λ(x - ω₀ r) ≤ λ(r)`. -/
theorem pinvit_optimal_step_exists [FiniteDimensional ℝ V] {A E : V →ₗ[ℝ] V}
    (hAs : A.IsSymmetric) (hEs : E.IsSymmetric) (hEp : ∀ x ≠ 0, 0 < ⟪E x, x⟫_ℝ)
    {x r : V} (hx : x ≠ 0)
    (hattain : r = 0 ∨ ∃ ω₀ : ℝ, x - ω₀ • r ≠ 0 ∧ rayleighLambda A E (x - ω₀ • r) ≤
      rayleighLambda A E r) :
    ∃ ω_star : ℝ, x - ω_star • r ≠ 0 ∧
      ∀ ω : ℝ, x - ω • r ≠ 0 →
        rayleighLambda A E (x - ω_star • r) ≤ rayleighLambda A E (x - ω • r) := by
  rcases hattain with rfl | ⟨ω₀, hω₀_ne, hω₀_le⟩
  · exact ⟨0, by simpa using hx, fun ω _ ↦ by simp⟩
  · obtain ⟨v_star, hv_mem, hv_ne, hv_min, _⟩ :=
      exists_rayleighLambda_min_span_pair hAs hEs hEp (r := r) hx
    obtain ⟨c₁, c₂, hv_eq⟩ := Submodule.mem_span_pair.mp hv_mem
    have hmem_step : ∀ ω : ℝ, x - ω • r ∈ Submodule.span ℝ ({x, r} : Set V) := fun ω ↦
      Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    by_cases hc₁ : c₁ = 0
    · have hv_r : v_star = c₂ • r := by simpa [hc₁] using hv_eq.symm
      have hc₂ : c₂ ≠ 0 := fun h0 ↦ hv_ne (by simp [hv_r, h0])
      refine ⟨ω₀, hω₀_ne, fun ω hω ↦ le_trans hω₀_le ?_⟩
      simpa [hv_r, rayleighLambda_smul A E hc₂] using hv_min _ (hmem_step ω) hω
    · set ω_star := -(c₂ / c₁)
      have hscaled : x - ω_star • r = c₁⁻¹ • v_star := by
        rw [← hv_eq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
        dsimp only [ω_star]; rw [neg_smul, sub_neg_eq_add, div_eq_inv_mul]
      refine ⟨ω_star, by rw [hscaled]; exact smul_ne_zero (inv_ne_zero hc₁) hv_ne, fun ω hω ↦ ?_⟩
      rw [hscaled, rayleighLambda_smul A E (inv_ne_zero hc₁)]; exact hv_min _ (hmem_step ω) hω

end InnerProduct

end
end

end Papers.arxiv_2604_16118
