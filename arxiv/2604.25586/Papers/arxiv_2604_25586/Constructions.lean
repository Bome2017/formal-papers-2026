module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Nilpotency and
   Frattini theory for transposed Poisson algebras", arXiv:2604.25586 (v2),
   https://arxiv.org/abs/2604.25586, DOI: https://doi.org/10.1142/s0219498828500144. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.25586/README.md.
-/

public import Papers.arxiv_2604_25586.Nilpotency
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Constructions of Nilpotent and Solvable Transposed Poisson Algebras

This module formalizes the tensor product and derivation constructions from Section 3.1 of Jin
and Hong (`arXiv:2604.25586v2`) under standard Lean axioms.

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, §3.1):
- Eqs. `\eqref{tensor1}`–`\eqref{tensor2}` & Proposition `\label{construct1}` (L615–635):
  `TensorTP`, `tensorTPBracket`, `isTransposedPoissonBracket_tensorTPBracket`,
  `isDialgebraNilpotent_tensorTP_left`, `isDialgebraNilpotent_tensorTP_right`,
  `isDialgebraSolvable_tensorTP_left`, `isDialgebraSolvable_tensorTP_right`.
- Eq. `\eqref{D-construct}` & Proposition `\label{construct2}` (L637–663):
  `wronskian_isDialgebraNilpotent_iff`, `wronskian_isDialgebraSolvable_iff`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

open scoped TensorProduct

private lemma map_eq_bot_iff_of_inj {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : M →ₗ[K] N} (hf : Function.Injective f)
    (S : Submodule K M) : S.map f = ⊥ ↔ S = ⊥ :=
  ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr (hf <| by
      rw [map_zero]
      exact (Submodule.mem_bot K).mp (h ▸ Submodule.mem_map_of_mem hx)),
   fun h ↦ by rw [h, Submodule.map_bot]⟩

/-! ### 4. Non-Unital Tensor Product and Proposition `construct1` -/

/-- Wrapper for `P₁ ⊗[K] P₂` carrying the non-unital transposed Poisson algebra structure
(Eqs. `\eqref{tensor1}`–`\eqref{tensor2}`). -/
structure TensorTP (K P₁ P₂ : Type*) [CommRing K] [AddCommGroup P₁] [Module K P₁]
    [AddCommGroup P₂] [Module K P₂] where
  /-- Underlying tensor in `P₁ ⊗[K] P₂`. -/
  val : P₁ ⊗[K] P₂

section TensorProductConstruction

variable {K P₁ P₂ : Type*} [CommRing K] [AddCommGroup P₁] [Module K P₁]
variable [AddCommGroup P₂] [Module K P₂]

namespace TensorTP

/-- Extensionality for `TensorTP`. -/
@[ext] theorem ext {x y : TensorTP K P₁ P₂} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- `AddCommGroup` structure on `TensorTP K P₁ P₂`. -/
instance instAddCommGroup : AddCommGroup (TensorTP K P₁ P₂) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (by
    change ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(((n : ℤ) + 1) • x.val)
    rw [negSucc_zsmul, ← natCast_zsmul]
    norm_cast)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)

/-- `Module K` structure on `TensorTP K P₁ P₂`. -/
instance instModule : Module K (TensorTP K P₁ P₂) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul K x.val)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.val)
  zero_smul x := ext (zero_smul K x.val)

/-- Pure tensor constructor in `TensorTP K P₁ P₂`. -/
def tmul (x₁ : P₁) (x₂ : P₂) : TensorTP K P₁ P₂ := ⟨x₁ ⊗ₜ[K] x₂⟩

/-- Underlying tensor of `tmul`. -/
@[simp] theorem tmul_val (x₁ : P₁) (x₂ : P₂) : (tmul (K := K) x₁ x₂).val = x₁ ⊗ₜ[K] x₂ := rfl

/-- Canonical `K`-linear equivalence `TensorTP K P₁ P₂ ≃ₗ[K] P₁ ⊗[K] P₂`. -/
def equiv : TensorTP K P₁ P₂ ≃ₗ[K] (P₁ ⊗[K] P₂) where
  toFun := TensorTP.val
  invFun := TensorTP.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `equiv`. -/
@[simp] theorem equiv_apply (x : TensorTP K P₁ P₂) : equiv x = x.val := rfl

/-- Evaluation of `equiv` on `tmul`. -/
theorem equiv_tmul (x₁ : P₁) (x₂ : P₂) : equiv (tmul (K := K) x₁ x₂) = x₁ ⊗ₜ[K] x₂ := rfl

/-- Zero on left of `tmul`. -/
@[simp] theorem zero_tmul (x₂ : P₂) : tmul (K := K) (0 : P₁) x₂ = 0 :=
  ext (TensorProduct.zero_tmul P₁ x₂)

/-- Zero on right of `tmul`. -/
@[simp] theorem tmul_zero (x₁ : P₁) : tmul (K := K) x₁ (0 : P₂) = 0 :=
  ext (TensorProduct.tmul_zero P₂ x₁)

/-- Left additivity of `tmul`. -/
theorem add_tmul (x₁ y₁ : P₁) (x₂ : P₂) :
    tmul (K := K) (x₁ + y₁) x₂ = tmul (K := K) x₁ x₂ + tmul (K := K) y₁ x₂ :=
  ext (TensorProduct.add_tmul x₁ y₁ x₂)

/-- Right additivity of `tmul`. -/
theorem tmul_add (x₁ : P₁) (x₂ y₂ : P₂) :
    tmul (K := K) x₁ (x₂ + y₂) = tmul (K := K) x₁ x₂ + tmul (K := K) x₁ y₂ :=
  ext (TensorProduct.tmul_add x₁ x₂ y₂)

/-- Left negation of `tmul`. -/
theorem neg_tmul (x₁ : P₁) (x₂ : P₂) : tmul (K := K) (-x₁) x₂ = -tmul (K := K) x₁ x₂ :=
  ext (TensorProduct.neg_tmul x₁ x₂)

/-- Right negation of `tmul`. -/
theorem tmul_neg (x₁ : P₁) (x₂ : P₂) : tmul (K := K) x₁ (-x₂) = -tmul (K := K) x₁ x₂ :=
  ext (TensorProduct.tmul_neg x₁ x₂)

/-- Left `ℕ`-scalar multiplication of `tmul`. -/
theorem nsmul_tmul (n : ℕ) (x₁ : P₁) (x₂ : P₂) :
    tmul (K := K) (n • x₁) x₂ = n • tmul (K := K) x₁ x₂ := by
  rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K]
  exact ext (TensorProduct.smul_tmul' (n : K) x₁ x₂)

/-- Right `ℕ`-scalar multiplication of `tmul`. -/
theorem tmul_nsmul (n : ℕ) (x₁ : P₁) (x₂ : P₂) :
    tmul (K := K) x₁ (n • x₂) = n • tmul (K := K) x₁ x₂ := by
  rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K]
  exact ext (TensorProduct.tmul_smul (n : K) x₁ x₂)

/-- Induction principle on `TensorTP K P₁ P₂`. -/
@[elab_as_elim]
theorem inductionOn {motive : TensorTP K P₁ P₂ → Prop} (x : TensorTP K P₁ P₂)
    (htmul : ∀ x₁ x₂, motive (tmul (K := K) x₁ x₂))
    (hadd : ∀ a b, motive a → motive b → motive (a + b)) : motive x := by
  cases x with
  | mk v =>
    exact TensorProduct.inductionOn v (fun x₁ x₂ ↦ htmul x₁ x₂)
      (fun a b ha hb ↦ hadd ⟨a⟩ ⟨b⟩ ha hb)

/-- Bilinear lift of `f₁` on `P₁` and `f₂` on `P₂` to `TensorTP K P₁ P₂`. -/
noncomputable def bilinLift (f₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (f₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂) :
    TensorTP K P₁ P₂ →ₗ[K] TensorTP K P₁ P₂ →ₗ[K] TensorTP K P₁ P₂ :=
  let raw := TensorProduct.lift
    ((TensorProduct.mapBilinear (RingHom.id K) P₁ P₂ P₁ P₂).compl₁₂ f₁ f₂)
  LinearMap.mk₂ K (fun x y ↦ ⟨raw x.val y.val⟩)
    (fun x y z ↦ ext (by
      change raw (x.val + y.val) z.val = _
      rw [map_add, LinearMap.add_apply]
      rfl))
    (fun c x y ↦ ext (by
      change raw (c • x.val) y.val = _
      rw [map_smul, LinearMap.smul_apply]
      rfl))
    (fun x y z ↦ ext (by
      change raw x.val (y.val + z.val) = _
      rw [map_add]
      rfl))
    (fun c x y ↦ ext (by
      change raw x.val (c • y.val) = _
      rw [map_smul]
      rfl))

/-- Evaluation of `bilinLift` on pure tensors. -/
@[simp] theorem bilinLift_tmul (f₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (f₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (x₁ y₁ : P₁) (x₂ y₂ : P₂) :
    bilinLift f₁ f₂ (tmul x₁ x₂) (tmul y₁ y₂) = tmul (f₁ x₁ y₁) (f₂ x₂ y₂) := by
  rfl

/-- Swap equivalence `TensorTP K P₁ P₂ ≃ₗ[K] TensorTP K P₂ P₁`. -/
def swap : TensorTP K P₁ P₂ ≃ₗ[K] TensorTP K P₂ P₁ :=
  (equiv.trans (TensorProduct.comm K P₁ P₂)).trans equiv.symm

/-- Evaluation of `swap` on pure tensors. -/
@[simp] theorem swap_tmul (x₁ : P₁) (x₂ : P₂) :
    swap (tmul (K := K) x₁ x₂) = tmul (K := K) x₂ x₁ := rfl

end TensorTP

private def leftTensorSubmodule (U₁ : Submodule K P₁) : Submodule K (TensorTP K P₁ P₂) :=
  Submodule.span K {z : TensorTP K P₁ P₂ | ∃ x₁ ∈ U₁, ∃ x₂ : P₂, TensorTP.tmul x₁ x₂ = z}

private lemma leftTensorSubmodule_mono {U₁ V₁ : Submodule K P₁} (h : U₁ ≤ V₁) :
    leftTensorSubmodule (P₂ := P₂) U₁ ≤ leftTensorSubmodule V₁ :=
  Submodule.span_mono fun _ ⟨x₁, hx₁, x₂, hEq⟩ ↦ ⟨x₁, h hx₁, x₂, hEq⟩

private lemma leftTensorSubmodule_bot :
    leftTensorSubmodule (K := K) (P₁ := P₁) (P₂ := P₂) ⊥ = ⊥ := by
  rw [leftTensorSubmodule, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨x₁, hx₁, x₂, rfl⟩
  rw [(Submodule.mem_bot K).mp hx₁, TensorTP.zero_tmul]
  exact Submodule.zero_mem ⊥

private lemma leftTensorSubmodule_top :
    leftTensorSubmodule (K := K) (P₁ := P₁) (P₂ := P₂) ⊤ = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ TensorTP.inductionOn x
    (fun x₁ x₂ ↦ Submodule.subset_span ⟨x₁, trivial, x₂, rfl⟩)
    (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)

private lemma tensorTP_trilin_eq_zero {M : Type*} [AddCommGroup M]
    (F : TensorTP K P₁ P₂ → TensorTP K P₁ P₂ → TensorTP K P₁ P₂ → M)
    (hadd₁ : ∀ a b y z, F (a + b) y z = F a y z + F b y z)
    (hadd₂ : ∀ x a b z, F x (a + b) z = F x a z + F x b z)
    (hadd₃ : ∀ x y a b, F x y (a + b) = F x y a + F x y b)
    (ht : ∀ x₁ x₂ y₁ y₂ z₁ z₂,
      F (TensorTP.tmul x₁ x₂) (TensorTP.tmul y₁ y₂) (TensorTP.tmul z₁ z₂) = 0)
    (x y z : TensorTP K P₁ P₂) : F x y z = 0 := by
  induction x using TensorTP.inductionOn with
  | htmul x₁ x₂ =>
    induction y using TensorTP.inductionOn with
    | htmul y₁ y₂ =>
      induction z using TensorTP.inductionOn with
      | htmul z₁ z₂ => exact ht x₁ x₂ y₁ y₂ z₁ z₂
      | hadd a b ha hb => rw [hadd₃, ha, hb, add_zero]
    | hadd a b ha hb => rw [hadd₂, ha, hb, add_zero]
  | hadd a b ha hb => rw [hadd₁, ha, hb, add_zero]

private lemma tmul_cross_sum {u₁ v₁ w₁ : P₁} {a₂ b₂ c₂ v₂ w₂ : P₂}
    (hu : u₁ = -v₁ - w₁) (hb : b₂ - a₂ = -((2 : ℕ) • w₂)) (hc : c₂ - a₂ = (2 : ℕ) • v₂) :
    TensorTP.tmul (K := K) u₁ a₂ + TensorTP.tmul v₁ b₂ + TensorTP.tmul w₁ c₂ =
      (2 : ℕ) • TensorTP.tmul w₁ v₂ - (2 : ℕ) • TensorTP.tmul v₁ w₂ := by
  rw [hu, sub_eq_add_neg, TensorTP.add_tmul, TensorTP.neg_tmul, TensorTP.neg_tmul]
  have h1 : TensorTP.tmul (K := K) v₁ b₂ + -TensorTP.tmul v₁ a₂ =
      -((2 : ℕ) • TensorTP.tmul v₁ w₂) := by
    rw [← TensorTP.tmul_neg, ← TensorTP.tmul_add, ← sub_eq_add_neg, hb, TensorTP.tmul_neg,
      TensorTP.tmul_nsmul]
  have h2 : TensorTP.tmul (K := K) w₁ c₂ + -TensorTP.tmul w₁ a₂ =
      (2 : ℕ) • TensorTP.tmul w₁ v₂ := by
    rw [← TensorTP.tmul_neg, ← TensorTP.tmul_add, ← sub_eq_add_neg, hc, TensorTP.tmul_nsmul]
  calc _ = (TensorTP.tmul v₁ b₂ + -TensorTP.tmul v₁ a₂) +
        (TensorTP.tmul w₁ c₂ + -TensorTP.tmul w₁ a₂) := by abel
    _ = (2 : ℕ) • TensorTP.tmul w₁ v₂ - (2 : ℕ) • TensorTP.tmul v₁ w₂ := by
        rw [h1, h2]
        abel

end TensorProductConstruction

section TensorTPAlgebra

variable {K P₁ P₂ : Type*} [CommRing K]
variable [NonUnitalCommRing P₁] [Module K P₁] [IsScalarTower K P₁ P₁] [SMulCommClass K P₁ P₁]
variable [NonUnitalCommRing P₂] [Module K P₂] [IsScalarTower K P₂ P₂] [SMulCommClass K P₂ P₂]

namespace TensorTP

/-- `NonUnitalCommRing` structure on `TensorTP K P₁ P₂` via Eq. `\eqref{tensor1}`:
`(x₁ ⊗ₜ x₂) * (y₁ ⊗ₜ y₂) = (x₁ * y₁) ⊗ₜ (x₂ * y₂)`. -/
noncomputable instance instNonUnitalCommRing : NonUnitalCommRing (TensorTP K P₁ P₂) where
  toAddCommGroup := instAddCommGroup
  mul x y := bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) x y
  left_distrib x y z := map_add _ y z
  right_distrib x y z := by
    change bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) (x + y) z =
      bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) x z +
        bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) 0 x = 0
    simp
  mul_zero x := by
    change bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) x 0 = 0
    simp
  mul_assoc x y z := by
    let M := bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂)
    change M (M x y) z = M x (M y z)
    refine eq_of_sub_eq_zero (tensorTP_trilin_eq_zero (fun a b c ↦ M (M a b) c - M a (M b c))
      (fun _ _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel)
      (fun _ _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel)
      (fun _ _ _ _ ↦ by
        simp only [map_add]
        abel)
      (fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
        simp only [M, bilinLift_tmul, LinearMap.mul_apply', mul_assoc, sub_self]) x y z)
  mul_comm x y := by
    let M := bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂)
    change M x y = M y x
    induction x using TensorTP.inductionOn with
    | htmul x₁ x₂ =>
      induction y using TensorTP.inductionOn with
      | htmul y₁ y₂ => simp only [M, bilinLift_tmul, LinearMap.mul_apply', mul_comm]
      | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Multiplication of pure tensors in `TensorTP K P₁ P₂` (Eq. `\eqref{tensor1}`). -/
@[simp] theorem tmul_mul_tmul (x₁ y₁ : P₁) (x₂ y₂ : P₂) :
    (tmul (K := K) x₁ x₂) * (tmul (K := K) y₁ y₂) = tmul (K := K) (x₁ * y₁) (x₂ * y₂) :=
  bilinLift_tmul (LinearMap.mul K P₁) (LinearMap.mul K P₂) x₁ y₁ x₂ y₂

/-- `IsScalarTower` on `TensorTP K P₁ P₂`. -/
instance instIsScalarTower : IsScalarTower K (TensorTP K P₁ P₂) (TensorTP K P₁ P₂) where
  smul_assoc c x y := by
    simp only [smul_eq_mul]
    change bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) (c • x) y =
      c • bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) x y
    simp

/-- `SMulCommClass` on `TensorTP K P₁ P₂`. -/
instance instSMulCommClass : SMulCommClass K (TensorTP K P₁ P₂) (TensorTP K P₁ P₂) where
  smul_comm c x y := by
    simp only [smul_eq_mul]
    change c • bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) x y =
      bilinLift (LinearMap.mul K P₁) (LinearMap.mul K P₂) x (c • y)
    simp

end TensorTP

/-- The transposed Poisson bracket on `TensorTP K P₁ P₂` (Eq. `\eqref{tensor2}`):
`[x₁ ⊗ₜ x₂, y₁ ⊗ₜ y₂] = B₁ x₁ y₁ ⊗ₜ (x₂ * y₂) + (x₁ * y₁) ⊗ₜ B₂ x₂ y₂`. -/
noncomputable def tensorTPBracket (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂) :
    TensorTP K P₁ P₂ →ₗ[K] TensorTP K P₁ P₂ →ₗ[K] TensorTP K P₁ P₂ :=
  TensorTP.bilinLift B₁ (LinearMap.mul K P₂) + TensorTP.bilinLift (LinearMap.mul K P₁) B₂

/-- Evaluation of `tensorTPBracket` on pure tensors (Eq. `\eqref{tensor2}`). -/
@[simp] theorem tensorTPBracket_tmul (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (x₁ y₁ : P₁) (x₂ y₂ : P₂) :
    tensorTPBracket B₁ B₂ (TensorTP.tmul x₁ x₂) (TensorTP.tmul y₁ y₂) =
      TensorTP.tmul (B₁ x₁ y₁) (x₂ * y₂) + TensorTP.tmul (x₁ * y₁) (B₂ x₂ y₂) := by
  unfold tensorTPBracket
  simp only [LinearMap.add_apply, TensorTP.bilinLift_tmul, LinearMap.mul_apply']

private lemma tensorTPBracket_skew {B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁} {B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂}
    (hB₁ : B₁.IsTransposedPoissonBracket) (hB₂ : B₂.IsTransposedPoissonBracket)
    (x y : TensorTP K P₁ P₂) : tensorTPBracket B₁ B₂ x y = -tensorTPBracket B₁ B₂ y x := by
  induction x using TensorTP.inductionOn with
  | htmul x₁ x₂ =>
    induction y using TensorTP.inductionOn with
    | htmul y₁ y₂ =>
      simp only [tensorTPBracket_tmul, hB₁.skew x₁ y₁, hB₂.skew x₂ y₂, mul_comm x₁ y₁,
        mul_comm x₂ y₂, TensorTP.neg_tmul, TensorTP.tmul_neg, neg_add]
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, neg_add]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, neg_add]

private lemma tp_br_mul_sub {A : Type*} [NonUnitalCommRing A] [Module K A]
    {B : A →ₗ[K] A →ₗ[K] A}
    (hB : B.IsTransposedPoissonBracket) (x y z : A) :
    B y (z * x) - B x (y * z) = -((2 : ℕ) • (z * B x y)) := by
  have htl := hB.transposedLeibniz x y z
  rw [hB.skew (z * x) y, mul_comm z y] at htl
  rw [htl]
  abel

end TensorTPAlgebra

/-- The tensor product `(P₁ ⊗ P₂, ·, tensorTPBracket B₁ B₂)` of two non-unital transposed Poisson
algebras over a field of characteristic `≠ 2` is a transposed Poisson algebra. -/
theorem isTransposedPoissonBracket_tensorTPBracket {K P₁ P₂ : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P₁] [Module K P₁] [IsScalarTower K P₁ P₁] [SMulCommClass K P₁ P₁]
    [NonUnitalCommRing P₂] [Module K P₂] [IsScalarTower K P₂ P₂] [SMulCommClass K P₂ P₂]
    {B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁} {B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂}
    (hB₁ : B₁.IsTransposedPoissonBracket) (hB₂ : B₂.IsTransposedPoissonBracket) :
    (tensorTPBracket B₁ B₂).IsTransposedPoissonBracket := by
  have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun x ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · have h2 : (2 : K) • tensorTPBracket B₁ B₂ x x = 0 := by
      rw [← Nat.cast_ofNat (n := 2) (R := K), Nat.cast_smul_eq_nsmul, two_nsmul]
      nth_rw 2 [tensorTPBracket_skew hB₁ hB₂ x x]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
  · set B := tensorTPBracket B₁ B₂
    refine tensorTP_trilin_eq_zero (fun a b c ↦ B a (B b c) + B b (B c a) + B c (B a b))
      (fun _ _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel)
      (fun _ _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel)
      (fun _ _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply]
        abel)
      (fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ ?_) x y z
    simp only [B, tensorTPBracket_tmul, map_add]
    have hA : TensorTP.tmul (K := K) (B₁ x₁ (B₁ y₁ z₁)) (x₂ * (y₂ * z₂)) +
        TensorTP.tmul (B₁ y₁ (B₁ z₁ x₁)) (y₂ * (z₂ * x₂)) +
        TensorTP.tmul (B₁ z₁ (B₁ x₁ y₁)) (z₂ * (x₂ * y₂)) = 0 := by
      have h2a : y₂ * (z₂ * x₂) = x₂ * (y₂ * z₂) := by
        rw [mul_comm y₂, mul_assoc, mul_left_comm, mul_comm z₂]
      have h2b : z₂ * (x₂ * y₂) = x₂ * (y₂ * z₂) := by rw [mul_left_comm, mul_comm z₂]
      rw [h2a, h2b, ← TensorTP.add_tmul, ← TensorTP.add_tmul, hB₁.jacobi, TensorTP.zero_tmul]
    have hD : TensorTP.tmul (K := K) (x₁ * (y₁ * z₁)) (B₂ x₂ (B₂ y₂ z₂)) +
        TensorTP.tmul (y₁ * (z₁ * x₁)) (B₂ y₂ (B₂ z₂ x₂)) +
        TensorTP.tmul (z₁ * (x₁ * y₁)) (B₂ z₂ (B₂ x₂ y₂)) = 0 := by
      have h1a : y₁ * (z₁ * x₁) = x₁ * (y₁ * z₁) := by
        rw [mul_comm y₁, mul_assoc, mul_left_comm, mul_comm z₁]
      have h1b : z₁ * (x₁ * y₁) = x₁ * (y₁ * z₁) := by rw [mul_left_comm, mul_comm z₁]
      rw [h1a, h1b, ← TensorTP.tmul_add, ← TensorTP.tmul_add, hB₂.jacobi, TensorTP.tmul_zero]
    let u₁ := x₁ * B₁ y₁ z₁
    let v₁ := y₁ * B₁ z₁ x₁
    let w₁ := z₁ * B₁ x₁ y₁
    let u₂ := x₂ * B₂ y₂ z₂
    let v₂ := y₂ * B₂ z₂ x₂
    let w₂ := z₂ * B₂ x₂ y₂
    let a₁ := B₁ x₁ (y₁ * z₁)
    let b₁ := B₁ y₁ (z₁ * x₁)
    let c₁ := B₁ z₁ (x₁ * y₁)
    let a₂ := B₂ x₂ (y₂ * z₂)
    let b₂ := B₂ y₂ (z₂ * x₂)
    let c₂ := B₂ z₂ (x₂ * y₂)
    have hu₁ : u₁ = -v₁ - w₁ := eq_of_sub_eq_zero (by
      have h := hB₁.cyclic_mul_apply x₁ y₁ z₁
      calc u₁ - (-v₁ - w₁) = u₁ + v₁ + w₁ := by abel
        _ = 0 := h)
    have hu₂ : u₂ = -v₂ - w₂ := eq_of_sub_eq_zero (by
      have h := hB₂.cyclic_mul_apply x₂ y₂ z₂
      calc u₂ - (-v₂ - w₂) = u₂ + v₂ + w₂ := by abel
        _ = 0 := h)
    have hca₁ : c₁ - a₁ = (2 : ℕ) • v₁ := by
      have h : a₁ - c₁ = -((2 : ℕ) • v₁) := tp_br_mul_sub hB₁ z₁ x₁ y₁
      exact eq_of_sub_eq_zero (by
        calc c₁ - a₁ - (2 : ℕ) • v₁ = -((a₁ - c₁) + (2 : ℕ) • v₁) := by abel
          _ = 0 := by rw [h, neg_add_cancel, neg_zero])
    have hca₂ : c₂ - a₂ = (2 : ℕ) • v₂ := by
      have h : a₂ - c₂ = -((2 : ℕ) • v₂) := tp_br_mul_sub hB₂ z₂ x₂ y₂
      exact eq_of_sub_eq_zero (by
        calc c₂ - a₂ - (2 : ℕ) • v₂ = -((a₂ - c₂) + (2 : ℕ) • v₂) := by abel
          _ = 0 := by rw [h, neg_add_cancel, neg_zero])
    have hB_sum := tmul_cross_sum (K := K) hu₁ (tp_br_mul_sub hB₂ x₂ y₂ z₂) hca₂
    have hC_sum : TensorTP.tmul (K := K) a₁ u₂ + TensorTP.tmul b₁ v₂ + TensorTP.tmul c₁ w₂ =
        (2 : ℕ) • TensorTP.tmul v₁ w₂ - (2 : ℕ) • TensorTP.tmul w₁ v₂ := by
      have hsw := congr_arg (TensorTP.swap (K := K) (P₁ := P₂) (P₂ := P₁))
        (tmul_cross_sum (K := K) hu₂ (tp_br_mul_sub hB₁ x₁ y₁ z₁) hca₁)
      simpa only [map_add, map_sub, map_nsmul, TensorTP.swap_tmul] using hsw
    have hsum :
        (TensorTP.tmul (K := K) (B₁ x₁ (B₁ y₁ z₁)) (x₂ * (y₂ * z₂)) + TensorTP.tmul u₁ a₂ +
          (TensorTP.tmul a₁ u₂ + TensorTP.tmul (x₁ * (y₁ * z₁)) (B₂ x₂ (B₂ y₂ z₂)))) +
        (TensorTP.tmul (B₁ y₁ (B₁ z₁ x₁)) (y₂ * (z₂ * x₂)) + TensorTP.tmul v₁ b₂ +
          (TensorTP.tmul b₁ v₂ + TensorTP.tmul (y₁ * (z₁ * x₁)) (B₂ y₂ (B₂ z₂ x₂)))) +
        (TensorTP.tmul (B₁ z₁ (B₁ x₁ y₁)) (z₂ * (x₂ * y₂)) + TensorTP.tmul w₁ c₂ +
          (TensorTP.tmul c₁ w₂ + TensorTP.tmul (z₁ * (x₁ * y₁)) (B₂ z₂ (B₂ x₂ y₂)))) =
        (TensorTP.tmul (B₁ x₁ (B₁ y₁ z₁)) (x₂ * (y₂ * z₂)) +
            TensorTP.tmul (B₁ y₁ (B₁ z₁ x₁)) (y₂ * (z₂ * x₂)) +
            TensorTP.tmul (B₁ z₁ (B₁ x₁ y₁)) (z₂ * (x₂ * y₂))) +
          (TensorTP.tmul (x₁ * (y₁ * z₁)) (B₂ x₂ (B₂ y₂ z₂)) +
            TensorTP.tmul (y₁ * (z₁ * x₁)) (B₂ y₂ (B₂ z₂ x₂)) +
            TensorTP.tmul (z₁ * (x₁ * y₁)) (B₂ z₂ (B₂ x₂ y₂))) +
          ((TensorTP.tmul u₁ a₂ + TensorTP.tmul v₁ b₂ + TensorTP.tmul w₁ c₂) +
            (TensorTP.tmul a₁ u₂ + TensorTP.tmul b₁ v₂ + TensorTP.tmul c₁ w₂)) := by abel
    change (TensorTP.tmul (K := K) (B₁ x₁ (B₁ y₁ z₁)) (x₂ * (y₂ * z₂)) + TensorTP.tmul u₁ a₂ +
        (TensorTP.tmul a₁ u₂ + TensorTP.tmul (x₁ * (y₁ * z₁)) (B₂ x₂ (B₂ y₂ z₂)))) +
      (TensorTP.tmul (B₁ y₁ (B₁ z₁ x₁)) (y₂ * (z₂ * x₂)) + TensorTP.tmul v₁ b₂ +
        (TensorTP.tmul b₁ v₂ + TensorTP.tmul (y₁ * (z₁ * x₁)) (B₂ y₂ (B₂ z₂ x₂)))) +
      (TensorTP.tmul (B₁ z₁ (B₁ x₁ y₁)) (z₂ * (x₂ * y₂)) + TensorTP.tmul w₁ c₂ +
        (TensorTP.tmul c₁ w₂ + TensorTP.tmul (z₁ * (x₁ * y₁)) (B₂ z₂ (B₂ x₂ y₂)))) = 0
    rw [hsum, hA, hD, hB_sum, hC_sum]
    abel
  · set B := tensorTPBracket B₁ B₂
    refine eq_of_sub_eq_zero (tensorTP_trilin_eq_zero
      (fun a b c ↦ (2 : ℕ) • (c * B a b) - (B (c * a) b + B a (c * b)))
      (fun _ _ _ _ ↦ by
        simp only [map_add, LinearMap.add_apply, mul_add, smul_add]
        abel)
      (fun _ _ _ _ ↦ by
        simp only [map_add, mul_add, smul_add]
        abel)
      (fun _ _ _ _ ↦ by
        simp only [add_mul, map_add, LinearMap.add_apply, smul_add]
        abel)
      (fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ ?_) x y z)
    simp only [B, tensorTPBracket_tmul, TensorTP.tmul_mul_tmul, mul_add, smul_add]
    rw [← TensorTP.nsmul_tmul, ← TensorTP.tmul_nsmul,
      hB₁.transposedLeibniz x₁ y₁ z₁, hB₂.transposedLeibniz x₂ y₂ z₂,
      TensorTP.add_tmul, TensorTP.tmul_add, mul_assoc z₂ x₂ y₂, mul_assoc z₁ x₁ y₁,
      mul_left_comm x₂ z₂ y₂, mul_left_comm x₁ z₁ y₁]
    abel

section TensorTPSeries

variable {K P₁ P₂ : Type*} [CommRing K]
variable [NonUnitalCommRing P₁] [Module K P₁] [IsScalarTower K P₁ P₁] [SMulCommClass K P₁ P₁]
variable [NonUnitalCommRing P₂] [Module K P₂] [IsScalarTower K P₂ P₂] [SMulCommClass K P₂ P₂]

private lemma bilinSpan_tensorTP_left_le (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (U₁ V₁ : Submodule K P₁) :
    bilinSpan (LinearMap.mul K (TensorTP K P₁ P₂)) (leftTensorSubmodule U₁)
        (leftTensorSubmodule V₁) ⊔
      bilinSpan (tensorTPBracket B₁ B₂) (leftTensorSubmodule U₁) (leftTensorSubmodule V₁) ≤
      leftTensorSubmodule (bilinSpan (LinearMap.mul K P₁) U₁ V₁ ⊔ bilinSpan B₁ U₁ V₁) := by
  set W := leftTensorSubmodule (P₂ := P₂)
    (bilinSpan (LinearMap.mul K P₁) U₁ V₁ ⊔ bilinSpan B₁ U₁ V₁)
  have hbil : ∀ (F : TensorTP K P₁ P₂ →ₗ[K] TensorTP K P₁ P₂ →ₗ[K] TensorTP K P₁ P₂),
      (∀ x₁ ∈ U₁, ∀ y₁ ∈ V₁, ∀ (x₂ y₂ : P₂), F (TensorTP.tmul x₁ x₂) (TensorTP.tmul y₁ y₂) ∈ W) →
      bilinSpan F (leftTensorSubmodule U₁) (leftTensorSubmodule V₁) ≤ W := by
    intro F hF
    rw [bilinSpan_le_iff]
    intro x hx y hy
    have h1 : ∀ a ∈ leftTensorSubmodule (P₂ := P₂) U₁, F a y ∈ W := fun a ha ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by
          rw [map_add, LinearMap.add_apply]
          exact W.add_mem hu hv)
        (fun c u _ hu ↦ by
          rw [map_smul, LinearMap.smul_apply]
          exact W.smul_mem c hu) ha
      rintro _ ⟨x₁, hx₁, x₂, rfl⟩
      have h2 : ∀ b ∈ leftTensorSubmodule (P₂ := P₂) V₁, F (TensorTP.tmul x₁ x₂) b ∈ W :=
        fun b hb ↦ by
          refine Submodule.span_induction ?_ (by simp)
            (fun u v _ _ hu hv ↦ by
              rw [map_add]
              exact W.add_mem hu hv)
            (fun c u _ hu ↦ by
              rw [map_smul]
              exact W.smul_mem c hu) hb
          rintro _ ⟨y₁, hy₁, y₂, rfl⟩
          exact hF x₁ hx₁ y₁ hy₁ x₂ y₂
      exact h2 y hy
    exact h1 x hx
  refine sup_le (hbil _ fun x₁ hx₁ y₁ hy₁ x₂ y₂ ↦ ?_) (hbil _ fun x₁ hx₁ y₁ hy₁ x₂ y₂ ↦ ?_)
  · rw [LinearMap.mul_apply', TensorTP.tmul_mul_tmul]
    exact Submodule.subset_span
      ⟨x₁ * y₁, Submodule.mem_sup_left (apply_mem_bilinSpan hx₁ hy₁), x₂ * y₂, rfl⟩
  · rw [tensorTPBracket_tmul]
    exact W.add_mem
      (Submodule.subset_span
        ⟨B₁ x₁ y₁, Submodule.mem_sup_right (apply_mem_bilinSpan hx₁ hy₁), x₂ * y₂, rfl⟩)
      (Submodule.subset_span
        ⟨x₁ * y₁, Submodule.mem_sup_left (apply_mem_bilinSpan hx₁ hy₁), B₂ x₂ y₂, rfl⟩)

private lemma lowerCentralSeries_tensorTP_le_left (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁)
    (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂) :
    ∀ k : ℕ,
      lowerCentralSeries (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ k ≤
        leftTensorSubmodule (lowerCentralSeries (LinearMap.mul K P₁) B₁ ⊤ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · simp [leftTensorSubmodule_top]
    · rw [lowerCentralSeries_succ]
      refine iSup_le fun i ↦ ?_
      have hi1 := ih i.val i.isLt
      have hi2 := ih (n - i.val) (by omega)
      refine (sup_le_sup (bilinSpan_mono hi1 hi2) (bilinSpan_mono hi1 hi2)).trans
        ((bilinSpan_tensorTP_left_le B₁ B₂ _ _).trans (leftTensorSubmodule_mono ?_))
      rw [lowerCentralSeries_succ]
      exact le_iSup_of_le i le_rfl

private lemma derivedSeries_tensorTP_le_left (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁)
    (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂) :
    ∀ k : ℕ,
      derivedSeries (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ k ≤
        leftTensorSubmodule (derivedSeries (LinearMap.mul K P₁) B₁ ⊤ k)
  | 0 => by simp [leftTensorSubmodule_top]
  | n + 1 => by
      rw [derivedSeries_succ, derivedSeries_succ]
      have ih := derivedSeries_tensorTP_le_left B₁ B₂ n
      exact (sup_le_sup (bilinSpan_mono ih ih) (bilinSpan_mono ih ih)).trans
        (bilinSpan_tensorTP_left_le B₁ B₂ _ _)

private lemma swap_mul (x y : TensorTP K P₁ P₂) :
    LinearMap.mul K (TensorTP K P₂ P₁) (TensorTP.swap x) (TensorTP.swap y) =
      TensorTP.swap (LinearMap.mul K (TensorTP K P₁ P₂) x y) := by
  simp only [LinearMap.mul_apply']
  induction x using TensorTP.inductionOn with
  | htmul x₁ x₂ =>
    induction y using TensorTP.inductionOn with
    | htmul y₁ y₂ => simp [TensorTP.swap_tmul]
    | hadd a b ha hb => simp only [map_add, mul_add, ha, hb]
  | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]

private lemma swap_bracket (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (x y : TensorTP K P₁ P₂) :
    tensorTPBracket B₂ B₁ (TensorTP.swap x) (TensorTP.swap y) =
      TensorTP.swap (tensorTPBracket B₁ B₂ x y) := by
  induction x using TensorTP.inductionOn with
  | htmul x₁ x₂ =>
    induction y using TensorTP.inductionOn with
    | htmul y₁ y₂ => simp only [TensorTP.swap_tmul, tensorTPBracket_tmul, map_add, add_comm]
    | hadd a b ha hb => simp only [map_add, ha, hb]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

private lemma map_lowerCentralSeries_swap (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂) :
    ∀ k : ℕ,
      (lowerCentralSeries (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ k).map
        (TensorTP.swap : TensorTP K P₁ P₂ ≃ₗ[K] TensorTP K P₂ P₁).toLinearMap =
      lowerCentralSeries (LinearMap.mul K (TensorTP K P₂ P₁)) (tensorTPBracket B₂ B₁) ⊤ k
  | 0 => by simp [LinearEquiv.range]
  | n + 1 => by
      rw [lowerCentralSeries_succ, lowerCentralSeries_succ, Submodule.map_iSup]
      refine iSup_congr fun i ↦ by
        rw [Submodule.map_sup, map_bilinSpan_of_intertwine _ _ _ swap_mul,
          map_bilinSpan_of_intertwine _ _ _ (swap_bracket B₁ B₂),
          map_lowerCentralSeries_swap B₁ B₂ i.val, map_lowerCentralSeries_swap B₁ B₂ (n - i.val)]

private lemma map_derivedSeries_swap (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂) :
    ∀ k : ℕ,
      (derivedSeries (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ k).map
        (TensorTP.swap : TensorTP K P₁ P₂ ≃ₗ[K] TensorTP K P₂ P₁).toLinearMap =
      derivedSeries (LinearMap.mul K (TensorTP K P₂ P₁)) (tensorTPBracket B₂ B₁) ⊤ k
  | 0 => by simp [LinearEquiv.range]
  | n + 1 => by
      rw [derivedSeries_succ, derivedSeries_succ, Submodule.map_sup,
        map_bilinSpan_of_intertwine _ _ _ swap_mul,
        map_bilinSpan_of_intertwine _ _ _ (swap_bracket B₁ B₂),
        map_derivedSeries_swap B₁ B₂ n]

/-- **Proposition `construct1` (nilpotent, left factor)** (L623–625): if `P₁` is nilpotent, then
`P₁ ⊗ P₂` is nilpotent. -/
theorem isDialgebraNilpotent_tensorTP_left (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (h₁ : IsDialgebraNilpotent (LinearMap.mul K P₁) B₁ (⊤ : Submodule K P₁)) :
    IsDialgebraNilpotent (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ := by
  rcases isDialgebraNilpotent_iff.mp h₁ with ⟨m, hm⟩
  refine isDialgebraNilpotent_iff.mpr
    ⟨m, eq_bot_iff.mpr ((lowerCentralSeries_tensorTP_le_left B₁ B₂ m).trans ?_)⟩
  rw [hm, leftTensorSubmodule_bot]

/-- **Proposition `construct1` (nilpotent, right factor)** (L623–625): if `P₂` is nilpotent, then
`P₁ ⊗ P₂` is nilpotent. -/
theorem isDialgebraNilpotent_tensorTP_right (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (h₂ : IsDialgebraNilpotent (LinearMap.mul K P₂) B₂ (⊤ : Submodule K P₂)) :
    IsDialgebraNilpotent (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ := by
  rcases isDialgebraNilpotent_iff.mp (isDialgebraNilpotent_tensorTP_left B₂ B₁ h₂) with ⟨m, hm⟩
  refine isDialgebraNilpotent_iff.mpr ⟨m, ?_⟩
  rw [← map_eq_bot_iff_of_inj (TensorTP.swap (K := K) (P₁ := P₁) (P₂ := P₂)).injective,
    map_lowerCentralSeries_swap, hm]

/-- **Proposition `construct1` (solvable, left factor)** (L623–625): if `P₁` is solvable, then
`P₁ ⊗ P₂` is solvable. -/
theorem isDialgebraSolvable_tensorTP_left (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (h₁ : IsDialgebraSolvable (LinearMap.mul K P₁) B₁ (⊤ : Submodule K P₁)) :
    IsDialgebraSolvable (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ := by
  rcases isDialgebraSolvable_iff.mp h₁ with ⟨m, hm⟩
  refine isDialgebraSolvable_iff.mpr
    ⟨m, eq_bot_iff.mpr ((derivedSeries_tensorTP_le_left B₁ B₂ m).trans ?_)⟩
  rw [hm, leftTensorSubmodule_bot]

/-- **Proposition `construct1` (solvable, right factor)** (L623–625): if `P₂` is solvable, then
`P₁ ⊗ P₂` is solvable. -/
theorem isDialgebraSolvable_tensorTP_right (B₁ : P₁ →ₗ[K] P₁ →ₗ[K] P₁) (B₂ : P₂ →ₗ[K] P₂ →ₗ[K] P₂)
    (h₂ : IsDialgebraSolvable (LinearMap.mul K P₂) B₂ (⊤ : Submodule K P₂)) :
    IsDialgebraSolvable (LinearMap.mul K (TensorTP K P₁ P₂)) (tensorTPBracket B₁ B₂) ⊤ := by
  rcases isDialgebraSolvable_iff.mp (isDialgebraSolvable_tensorTP_left B₂ B₁ h₂) with ⟨m, hm⟩
  refine isDialgebraSolvable_iff.mpr ⟨m, ?_⟩
  rw [← map_eq_bot_iff_of_inj (TensorTP.swap (K := K) (P₁ := P₁) (P₂ := P₂)).injective,
    map_derivedSeries_swap, hm]

end TensorTPSeries

/-! ### 5. Derivation Construction and Proposition `construct2` -/

section DerivationConstruction

variable {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

/-- For a commutative associative algebra, `P_A^(k) = P_A^(2^k - 1)`. -/
theorem assocDerivedSeries_eq_assocLowerCentralSeries :
    ∀ k : ℕ, assocDerivedSeries K (⊤ : Submodule K P) k =
      assocLowerCentralSeries K (⊤ : Submodule K P) (2 ^ k - 1)
  | 0 => by simp
  | k + 1 => by
      rw [assocDerivedSeries_succ, assocDerivedSeries_eq_assocLowerCentralSeries k,
        bilinSpan_mul_assocLowerCentralSeries]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hexp : 2 ^ k - 1 + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
        rw [Nat.pow_succ]
        omega
      rw [hexp]

/-- A commutative associative algebra is solvable iff it is nilpotent. -/
theorem isAssocSolvable_iff_isAssocNilpotent :
    IsAssocSolvable K (⊤ : Submodule K P) ↔ IsAssocNilpotent K (⊤ : Submodule K P) := by
  rw [isAssocSolvable_iff, isAssocNilpotent_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [assocDerivedSeries_eq_assocLowerCentralSeries] at hm
    exact ⟨2 ^ m - 1, hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [assocDerivedSeries_eq_assocLowerCentralSeries]
    have hle : m ≤ 2 ^ m - 1 := by
      have := Nat.lt_two_pow_self (n := m)
      omega
    exact eq_bot_iff.mpr
      ((assocLowerCentralSeries_antitone (fun _ _ _ _ ↦ trivial) hle).trans hm.le)

/-- Every multiplicative derivation preserves all terms of `assocLowerCentralSeries K ⊤`. -/
theorem map_assocLowerCentralSeries_le_of_isMulDerivation {D : P →ₗ[K] P}
    (hD : D.IsMulDerivation) :
    ∀ k : ℕ, (assocLowerCentralSeries K (⊤ : Submodule K P) k).map D ≤
      assocLowerCentralSeries K (⊤ : Submodule K P) k
  | 0 => by simp
  | k + 1 => by
      rw [Submodule.map_le_iff_le_comap, assocLowerCentralSeries_succ, bilinSpan_le_iff]
      intro a _ b hb
      rw [Submodule.mem_comap, LinearMap.mul_apply', LinearMap.isMulDerivation_iff.mp hD a b]
      have hDb := map_assocLowerCentralSeries_le_of_isMulDerivation hD k
        (Submodule.mem_map_of_mem hb)
      refine Submodule.add_mem _ (apply_mem_bilinSpan trivial hDb) ?_
      rw [mul_comm]
      exact apply_mem_bilinSpan trivial hb

/-- For the Wronskian bracket `[x, y] = x * D y - y * D x`, `P_L^k ≤ P_A^k` for all `k`. -/
theorem lieLowerCentralSeries_wronskianBracket_le {D : P →ₗ[K] P} (hD : D.IsMulDerivation) :
    ∀ k : ℕ, lieLowerCentralSeries D.wronskianBracket (⊤ : Submodule K P) k ≤
      assocLowerCentralSeries K (⊤ : Submodule K P) k
  | 0 => by simp
  | k + 1 => by
      rw [lieLowerCentralSeries_succ, assocLowerCentralSeries_succ]
      refine (bilinSpan_mono le_rfl (lieLowerCentralSeries_wronskianBracket_le hD k)).trans ?_
      rw [bilinSpan_le_iff]
      intro a _ b hb
      rw [LinearMap.wronskianBracket_apply]
      have hDb := map_assocLowerCentralSeries_le_of_isMulDerivation hD k
        (Submodule.mem_map_of_mem hb)
      refine Submodule.sub_mem _ (apply_mem_bilinSpan trivial hDb) ?_
      rw [mul_comm]
      exact apply_mem_bilinSpan trivial hb

private lemma assocDerivedSeries_le_derivedSeries (B : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    ∀ k : ℕ, assocDerivedSeries K U k ≤ derivedSeries (LinearMap.mul K P) B U k
  | 0 => by simp
  | k + 1 => by
      rw [assocDerivedSeries_succ, derivedSeries_succ]
      exact le_sup_of_le_left
        (bilinSpan_mono (assocDerivedSeries_le_derivedSeries B U k)
          (assocDerivedSeries_le_derivedSeries B U k))

end DerivationConstruction

/-- **Proposition `construct2` (nilpotent case)** (L644–646): for any commutative associative
algebra `(P, ·)` over a field of characteristic `≠ 2` and derivation `D`, the transposed Poisson
algebra `(P, ·, wronskianBracket D)` is nilpotent iff `P_A` is nilpotent. -/
theorem wronskian_isDialgebraNilpotent_iff {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    {D : P →ₗ[K] P} (hD : D.IsMulDerivation) :
    IsDialgebraNilpotent (LinearMap.mul K P) D.wronskianBracket (⊤ : Submodule K P) ↔
      IsAssocNilpotent K (⊤ : Submodule K P) := by
  rw [isDialgebraNilpotent_iff_assoc_and_lie hD.isTransposedPoissonBracket_wronskianBracket]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases isAssocNilpotent_iff.mp h with ⟨m, hm⟩
  exact isLieNilpotent_iff.mpr
    ⟨m, eq_bot_iff.mpr ((lieLowerCentralSeries_wronskianBracket_le hD m).trans hm.le)⟩

/-- **Proposition `construct2` (solvable case)** (L644–646): for any commutative associative
algebra `(P, ·)` over a field of characteristic `≠ 2` and derivation `D`, the transposed Poisson
algebra `(P, ·, wronskianBracket D)` is solvable iff `P_A` is solvable. -/
theorem wronskian_isDialgebraSolvable_iff {K P : Type*} [Field K] [NeZero (2 : K)]
    [NonUnitalCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    {D : P →ₗ[K] P} (hD : D.IsMulDerivation) :
    IsDialgebraSolvable (LinearMap.mul K P) D.wronskianBracket (⊤ : Submodule K P) ↔
      IsAssocSolvable K (⊤ : Submodule K P) := by
  constructor
  · intro h
    rcases isDialgebraSolvable_iff.mp h with ⟨m, hm⟩
    exact isAssocSolvable_iff.mpr ⟨m, eq_bot_iff.mpr
      ((assocDerivedSeries_le_derivedSeries D.wronskianBracket ⊤ m).trans hm.le)⟩
  · intro h
    have hnil := (wronskian_isDialgebraNilpotent_iff hD).mpr
      (isAssocSolvable_iff_isAssocNilpotent.mp h)
    have hsol := isDialgebraSolvable_of_isDialgebraNilpotent
      (A := (⊤ : DialgebraSubalgebra (LinearMap.mul K P) D.wronskianBracket))
      (by rwa [DialgebraSubalgebra.toSubmodule_top])
    rwa [DialgebraSubalgebra.toSubmodule_top] at hsol



end Papers.arxiv_2604_25586
