module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import Papers.arxiv_2602_12519.Defs

/-!
# Tensor Products, Deformations, and Kantor Products of Transposed Novikov-Poisson Algebras

This module formalizes the closure of transposed Novikov-Poisson algebras under tensor products,
linear global deformations, left Kantor products, and combined element/scalar rescalings from
Jiarou Jin and Yanyong Hong, *Transposed Novikov-Poisson algebras* (`arXiv:2602.12519v1`).

## Main declarations

- `Papers.arxiv_2602_12519.IsCommAssocBilin.tensorBilin`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.isLeftNovikovBilin_tensorCirc`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.tensor`: tensor product of transposed
  Novikov-Poisson algebras.
- `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.isLeftNovikovBilin_deformCirc`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.isLeftNovikovBilin_add_smul`,
  `Papers.arxiv_2602_12519.deformCirc_zero`: linear Novikov deformations by elements and scalars.
- `Papers.arxiv_2602_12519.sumScale`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.deformCirc`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.rescale_deformCirc`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.smul_deformCirc`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.smul_add_smul`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.rescale_add_smul`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.globalDeform`: unified and explicit
  pure/mixed global deformation constructions of transposed Novikov-Poisson algebras.
- `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.leftKantorProduct_dot_circ_apply`,
  `IsTransposedNovikovPoisson.leftKantorProduct_circ_dot_apply`,
  `IsTransposedNovikovPoisson.isLeftNovikovBilin_leftKantorProduct_dot_circ`,
  `IsTransposedNovikovPoisson.isCommAssocBilin_leftKantorProduct_circ_dot`,
  `IsTransposedNovikovPoisson.leftKantorProduct`: left Kantor products on transposed
  Novikov-Poisson algebras.
- `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.rescale_add_rescale`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.smul_smul_add_smul`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.tripleDeform`: unified and explicit
  three-parameter scalar/element rescaled deformation constructions.

## Source correspondence

- `Transposed_Novikov-Poisson_algebras-Final-new.tex`, Proposition 2.23 (`\label{tensoris}`,
  L912–1023), Lemma 2.24 (L1072–1090), Remark 2.25 (L1091–1093), Theorem 2.26
  (`\label{global deformation thm}`, L1095–1103), Proposition 2.27 (L1116–1165), Theorem 2.28
  (`\label{kantorcor}`, L1167–1181), Corollary 2.29 (L1184–1189).
-/

public section

namespace Papers.arxiv_2602_12519

open scoped TensorProduct

/-! ### 1. Tensor products of transposed Novikov-Poisson algebras -/

section TensorProducts

variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂]

private lemma eq_zero_of_two_smul [Invertible (2 : R)] {M : Type*} [AddCommGroup M]
    [Module R M] {x : M} (h : (2 : R) • x = 0) : x = 0 := by
  rw [← invOf_smul_smul (2 : R) x, h, smul_zero]

private lemma dot_right_comm_aux {M : Type*} [AddCommGroup M] [Module R M]
    {dot : M →ₗ[R] M →ₗ[R] M} (h : IsCommAssocBilin dot) (x y z : M) :
    dot (dot x y) z = dot (dot x z) y := by
  rw [h.assoc, h.comm y z, ← h.assoc]

private lemma dot_left_comm_aux {M : Type*} [AddCommGroup M] [Module R M]
    {dot : M →ₗ[R] M →ₗ[R] M} (h : IsCommAssocBilin dot) (x y z : M) :
    dot x (dot y z) = dot y (dot x z) := by
  rw [← h.assoc, h.comm x y, h.assoc]

private lemma dot_circ_right_comm_aux [Invertible (2 : R)] {M : Type*} [AddCommGroup M]
    [Module R M] {dot circ : M →ₗ[R] M →ₗ[R] M} (h : IsTransposedNovikovPoisson dot circ)
    (x y z : M) : dot (circ x y) z = dot (circ x z) y := by
  rw [h.commAssoc.comm (circ x y) z, h.commAssoc.comm (circ x z) y,
    h.dot_circ_eq_invOf_two, h.dot_circ_eq_invOf_two, h.commAssoc.comm z x,
    h.commAssoc.comm y x, h.mul_circ_comm x z y, h.commAssoc.comm z y]

private lemma tensor_eq_zero_of_tmul₂ {M : Type*} [AddCommGroup M]
    (f : (A₁ ⊗[R] A₂) → (A₁ ⊗[R] A₂) → M)
    (ha₁ : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (ha₂ : ∀ x y y', f x (y + y') = f x y + f x y')
    (htmul : ∀ a₁ a₂ b₁ b₂, f (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) = 0)
    (x y : A₁ ⊗[R] A₂) : f x y = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul b₁ b₂ => exact htmul a₁ a₂ b₁ b₂
    | add y y' hy hy' => rw [ha₂, hy, hy', add_zero]
  | add x x' hx hx' => rw [ha₁, hx, hx', add_zero]

private lemma tensor_eq_zero_of_tmul₃ {M : Type*} [AddCommGroup M]
    (f : (A₁ ⊗[R] A₂) → (A₁ ⊗[R] A₂) → (A₁ ⊗[R] A₂) → M)
    (ha₁ : ∀ x x' y z, f (x + x') y z = f x y z + f x' y z)
    (ha₂ : ∀ x y y' z, f x (y + y') z = f x y z + f x y' z)
    (ha₃ : ∀ x y z z', f x y (z + z') = f x y z + f x y z')
    (htmul : ∀ a₁ a₂ b₁ b₂ c₁ c₂,
      f (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) (c₁ ⊗ₜ[R] c₂) = 0)
    (x y z : A₁ ⊗[R] A₂) : f x y z = 0 := by
  refine tensor_eq_zero_of_tmul₂ (fun x y ↦ f x y z)
    (fun x x' y ↦ ha₁ x x' y z) (fun x y y' ↦ ha₂ x y y' z)
    (fun a₁ a₂ b₁ b₂ ↦ ?_) x y
  induction z using TensorProduct.inductionOn with
  | tmul c₁ c₂ => exact htmul a₁ a₂ b₁ b₂ c₁ c₂
  | add z z' hz hz' => rw [ha₃, hz, hz', add_zero]

/-- The tensor product `tensorBilin dot₁ dot₂` of two commutative associative bilinear operations
is commutative and associative. -/
theorem IsCommAssocBilin.tensorBilin {dot₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {dot₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} (h₁ : IsCommAssocBilin dot₁)
    (h₂ : IsCommAssocBilin dot₂) :
    IsCommAssocBilin (Papers.arxiv_2602_12519.tensorBilin dot₁ dot₂) := by
  rw [isCommAssocBilin_iff]
  refine ⟨fun x y z ↦ sub_eq_zero.mp ?_, fun x y ↦ sub_eq_zero.mp ?_⟩
  · refine tensor_eq_zero_of_tmul₃
      (fun x y z ↦ Papers.arxiv_2602_12519.tensorBilin dot₁ dot₂
          (Papers.arxiv_2602_12519.tensorBilin dot₁ dot₂ x y) z -
        Papers.arxiv_2602_12519.tensorBilin dot₁ dot₂ x
          (Papers.arxiv_2602_12519.tensorBilin dot₁ dot₂ y z))
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun a₁ a₂ b₁ b₂ c₁ c₂ ↦ by simp [h₁.assoc, h₂.assoc]) x y z
  · refine tensor_eq_zero_of_tmul₂
      (fun x y ↦ Papers.arxiv_2602_12519.tensorBilin dot₁ dot₂ x y -
        Papers.arxiv_2602_12519.tensorBilin dot₁ dot₂ y x)
      (fun _ _ _ ↦ by simp; abel)
      (fun _ _ _ ↦ by simp; abel)
      (fun a₁ a₂ b₁ b₂ ↦ by simp [h₁.comm a₁ b₁, h₂.comm a₂ b₂]) x y

private lemma tensorCirc_left_symm_tmul [Invertible (2 : R)]
    {dot₁ circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {dot₂ circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : IsTransposedNovikovPoisson dot₁ circ₁) (h₂ : IsTransposedNovikovPoisson dot₂ circ₂)
    (a₁ : A₁) (a₂ : A₂) (b₁ : A₁) (b₂ : A₂) (c₁ : A₁) (c₂ : A₂) :
    let C := tensorCirc dot₁ circ₁ dot₂ circ₂
    C (C (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)) (c₁ ⊗ₜ[R] c₂) -
      C (a₁ ⊗ₜ[R] a₂) (C (b₁ ⊗ₜ[R] b₂) (c₁ ⊗ₜ[R] c₂)) -
      (C (C (b₁ ⊗ₜ[R] b₂) (a₁ ⊗ₜ[R] a₂)) (c₁ ⊗ₜ[R] c₂) -
        C (b₁ ⊗ₜ[R] b₂) (C (a₁ ⊗ₜ[R] a₂) (c₁ ⊗ₜ[R] c₂))) = 0 := by
  intro C
  apply eq_zero_of_two_smul (R := R)
  have hb1 :
      dot₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ (circ₂ a₂ b₂) c₂ -
        dot₁ (dot₁ b₁ a₁) c₁ ⊗ₜ[R] circ₂ (circ₂ b₂ a₂) c₂ -
        (dot₁ a₁ (dot₁ b₁ c₁) ⊗ₜ[R] circ₂ a₂ (circ₂ b₂ c₂) -
          dot₁ b₁ (dot₁ a₁ c₁) ⊗ₜ[R] circ₂ b₂ (circ₂ a₂ c₂)) = 0 := by
    have hls₂ : circ₂ (circ₂ a₂ b₂) c₂ - circ₂ (circ₂ b₂ a₂) c₂ -
        (circ₂ a₂ (circ₂ b₂ c₂) - circ₂ b₂ (circ₂ a₂ c₂)) = 0 := by
      have := sub_eq_zero.mpr (h₂.leftNovikov.left_symm a₂ b₂ c₂)
      calc _ = circ₂ (circ₂ a₂ b₂) c₂ - circ₂ a₂ (circ₂ b₂ c₂) -
            (circ₂ (circ₂ b₂ a₂) c₂ - circ₂ b₂ (circ₂ a₂ c₂)) := by abel
        _ = 0 := this
    rw [h₁.commAssoc.comm b₁ a₁, ← h₁.commAssoc.assoc a₁ b₁ c₁,
      ← h₁.commAssoc.assoc b₁ a₁ c₁, h₁.commAssoc.comm b₁ a₁,
      ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub,
      hls₂, TensorProduct.tmul_zero]
  have hb3 :
      circ₁ (circ₁ a₁ b₁) c₁ ⊗ₜ[R] dot₂ (dot₂ a₂ b₂) c₂ -
        circ₁ (circ₁ b₁ a₁) c₁ ⊗ₜ[R] dot₂ (dot₂ b₂ a₂) c₂ -
        (circ₁ a₁ (circ₁ b₁ c₁) ⊗ₜ[R] dot₂ a₂ (dot₂ b₂ c₂) -
          circ₁ b₁ (circ₁ a₁ c₁) ⊗ₜ[R] dot₂ b₂ (dot₂ a₂ c₂)) = 0 := by
    have hls₁ : circ₁ (circ₁ a₁ b₁) c₁ - circ₁ (circ₁ b₁ a₁) c₁ -
        (circ₁ a₁ (circ₁ b₁ c₁) - circ₁ b₁ (circ₁ a₁ c₁)) = 0 := by
      have := sub_eq_zero.mpr (h₁.leftNovikov.left_symm a₁ b₁ c₁)
      calc _ = circ₁ (circ₁ a₁ b₁) c₁ - circ₁ a₁ (circ₁ b₁ c₁) -
            (circ₁ (circ₁ b₁ a₁) c₁ - circ₁ b₁ (circ₁ a₁ c₁)) := by abel
        _ = 0 := this
    rw [h₂.commAssoc.comm b₂ a₂, ← h₂.commAssoc.assoc a₂ b₂ c₂,
      ← h₂.commAssoc.assoc b₂ a₂ c₂, h₂.commAssoc.comm b₂ a₂,
      ← TensorProduct.sub_tmul, ← TensorProduct.sub_tmul, ← TensorProduct.sub_tmul,
      hls₁, TensorProduct.zero_tmul]
  have smul_r (u : A₁) (v : A₂) : (2 : R) • (u ⊗ₜ[R] v) = u ⊗ₜ[R] ((2 : R) • v) := by
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  have ht1 : (2 : R) • (circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] dot₂ (circ₂ a₂ b₂) c₂) =
      circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ +
        circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ a₂ (dot₂ b₂ c₂) := by
    rw [smul_r, h₂.commAssoc.comm (circ₂ a₂ b₂) c₂,
      h₂.two_smul_dot_circ a₂ b₂ c₂, h₂.commAssoc.comm c₂ a₂, h₂.mul_circ_comm a₂ c₂ b₂,
      h₂.commAssoc.comm c₂ b₂, TensorProduct.tmul_add]
  have hm1 : (2 : R) • (circ₁ (dot₁ b₁ a₁) c₁ ⊗ₜ[R] dot₂ (circ₂ b₂ a₂) c₂) =
      circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ +
        circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ b₂ (dot₂ a₂ c₂) := by
    rw [h₁.commAssoc.comm b₁ a₁, smul_r, h₂.commAssoc.comm (circ₂ b₂ a₂) c₂,
      h₂.two_smul_dot_circ b₂ a₂ c₂, h₂.commAssoc.comm c₂ b₂, h₂.mul_circ_comm b₂ c₂ a₂,
      h₂.commAssoc.comm b₂ a₂, h₂.commAssoc.comm c₂ a₂, TensorProduct.tmul_add]
  have hm2 : (2 : R) • (dot₁ (circ₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂) =
      circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ +
        circ₁ a₁ (dot₁ b₁ c₁) ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ := by
    rw [TensorProduct.smul_tmul', h₁.commAssoc.comm (circ₁ a₁ b₁) c₁,
      h₁.two_smul_dot_circ a₁ b₁ c₁, h₁.commAssoc.comm c₁ a₁, h₁.mul_circ_comm a₁ c₁ b₁,
      h₁.commAssoc.comm c₁ b₁, TensorProduct.add_tmul]
  have hm3 : (2 : R) • (dot₁ (circ₁ b₁ a₁) c₁ ⊗ₜ[R] circ₂ (dot₂ b₂ a₂) c₂) =
      circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ +
        circ₁ b₁ (dot₁ a₁ c₁) ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ := by
    rw [h₂.commAssoc.comm b₂ a₂, TensorProduct.smul_tmul', h₁.commAssoc.comm (circ₁ b₁ a₁) c₁,
      h₁.two_smul_dot_circ b₁ a₁ c₁, h₁.commAssoc.comm c₁ b₁, h₁.mul_circ_comm b₁ c₁ a₁,
      h₁.commAssoc.comm b₁ a₁, h₁.commAssoc.comm c₁ a₁, TensorProduct.add_tmul]
  have hc1 : (2 : R) • (circ₁ a₁ (dot₁ b₁ c₁) ⊗ₜ[R] dot₂ a₂ (circ₂ b₂ c₂)) =
      circ₁ a₁ (dot₁ b₁ c₁) ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ +
        circ₁ a₁ (dot₁ b₁ c₁) ⊗ₜ[R] circ₂ b₂ (dot₂ a₂ c₂) := by
    rw [smul_r, h₂.two_smul_dot_circ b₂ c₂ a₂, TensorProduct.tmul_add]
  have hc2 : (2 : R) • (dot₁ a₁ (circ₁ b₁ c₁) ⊗ₜ[R] circ₂ a₂ (dot₂ b₂ c₂)) =
      circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ a₂ (dot₂ b₂ c₂) +
        circ₁ b₁ (dot₁ a₁ c₁) ⊗ₜ[R] circ₂ a₂ (dot₂ b₂ c₂) := by
    rw [TensorProduct.smul_tmul', h₁.two_smul_dot_circ b₁ c₁ a₁, TensorProduct.add_tmul]
  have hc3 : (2 : R) • (circ₁ b₁ (dot₁ a₁ c₁) ⊗ₜ[R] dot₂ b₂ (circ₂ a₂ c₂)) =
      circ₁ b₁ (dot₁ a₁ c₁) ⊗ₜ[R] circ₂ (dot₂ a₂ b₂) c₂ +
        circ₁ b₁ (dot₁ a₁ c₁) ⊗ₜ[R] circ₂ a₂ (dot₂ b₂ c₂) := by
    rw [smul_r, h₂.two_smul_dot_circ a₂ c₂ b₂, h₂.commAssoc.comm b₂ a₂,
      TensorProduct.tmul_add]
  have hc4 : (2 : R) • (dot₁ b₁ (circ₁ a₁ c₁) ⊗ₜ[R] circ₂ b₂ (dot₂ a₂ c₂)) =
      circ₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ b₂ (dot₂ a₂ c₂) +
        circ₁ a₁ (dot₁ b₁ c₁) ⊗ₜ[R] circ₂ b₂ (dot₂ a₂ c₂) := by
    rw [TensorProduct.smul_tmul', h₁.two_smul_dot_circ a₁ c₁ b₁, h₁.commAssoc.comm b₁ a₁,
      TensorProduct.add_tmul]
  simp only [C, map_add, LinearMap.add_apply, tensorCirc_tmul, smul_sub, smul_add,
    ht1, hm1, hm2, hm3, hc1, hc2, hc3, hc4]
  have hb1' := congrArg ((2 : R) • ·) hb1
  have hb3' := congrArg ((2 : R) • ·) hb3
  simp only [smul_sub, smul_zero] at hb1' hb3'
  calc _ = ((2 : R) • (dot₁ (dot₁ a₁ b₁) c₁ ⊗ₜ[R] circ₂ (circ₂ a₂ b₂) c₂) -
        (2 : R) • (dot₁ (dot₁ b₁ a₁) c₁ ⊗ₜ[R] circ₂ (circ₂ b₂ a₂) c₂) -
        ((2 : R) • (dot₁ a₁ (dot₁ b₁ c₁) ⊗ₜ[R] circ₂ a₂ (circ₂ b₂ c₂)) -
          (2 : R) • (dot₁ b₁ (dot₁ a₁ c₁) ⊗ₜ[R] circ₂ b₂ (circ₂ a₂ c₂)))) +
        ((2 : R) • (circ₁ (circ₁ a₁ b₁) c₁ ⊗ₜ[R] dot₂ (dot₂ a₂ b₂) c₂) -
          (2 : R) • (circ₁ (circ₁ b₁ a₁) c₁ ⊗ₜ[R] dot₂ (dot₂ b₂ a₂) c₂) -
          ((2 : R) • (circ₁ a₁ (circ₁ b₁ c₁) ⊗ₜ[R] dot₂ a₂ (dot₂ b₂ c₂)) -
            (2 : R) • (circ₁ b₁ (circ₁ a₁ c₁) ⊗ₜ[R] dot₂ b₂ (dot₂ a₂ c₂)))) := by abel
    _ = 0 := by rw [hb1', hb3', add_zero]

/-- The tensor Novikov multiplication `tensorCirc dot₁ circ₁ dot₂ circ₂` of two transposed
Novikov-Poisson algebras is a left Novikov bilinear operation when `2` is invertible. -/
theorem IsTransposedNovikovPoisson.isLeftNovikovBilin_tensorCirc [Invertible (2 : R)]
    {dot₁ circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {dot₂ circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : IsTransposedNovikovPoisson dot₁ circ₁) (h₂ : IsTransposedNovikovPoisson dot₂ circ₂) :
    IsLeftNovikovBilin (tensorCirc dot₁ circ₁ dot₂ circ₂) := by
  rw [isLeftNovikovBilin_iff]
  refine ⟨fun x y z ↦ sub_eq_zero.mp ?_, fun x y z ↦ sub_eq_zero.mp ?_⟩
  · refine tensor_eq_zero_of_tmul₃
      (fun x y z ↦
        let C := tensorCirc dot₁ circ₁ dot₂ circ₂
        C (C x y) z - C x (C y z) - (C (C y x) z - C y (C x z)))
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (tensorCirc_left_symm_tmul h₁ h₂) x y z
  · refine tensor_eq_zero_of_tmul₃
      (fun x y z ↦
        let C := tensorCirc dot₁ circ₁ dot₂ circ₂
        C (C x y) z - C (C x z) y)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun a₁ a₂ b₁ b₂ c₁ c₂ ↦ ?_) x y z
    simp only [map_add, LinearMap.add_apply, tensorCirc_tmul]
    rw [dot_right_comm_aux h₁.commAssoc a₁ b₁ c₁, dot_right_comm_aux h₂.commAssoc a₂ b₂ c₂,
      h₂.leftNovikov.mul_right_comm a₂ b₂ c₂, h₁.leftNovikov.mul_right_comm a₁ b₁ c₁,
      h₁.mul_circ_comm a₁ b₁ c₁, dot_circ_right_comm_aux h₂ a₂ b₂ c₂,
      dot_circ_right_comm_aux h₁ a₁ b₁ c₁, h₂.mul_circ_comm a₂ b₂ c₂]
    abel

/-- The tensor product `(A₁ ⊗[R] A₂, tensorBilin dot₁ dot₂, tensorCirc dot₁ circ₁ dot₂ circ₂)` of
two transposed Novikov-Poisson algebras is a transposed Novikov-Poisson algebra when `2` is
invertible. -/
theorem IsTransposedNovikovPoisson.tensor [Invertible (2 : R)]
    {dot₁ circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {dot₂ circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : IsTransposedNovikovPoisson dot₁ circ₁) (h₂ : IsTransposedNovikovPoisson dot₂ circ₂) :
    IsTransposedNovikovPoisson (tensorBilin dot₁ dot₂) (tensorCirc dot₁ circ₁ dot₂ circ₂) := by
  rw [isTransposedNovikovPoisson_iff]
  refine ⟨h₁.commAssoc.tensorBilin h₂.commAssoc, h₁.isLeftNovikovBilin_tensorCirc h₂,
    fun x y z ↦ sub_eq_zero.mp ?_, fun x y z ↦ sub_eq_zero.mp ?_⟩
  · refine tensor_eq_zero_of_tmul₃
      (fun x y z ↦
        let D := tensorBilin dot₁ dot₂
        let C := tensorCirc dot₁ circ₁ dot₂ circ₂
        C (D x y) z - C (D x z) y)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ ↦ by simp; abel)
      (fun a₁ a₂ b₁ b₂ c₁ c₂ ↦ ?_) x y z
    simp only [tensorBilin_tmul, tensorCirc_tmul]
    rw [dot_right_comm_aux h₁.commAssoc a₁ b₁ c₁, dot_right_comm_aux h₂.commAssoc a₂ b₂ c₂,
      h₁.mul_circ_comm a₁ b₁ c₁, h₂.mul_circ_comm a₂ b₂ c₂, sub_self]
  · refine tensor_eq_zero_of_tmul₃
      (fun x y z ↦
        let D := tensorBilin dot₁ dot₂
        let C := tensorCirc dot₁ circ₁ dot₂ circ₂
        (2 : ℕ) • D z (C x y) - (C (D z x) y + C x (D z y)))
      (fun _ _ _ _ ↦ by simp [two_nsmul]; abel)
      (fun _ _ _ _ ↦ by simp [two_nsmul]; abel)
      (fun _ _ _ _ ↦ by simp [two_nsmul]; abel)
      (fun a₁ a₂ b₁ b₂ c₁ c₂ ↦ ?_) x y z
    have htmul1 : (2 : ℕ) • (dot₁ c₁ (dot₁ a₁ b₁) ⊗ₜ[R] dot₂ c₂ (circ₂ a₂ b₂)) =
        dot₁ c₁ (dot₁ a₁ b₁) ⊗ₜ[R] (circ₂ (dot₂ c₂ a₂) b₂ + circ₂ a₂ (dot₂ c₂ b₂)) := by
      rw [← Nat.cast_smul_eq_nsmul R, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        Nat.cast_smul_eq_nsmul, h₂.two_nsmul_dot_circ a₂ b₂ c₂]
    have htmul2 : (2 : ℕ) • (dot₁ c₁ (circ₁ a₁ b₁) ⊗ₜ[R] dot₂ c₂ (dot₂ a₂ b₂)) =
        (circ₁ (dot₁ c₁ a₁) b₁ + circ₁ a₁ (dot₁ c₁ b₁)) ⊗ₜ[R] dot₂ c₂ (dot₂ a₂ b₂) := by
      rw [← Nat.cast_smul_eq_nsmul R, TensorProduct.smul_tmul',
        Nat.cast_smul_eq_nsmul, h₁.two_nsmul_dot_circ a₁ b₁ c₁]
    simp only [tensorCirc_tmul, map_add, tensorBilin_tmul, nsmul_add, htmul1, htmul2,
      TensorProduct.tmul_add, TensorProduct.add_tmul]
    have ha₁' : dot₁ a₁ (dot₁ c₁ b₁) = dot₁ (dot₁ c₁ a₁) b₁ := by
      rw [← dot_left_comm_aux h₁.commAssoc c₁ a₁ b₁, h₁.commAssoc.assoc]
    have ha₂' : dot₂ a₂ (dot₂ c₂ b₂) = dot₂ (dot₂ c₂ a₂) b₂ := by
      rw [← dot_left_comm_aux h₂.commAssoc c₂ a₂ b₂, h₂.commAssoc.assoc]
    rw [← h₁.commAssoc.assoc c₁ a₁ b₁, ← h₂.commAssoc.assoc c₂ a₂ b₂, ha₁', ha₂']
    abel

end TensorProducts

/-! ### 2. Deformations, Kantor products, and combined rescalings -/

section DeformationsAndKantor

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma circ_circ_dot_sub_aux {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z u : A) :
    circ (circ x y) (dot u z) - circ (circ y x) (dot u z) =
      circ (dot u x) (circ y z) - circ (dot u y) (circ x z) := by
  have expand (a b : A) :
      (2 : ℕ) • (2 : ℕ) • dot u (circ (circ a b) z) =
        circ (circ (dot u a) b) z + circ (circ a (dot u b)) z +
          (2 : ℕ) • circ (circ a b) (dot u z) := by
    rw [h.two_nsmul_dot_circ (circ a b) z u, nsmul_add, two_nsmul (circ (dot u (circ a b)) z),
      ← LinearMap.add_apply, ← map_add, ← two_nsmul, h.two_nsmul_dot_circ a b u,
      map_add, LinearMap.add_apply]
  have expand_r (a b : A) :
      (2 : ℕ) • (2 : ℕ) • dot u (circ a (circ b z)) =
        (2 : ℕ) • circ (dot u a) (circ b z) + circ a (circ (dot u b) z) +
          circ a (circ b (dot u z)) := by
    rw [h.two_nsmul_dot_circ a (circ b z) u, nsmul_add, two_nsmul (circ a (dot u (circ b z))),
      ← map_add, ← two_nsmul, h.two_nsmul_dot_circ b z u, map_add, add_assoc]
  have hzero :
      (2 : ℕ) • (2 : ℕ) • dot u (circ (circ x y) z) -
        (2 : ℕ) • (2 : ℕ) • dot u (circ x (circ y z)) -
        ((2 : ℕ) • (2 : ℕ) • dot u (circ (circ y x) z) -
          (2 : ℕ) • (2 : ℕ) • dot u (circ y (circ x z))) = 0 := by
    rw [← nsmul_sub, ← nsmul_sub, ← nsmul_sub, ← nsmul_sub, ← nsmul_sub, ← nsmul_sub,
      ← map_sub, ← map_sub, ← map_sub, h.leftNovikov.left_symm x y z, sub_self, map_zero,
      nsmul_zero, nsmul_zero]
  rw [expand x y, expand_r x y, expand y x, expand_r y x] at hzero
  simp only [two_nsmul] at hzero
  have hls1 := sub_eq_zero.mpr (h.leftNovikov.left_symm (dot u x) y z)
  have hls2 := sub_eq_zero.mpr (h.leftNovikov.left_symm x (dot u y) z)
  have hls3 := sub_eq_zero.mpr (h.leftNovikov.left_symm x y (dot u z))
  apply sub_eq_zero.mp
  calc circ (circ x y) (dot u z) - circ (circ y x) (dot u z) -
        (circ (dot u x) (circ y z) - circ (dot u y) (circ x z))
      = (circ (circ (dot u x) y) z + circ (circ x (dot u y)) z +
          (circ (circ x y) (dot u z) + circ (circ x y) (dot u z)) -
          (circ (dot u x) (circ y z) + circ (dot u x) (circ y z) +
            circ x (circ (dot u y) z) + circ x (circ y (dot u z))) -
          (circ (circ (dot u y) x) z + circ (circ y (dot u x)) z +
            (circ (circ y x) (dot u z) + circ (circ y x) (dot u z)) -
            (circ (dot u y) (circ x z) + circ (dot u y) (circ x z) +
              circ y (circ (dot u x) z) + circ y (circ x (dot u z))))) -
        (circ (circ (dot u x) y) z - circ (dot u x) (circ y z) -
          (circ (circ y (dot u x)) z - circ y (circ (dot u x) z))) -
        (circ (circ x (dot u y)) z - circ x (circ (dot u y) z) -
          (circ (circ (dot u y) x) z - circ (dot u y) (circ x z))) -
        (circ (circ x y) (dot u z) - circ x (circ y (dot u z)) -
          (circ (circ y x) (dot u z) - circ y (circ x (dot u z)))) := by abel
    _ = 0 := by rw [hzero, hls1, hls2, hls3]; abel

/-- Element-rescaling of the commutative associative product preserves the transposed
Novikov-Poisson axioms with the same Novikov product. -/
theorem IsTransposedNovikovPoisson.rescale_left {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (p : A) :
    IsTransposedNovikovPoisson (rescaleBilin dot dot p) circ := by
  rw [isTransposedNovikovPoisson_iff]
  refine ⟨?_, h.leftNovikov, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [isCommAssocBilin_iff]
    refine ⟨fun x y z ↦ ?_, fun x y ↦ by simp [h.commAssoc.comm x y]⟩
    simp only [rescaleBilin_apply]
    congr 1
    rw [h.commAssoc.assoc p (dot x y) z, h.commAssoc.assoc x y z,
      dot_left_comm_aux h.commAssoc p x (dot y z)]
  · simp only [rescaleBilin_apply, ← h.commAssoc.assoc p x y, ← h.commAssoc.assoc p x z,
      h.mul_circ_comm (dot p x) y z]
  · simp only [rescaleBilin_apply, ← h.commAssoc.assoc p z x, ← h.commAssoc.assoc p z y,
      ← h.commAssoc.assoc p z (circ x y), h.two_nsmul_dot_circ x y (dot p z)]

/-- Scalar rescaling of the commutative associative product preserves the transposed
Novikov-Poisson axioms with the same Novikov product. -/
theorem IsTransposedNovikovPoisson.smul_left {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (r : R) :
    IsTransposedNovikovPoisson (r • dot) circ := by
  rw [isTransposedNovikovPoisson_iff]
  refine ⟨?_, h.leftNovikov, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [isCommAssocBilin_iff]
    exact ⟨fun x y z ↦ by simp [smul_smul, h.commAssoc.assoc],
      fun x y ↦ by simp [h.commAssoc.comm x y]⟩
  · simp [h.mul_circ_comm x y z]
  · simp only [LinearMap.smul_apply, map_smul, ← smul_add, ← h.two_nsmul_dot_circ x y z,
      smul_comm r (2 : ℕ)]

/-- Scalar rescaling of the Novikov product preserves the transposed Novikov-Poisson axioms with
the same commutative associative product. -/
theorem IsTransposedNovikovPoisson.smul_right {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (q : R) :
    IsTransposedNovikovPoisson dot (q • circ) := by
  rw [isTransposedNovikovPoisson_iff]
  refine ⟨h.commAssoc, ?_, fun x y z ↦ by simp [h.mul_circ_comm x y z], fun x y z ↦ ?_⟩
  · rw [isLeftNovikovBilin_iff]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ by simp [smul_smul, h.leftNovikov.mul_right_comm x y z]⟩
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← smul_sub,
      h.leftNovikov.left_symm x y z]
  · simp only [LinearMap.smul_apply, map_smul, ← smul_add, ← h.two_nsmul_dot_circ x y z,
      smul_comm (2 : ℕ) q]

private lemma isLeftNovikovBilin_add_of_tnp [Invertible (2 : R)] {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) :
    IsLeftNovikovBilin (circ + dot) := by
  rw [isLeftNovikovBilin_iff]
  refine ⟨fun x y z ↦ sub_eq_zero.mp ?_, fun x y z ↦ ?_⟩
  · apply eq_zero_of_two_smul (R := R)
    have hls := congrArg ((2 : R) • ·) (sub_eq_zero.mpr (h.leftNovikov.left_symm x y z))
    simp only [smul_sub, smul_zero] at hls
    have hd1 : (2 : R) • dot (circ x y) z = circ (dot x y) z + circ x (dot y z) := by
      rw [h.commAssoc.comm (circ x y) z, h.two_smul_dot_circ x y z,
        h.commAssoc.comm z x, h.mul_circ_comm x z y, h.commAssoc.comm z y]
    have hd2 : (2 : R) • dot (circ y x) z = circ (dot x y) z + circ y (dot x z) := by
      rw [h.commAssoc.comm (circ y x) z, h.two_smul_dot_circ y x z,
        h.commAssoc.comm z y, h.mul_circ_comm y z x, h.commAssoc.comm y x, h.commAssoc.comm z x]
    have hd3 : (2 : R) • dot x (circ y z) = circ (dot x y) z + circ y (dot x z) :=
      h.two_smul_dot_circ y z x
    have hd4 : (2 : R) • dot y (circ x z) = circ (dot x y) z + circ x (dot y z) := by
      rw [h.two_smul_dot_circ x z y, h.commAssoc.comm y x]
    simp only [LinearMap.add_apply, map_add, smul_sub, smul_add, hd1, hd2, hd3, hd4,
      h.commAssoc.assoc, h.commAssoc.comm y x, dot_left_comm_aux h.commAssoc y x z]
    rw [show (2 : R) • circ x (dot y z) = circ x (dot y z) + circ x (dot y z) from
        two_smul R _,
      show (2 : R) • circ y (dot x z) = circ y (dot x z) + circ y (dot x z) from
        two_smul R _]
    calc _ = ((2 : R) • circ (circ x y) z - (2 : R) • circ x (circ y z) -
          ((2 : R) • circ (circ y x) z - (2 : R) • circ y (circ x z))) := by abel
      _ = 0 := hls
  · simp only [LinearMap.add_apply, map_add]
    rw [h.leftNovikov.mul_right_comm x y z, h.mul_circ_comm x y z,
      dot_circ_right_comm_aux h x y z, dot_right_comm_aux h.commAssoc x y z]

/-- Deforming `circ` by an algebra element `p : A` via `x ∘_p y = x ∘ y + p · (x · y)` yields a
left Novikov multiplication when `2` is invertible. -/
theorem IsTransposedNovikovPoisson.isLeftNovikovBilin_deformCirc [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p : A) :
    IsLeftNovikovBilin (deformCirc dot circ p) := by
  rw [deformCirc_def]
  exact isLeftNovikovBilin_add_of_tnp (h.rescale_left p)

/-- Deforming `circ` by a scalar multiple `r • dot` via `x ∘_r y = x ∘ y + r • (x · y)` yields a
left Novikov multiplication when `2` is invertible. -/
theorem IsTransposedNovikovPoisson.isLeftNovikovBilin_add_smul [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (r : R) :
    IsLeftNovikovBilin (circ + r • dot) :=
  isLeftNovikovBilin_add_of_tnp (h.smul_left r)

/-- At `p = 0`, the linear deformation `deformCirc dot circ 0` recovers `circ`. -/
@[simp]
theorem deformCirc_zero (dot circ : A →ₗ[R] A →ₗ[R] A) :
    deformCirc dot circ 0 = circ := by
  ext x y
  simp

/-- Unified scalar-or-element rescaling of a bilinear operation `op` with respect to `dot`:
given `Sum.inl r` (a scalar `r : R`), yields `r • op`; given `Sum.inr p` (an algebra element
`p : A`), yields `rescaleBilin dot op p`. -/
def sumScale (dot op : A →ₗ[R] A →ₗ[R] A) : R ⊕ A → A →ₗ[R] A →ₗ[R] A
  | Sum.inl r => r • op
  | Sum.inr p => rescaleBilin dot op p

@[simp]
theorem sumScale_inl (dot op : A →ₗ[R] A →ₗ[R] A) (r : R) :
    sumScale dot op (Sum.inl r) = r • op := by rfl

@[simp]
theorem sumScale_inr (dot op : A →ₗ[R] A →ₗ[R] A) (p : A) :
    sumScale dot op (Sum.inr p) = rescaleBilin dot op p := by rfl

/-- For any element `q : A` in a transposed Novikov-Poisson algebra `(A, dot, circ)` with `2`
invertible, `(A, dot, deformCirc dot circ q)` is a transposed Novikov-Poisson algebra (the `(1, A)`
case with `dot` unchanged). -/
theorem IsTransposedNovikovPoisson.deformCirc [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (q : A) :
    IsTransposedNovikovPoisson dot (Papers.arxiv_2602_12519.deformCirc dot circ q) := by
  rw [isTransposedNovikovPoisson_iff]
  refine ⟨h.commAssoc, h.isLeftNovikovBilin_deformCirc q, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [deformCirc_apply, h.mul_circ_comm x y z,
      dot_right_comm_aux h.commAssoc x y z]
  · simp only [deformCirc_apply, map_add, nsmul_add, h.two_nsmul_dot_circ x y z, two_nsmul]
    have hdot1 : dot z (dot q (dot x y)) = dot q (dot (dot z x) y) := by
      rw [dot_left_comm_aux h.commAssoc z q (dot x y), ← h.commAssoc.assoc z x y]
    have hdot2 : dot z (dot q (dot x y)) = dot q (dot x (dot z y)) := by
      rw [dot_left_comm_aux h.commAssoc z q (dot x y), dot_left_comm_aux h.commAssoc z x y]
    rw [congrArg₂ (· + ·) hdot1 hdot2]
    abel

/-- For any elements `p, q : A` in a transposed Novikov-Poisson algebra `(A, dot, circ)` with `2`
invertible, `(A, rescaleBilin dot dot p, deformCirc dot circ q)` is a transposed Novikov-Poisson
algebra. -/
theorem IsTransposedNovikovPoisson.rescale_deformCirc [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p q : A) :
    IsTransposedNovikovPoisson (rescaleBilin dot dot p)
      (Papers.arxiv_2602_12519.deformCirc dot circ q) :=
  (h.deformCirc q).rescale_left p

/-- Mixed `(scalar, element)` global deformation: for `r : R` and `q : A` with `2` invertible,
`(A, r • dot, deformCirc dot circ q)` is a transposed Novikov-Poisson algebra. -/
theorem IsTransposedNovikovPoisson.smul_deformCirc [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (r : R) (q : A) :
    IsTransposedNovikovPoisson (r • dot) (Papers.arxiv_2602_12519.deformCirc dot circ q) :=
  (h.deformCirc q).smul_left r

/-- For any scalars `r, s : R` in a transposed Novikov-Poisson algebra `(A, dot, circ)` with `2`
invertible, `(A, r • dot, circ + s • dot)` is a transposed Novikov-Poisson algebra. -/
theorem IsTransposedNovikovPoisson.smul_add_smul [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (r s : R) :
    IsTransposedNovikovPoisson (r • dot) (circ + s • dot) := by
  rw [isTransposedNovikovPoisson_iff]
  have hr := h.smul_left r
  refine ⟨hr.commAssoc, h.isLeftNovikovBilin_add_smul s, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul,
      h.mul_circ_comm x y z, dot_right_comm_aux h.commAssoc x y z]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_smul,
      nsmul_add]
    have hcirc : (2 : ℕ) • (r • dot z (circ x y)) =
        r • circ (dot z x) y + r • circ x (dot z y) := by
      rw [smul_comm (2 : ℕ) r, h.two_nsmul_dot_circ x y z, smul_add]
    have hdot1 : dot z (dot x y) = dot (dot z x) y := (h.commAssoc.assoc z x y).symm
    have hdot2 : dot x (dot z y) = dot (dot z x) y := by
      rw [← dot_left_comm_aux h.commAssoc z x y, hdot1]
    simp only [hcirc, two_nsmul, smul_add, smul_smul, hdot1, hdot2, mul_comm s r]
    abel

/-- Mixed `(element, scalar)` global deformation: for `p : A` and `s : R` with `2` invertible,
`(A, rescaleBilin dot dot p, circ + s • dot)` is a transposed Novikov-Poisson algebra. -/
theorem IsTransposedNovikovPoisson.rescale_add_smul [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p : A) (s : R) :
    IsTransposedNovikovPoisson (rescaleBilin dot dot p) (circ + s • dot) := by
  have hs := (h.smul_add_smul 1 s).rescale_left p
  rwa [one_smul] at hs

private lemma IsTransposedNovikovPoisson.add_sumScale [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (q : R ⊕ A) :
    IsTransposedNovikovPoisson dot (circ + sumScale dot dot q) := by
  rcases q with s | q
  · have hs := h.smul_add_smul 1 s
    rwa [one_smul] at hs
  · simpa only [sumScale_inr, ← deformCirc_def] using h.deformCirc q

private lemma IsTransposedNovikovPoisson.sumScale_left
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p : R ⊕ A) :
    IsTransposedNovikovPoisson (sumScale dot dot p) circ := by
  rcases p with r | p
  · exact h.smul_left r
  · exact h.rescale_left p

/-- Unified global deformation theorem for all independent scalar/algebra parameter choices
`p, q : R ⊕ A` (`(A, ·_p, ∘_q)` is transposed Novikov-Poisson). -/
theorem IsTransposedNovikovPoisson.globalDeform [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p q : R ⊕ A) :
    IsTransposedNovikovPoisson (sumScale dot dot p) (circ + sumScale dot dot q) :=
  (h.add_sumScale q).sumScale_left p

/-- In a transposed Novikov-Poisson algebra `(A, dot, circ)`, the left Kantor product
`[dot, circ]_u` simplifies to `(x, y) ↦ -dot u (circ x y)`. -/
theorem IsTransposedNovikovPoisson.leftKantorProduct_dot_circ_apply
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (u x y : A) :
    leftKantorProduct dot circ u x y = -dot u (circ x y) := by
  rw [leftKantorProduct_apply, sub_sub, ← h.two_nsmul_dot_circ x y u, two_nsmul]
  abel

/-- In a transposed Novikov-Poisson algebra `(A, dot, circ)` with `2` invertible, the left Kantor
product `[circ, dot]_u` simplifies to `(x, y) ↦ -circ (dot x y) u`. -/
theorem IsTransposedNovikovPoisson.leftKantorProduct_circ_dot_apply [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (u x y : A) :
    leftKantorProduct circ dot u x y = -circ (dot x y) u := by
  have h1 : dot (circ u x) y = dot x (circ u y) := by
    rw [dot_circ_right_comm_aux h u x y, h.commAssoc.comm (circ u y) x]
  rw [leftKantorProduct_apply, h1, sub_sub, ← two_nsmul, h.two_nsmul_dot_circ u y x,
    h.mul_circ_comm x u y]
  abel

/-- In a transposed Novikov-Poisson algebra `(A, dot, circ)` with `2` invertible, the left Kantor
product `[circ, dot]_u` is commutative and associative. -/
theorem IsTransposedNovikovPoisson.isCommAssocBilin_leftKantorProduct_circ_dot [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (u : A) :
    IsCommAssocBilin (leftKantorProduct circ dot u) := by
  rw [isCommAssocBilin_iff]
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · simp only [h.leftKantorProduct_circ_dot_apply u, map_neg, LinearMap.neg_apply, neg_neg]
    have hstep : dot (circ (dot x y) u) z = dot x (circ (dot y z) u) := by
      rw [dot_circ_right_comm_aux h (dot x y) u z, h.commAssoc.comm x y,
        h.mul_circ_comm y x z, dot_circ_right_comm_aux h (dot y z) x u,
        h.commAssoc.comm (circ (dot y z) u) x]
    rw [hstep]
  · simp only [h.leftKantorProduct_circ_dot_apply u, h.commAssoc.comm x y]

/-- For any fixed element `u : A` in a transposed Novikov-Poisson algebra `(A, dot, circ)` with `2`
invertible, `(A, leftKantorProduct dot circ u)` is a left Novikov algebra. -/
theorem IsTransposedNovikovPoisson.isLeftNovikovBilin_leftKantorProduct_dot_circ
    [Invertible (2 : R)] {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (u : A) :
    IsLeftNovikovBilin (leftKantorProduct dot circ u) := by
  rw [isLeftNovikovBilin_iff]
  refine ⟨fun x y z ↦ sub_eq_zero.mp ?_, fun x y z ↦ ?_⟩
  · simp only [h.leftKantorProduct_dot_circ_apply u, map_neg, LinearMap.neg_apply, neg_neg]
    rw [← map_sub, ← map_sub, ← map_sub]
    suffices hin :
        (2 : R) • (circ (dot u (circ x y)) z - circ x (dot u (circ y z)) -
          (circ (dot u (circ y x)) z - circ y (dot u (circ x z)))) = 0 by
      rw [eq_zero_of_two_smul hin, map_zero]
    have hxy : (2 : R) • circ (dot u (circ x y)) z =
        circ (circ (dot u x) y) z + circ (circ x (dot u y)) z := by
      rw [← LinearMap.smul_apply, ← map_smul, h.two_smul_dot_circ x y u,
        map_add, LinearMap.add_apply]
    have hyx : (2 : R) • circ (dot u (circ y x)) z =
        circ (circ (dot u y) x) z + circ (circ y (dot u x)) z := by
      rw [← LinearMap.smul_apply, ← map_smul, h.two_smul_dot_circ y x u,
        map_add, LinearMap.add_apply]
    have hyz : (2 : R) • circ x (dot u (circ y z)) =
        circ x (circ (dot u y) z) + circ x (circ y (dot u z)) := by
      rw [← map_smul, h.two_smul_dot_circ y z u, map_add]
    have hxz : (2 : R) • circ y (dot u (circ x z)) =
        circ y (circ (dot u x) z) + circ y (circ x (dot u z)) := by
      rw [← map_smul, h.two_smul_dot_circ x z u, map_add]
    have hls1 := sub_eq_zero.mpr (h.leftNovikov.left_symm (dot u x) y z)
    have hls2 := sub_eq_zero.mpr (h.leftNovikov.left_symm x (dot u y) z)
    have hls3 := sub_eq_zero.mpr (h.leftNovikov.left_symm x y (dot u z))
    have htid3 := sub_eq_zero.mpr (circ_circ_dot_sub_aux h x y z u)
    simp only [smul_sub, hxy, hyx, hyz, hxz]
    calc _ = (circ (circ (dot u x) y) z - circ (dot u x) (circ y z) -
            (circ (circ y (dot u x)) z - circ y (circ (dot u x) z))) +
          (circ (circ x (dot u y)) z - circ x (circ (dot u y) z) -
            (circ (circ (dot u y) x) z - circ (dot u y) (circ x z))) +
          (circ (circ x y) (dot u z) - circ x (circ y (dot u z)) -
            (circ (circ y x) (dot u z) - circ y (circ x (dot u z)))) -
          (circ (circ x y) (dot u z) - circ (circ y x) (dot u z) -
            (circ (dot u x) (circ y z) - circ (dot u y) (circ x z))) := by abel
      _ = 0 := by rw [hls1, hls2, hls3, htid3]; abel
  · simp only [h.leftKantorProduct_dot_circ_apply u, map_neg, LinearMap.neg_apply, neg_neg]
    rw [h.commAssoc.comm u (circ x y), h.mul_circ_comm (circ x y) u z,
      dot_circ_right_comm_aux h x y z, ← h.mul_circ_comm (circ x z) u y,
      h.commAssoc.comm (circ x z) u]

/-- For any fixed element `u : A` in a transposed Novikov-Poisson algebra `(A, dot, circ)` with `2`
invertible, `(A, dot, leftKantorProduct dot circ u)` is also a transposed Novikov-Poisson
algebra. -/
theorem IsTransposedNovikovPoisson.leftKantorProduct [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (u : A) :
    IsTransposedNovikovPoisson dot (Papers.arxiv_2602_12519.leftKantorProduct dot circ u) := by
  rw [isTransposedNovikovPoisson_iff]
  refine ⟨h.commAssoc, h.isLeftNovikovBilin_leftKantorProduct_dot_circ u,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [h.leftKantorProduct_dot_circ_apply u, h.mul_circ_comm x y z]
  · simp only [h.leftKantorProduct_dot_circ_apply u, map_neg, two_nsmul]
    rw [dot_left_comm_aux h.commAssoc z u (circ x y), ← neg_add, ← map_add, ← two_nsmul,
      h.two_nsmul_dot_circ x y z, map_add, neg_add]

/-- Element-rescaling of the Novikov product `rescaleBilin dot circ q` preserves the transposed
Novikov-Poisson structure when `2` is invertible. -/
theorem IsTransposedNovikovPoisson.rescale_right [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (q : A) :
    IsTransposedNovikovPoisson dot (rescaleBilin dot circ q) := by
  have heq : rescaleBilin dot circ q =
      Papers.arxiv_2602_12519.leftKantorProduct dot circ (-q) := by
    ext x y
    simp [h.leftKantorProduct_dot_circ_apply (-q) x y]
  rw [heq]
  exact h.leftKantorProduct (-q)

private lemma IsTransposedNovikovPoisson.sumScale_right [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (q : R ⊕ A) :
    IsTransposedNovikovPoisson dot (sumScale dot circ q) := by
  rcases q with q | q
  · exact h.smul_right q
  · exact h.rescale_right q

/-- Unified three-parameter rescaling and deformation for arbitrary independent choices
`p, q, r : R ⊕ A`: `(A, ·_p, ∘_{q,r})` is a transposed Novikov-Poisson algebra. -/
theorem IsTransposedNovikovPoisson.tripleDeform [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p q r : R ⊕ A) :
    IsTransposedNovikovPoisson (sumScale dot dot p)
      (sumScale dot circ q + sumScale dot dot r) :=
  (h.sumScale_right q).globalDeform p r

/-- Combined `(1, A, A)` rescaling and deformation with `dot` unchanged: for `q, r : A`,
`(A, dot, rescaleBilin dot circ q + rescaleBilin dot dot r)` is transposed Novikov-Poisson. -/
theorem IsTransposedNovikovPoisson.dot_rescale_add_rescale [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (q r : A) :
    IsTransposedNovikovPoisson dot (rescaleBilin dot circ q + rescaleBilin dot dot r) := by
  have h0 := h.tripleDeform (Sum.inl 1) (Sum.inr q) (Sum.inr r)
  simpa only [sumScale_inl, sumScale_inr, one_smul] using h0

/-- Combined `(A, A, A)` three-element rescaling and deformation: for any `p, q, r : A` in a
transposed Novikov-Poisson algebra `(A, dot, circ)` with `2` invertible,
`(A, rescaleBilin dot dot p, rescaleBilin dot circ q + rescaleBilin dot dot r)` is a transposed
Novikov-Poisson algebra. -/
theorem IsTransposedNovikovPoisson.rescale_add_rescale [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p q r : A) :
    IsTransposedNovikovPoisson (rescaleBilin dot dot p)
      (rescaleBilin dot circ q + rescaleBilin dot dot r) :=
  h.tripleDeform (Sum.inr p) (Sum.inr q) (Sum.inr r)

/-- Combined `(R, R, R)` three-scalar rescaling and deformation: for any `p, q, r : R` in a
transposed Novikov-Poisson algebra `(A, dot, circ)` with `2` invertible,
`(A, p • dot, q • circ + r • dot)` is a transposed Novikov-Poisson algebra. -/
theorem IsTransposedNovikovPoisson.smul_smul_add_smul [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (p q r : R) :
    IsTransposedNovikovPoisson (p • dot) (q • circ + r • dot) :=
  h.tripleDeform (Sum.inl p) (Sum.inl q) (Sum.inl r)

/-- Combined `(R, A, A)` mixed rescaling and deformation. -/
theorem IsTransposedNovikovPoisson.smul_rescale_add_rescale [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (p : R) (q r : A) :
    IsTransposedNovikovPoisson (p • dot) (rescaleBilin dot circ q + rescaleBilin dot dot r) :=
  h.tripleDeform (Sum.inl p) (Sum.inr q) (Sum.inr r)

/-- Combined `(A, R, A)` mixed rescaling and deformation. -/
theorem IsTransposedNovikovPoisson.rescale_smul_add_rescale [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (p : A) (q : R) (r : A) :
    IsTransposedNovikovPoisson (rescaleBilin dot dot p) (q • circ + rescaleBilin dot dot r) :=
  h.tripleDeform (Sum.inr p) (Sum.inl q) (Sum.inr r)

/-- Combined `(A, A, R)` mixed rescaling and deformation. -/
theorem IsTransposedNovikovPoisson.rescale_rescale_add_smul [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (p q : A) (r : R) :
    IsTransposedNovikovPoisson (rescaleBilin dot dot p) (rescaleBilin dot circ q + r • dot) :=
  h.tripleDeform (Sum.inr p) (Sum.inr q) (Sum.inl r)

/-- Combined `(R, R, A)` mixed rescaling and deformation. -/
theorem IsTransposedNovikovPoisson.smul_smul_add_rescale [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (p q : R) (r : A) :
    IsTransposedNovikovPoisson (p • dot) (q • circ + rescaleBilin dot dot r) :=
  h.tripleDeform (Sum.inl p) (Sum.inl q) (Sum.inr r)

/-- Combined `(R, A, R)` mixed rescaling and deformation. -/
theorem IsTransposedNovikovPoisson.smul_rescale_add_smul [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (p : R) (q : A) (r : R) :
    IsTransposedNovikovPoisson (p • dot) (rescaleBilin dot circ q + r • dot) :=
  h.tripleDeform (Sum.inl p) (Sum.inr q) (Sum.inl r)

/-- Combined `(A, R, R)` mixed rescaling and deformation. -/
theorem IsTransposedNovikovPoisson.rescale_smul_add_smul [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (p : A) (q r : R) :
    IsTransposedNovikovPoisson (rescaleBilin dot dot p) (q • circ + r • dot) :=
  h.tripleDeform (Sum.inr p) (Sum.inl q) (Sum.inl r)

end DeformationsAndKantor

end Papers.arxiv_2602_12519
