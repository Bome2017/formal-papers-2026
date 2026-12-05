module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun
   Chen, "$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations",
   arXiv:2606.04041 (v1), https://arxiv.org/abs/2606.04041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2606.04041/README.md.
-/

public import Papers.arxiv_2606_04041.Defs

/-!
# Dual $(\omega)$-Pre-Lie Algebra Structures and Generalized Yang--Baxter Equations

This file formalizes Section 2 of Y. Sun, Z. Hao, Z. Zhang, and L. Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`), under standard Lean axioms.

## Main Results
- Sub-adjacent `ω`-Lie and multiplicative `ω`-Lie algebras (Remarks 2.3 and 2.5).
- Equivalence of the classical and `u`-generalized Yang--Baxter equations with the classical and
  `u`-generalized `S`-equations for symmetric tensors `r = σ(r)` (Remarks 2.9 and 2.19).
- Vanishing of the skew-symmetry correction term for `(L, ad)`-invariant `r - σ(r)` (Lemma 2.12).
- Necessary and sufficient tensor conditions for the dual space `A*` to carry a pre-Lie algebra
  structure (Theorem 2.8, Corollaries 2.10 and 2.13), a multiplicative `ω`-pre-Lie algebra
  structure for `u ∈ Ann_R(A)` (Lemma 2.17, Theorem 2.18, Corollaries 2.20 and 2.21), and an
  ordinary pre-Lie algebra structure for `u ∈ Ann(A)` (Theorem 2.22, Corollaries 2.23 and 2.24).
-/

public section

namespace Papers.arxiv_2606_04041

open TensorProduct LinearMap

/-! ### 1. Sub-Adjacent `ω`-Lie and Multiplicative `ω`-Lie Algebras -/

section OmegaLie

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- The commutator bracket of an `ω`-pre-Lie algebra defines an `ω`-Lie algebra. -/
theorem IsOmegaPreLie.isOmegaLie_commBracket {mul : A →ₗ[F] A →ₗ[F] A}
    {ω : LinearMap.BilinForm F A} (h : IsOmegaPreLie mul ω) :
    IsOmegaLie (commBracket mul) ω := by
  rw [isOmegaLie_iff]
  refine ⟨commBracket_self mul, fun x y z => ?_⟩
  have h1 := (isOmegaPreLie_iff.mp h) x y z
  have h2 := (isOmegaPreLie_iff.mp h) y z x
  have h3 := (isOmegaPreLie_iff.mp h) z x y
  rw [← h1, ← h2, ← h3]
  simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
  abel

/-- The commutator bracket of a multiplicative `ω`-pre-Lie algebra defines a multiplicative
`ω`-Lie algebra. -/
theorem IsMultiplicativeOmegaPreLie.isMultiplicativeOmegaLie_commBracket
    {mul : A →ₗ[F] A →ₗ[F] A} {θ : Module.Dual F A}
    (h : IsMultiplicativeOmegaPreLie mul θ) :
    IsMultiplicativeOmegaLie (commBracket mul) θ := by
  have hL : IsOmegaLie (commBracket mul) (multOmegaForm mul θ) :=
    IsOmegaPreLie.isOmegaLie_commBracket ((isMultiplicativeOmegaPreLie_def mul θ) ▸ h)
  rw [isMultiplicativeOmegaLie_iff, isOmegaLie_iff]
  rw [isOmegaLie_iff] at hL
  refine ⟨hL.1, fun x y z => ?_⟩
  have hJ := hL.2 x y z
  have hform : ∀ u v : A, multOmegaForm mul θ u v = ((commBracket mul).compr₂ θ) u v := fun u v =>
    by simp [multOmegaForm_apply, commBracket_apply]
  simpa only [hform] using hJ

end OmegaLie

/-! ### 2. Equivalence of CYBE / Generalized CYBE with the `S`-Equation for Symmetric Tensors -/

section SymmetricSEquation

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- Auxiliary bilinear map capturing the 2nd and 4th terms of `preLieCYBEBilin`. -/
private noncomputable def preLieCYBEPartB (mul : A →ₗ[F] A →ₗ[F] A) :
    (A ⊗[F] A) →ₗ[F] (A ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
  TensorProduct.lift <| LinearMap.mk₂ F
    (fun x₁ y₁ =>
      TensorProduct.lift <| LinearMap.mk₂ F
        (fun x₂ y₂ =>
          -(y₂ ⊗ₜ[F] mul x₁ x₂) ⊗ₜ[F] y₁ - (commBracket mul x₁ y₂ ⊗ₜ[F] x₂) ⊗ₜ[F] y₁)
        (fun u v y₂ => by
          simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]; abel)
        (fun c u y₂ => by
          simp only [map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_sub, smul_neg])
        (fun x₂ u v => by
          simp only [map_add, TensorProduct.add_tmul]; abel)
        (fun c x₂ u => by
          simp only [map_smul, TensorProduct.smul_tmul', smul_sub, smul_neg]))
    (fun u v y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel)
    (fun c u y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_sub, smul_neg])
    (fun x₁ u v => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        TensorProduct.tmul_add]
      abel)
    (fun c x₁ u => by
      apply TensorProduct.ext'; intro x₂ y₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        TensorProduct.tmul_smul, smul_sub, smul_neg])

private theorem preLieCYBEPartB_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x₁ y₁ x₂ y₂ : A) :
    preLieCYBEPartB mul (x₁ ⊗ₜ[F] y₁) (x₂ ⊗ₜ[F] y₂) =
      -(y₂ ⊗ₜ[F] mul x₁ x₂) ⊗ₜ[F] y₁ - (commBracket mul x₁ y₂ ⊗ₜ[F] x₂) ⊗ₜ[F] y₁ := by rfl

/-- Auxiliary bilinear map capturing the bracket term `(x₁ ⊗ x₂) ⊗ [y₁, y₂]` of
`classicalSEqBilin`. -/
private noncomputable def classicalSEqPart3 (mul : A →ₗ[F] A →ₗ[F] A) :
    (A ⊗[F] A) →ₗ[F] (A ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
  TensorProduct.lift <| LinearMap.mk₂ F
    (fun x₁ y₁ =>
      TensorProduct.lift <| LinearMap.mk₂ F
        (fun x₂ y₂ => (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂)
        (fun u v y₂ => by simp only [TensorProduct.tmul_add, TensorProduct.add_tmul])
        (fun c u y₂ => by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
        (fun x₂ u v => by simp only [map_add, TensorProduct.tmul_add])
        (fun c x₂ u => by simp only [map_smul, TensorProduct.tmul_smul]))
    (fun u v y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      change ((u + v) ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂ =
        (u ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂ + (v ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂
      simp only [TensorProduct.add_tmul])
    (fun c u y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      change ((c • u) ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂ =
        c • ((u ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂)
      simp only [TensorProduct.smul_tmul'])
    (fun x₁ u v => by
      apply TensorProduct.ext'; intro x₂ y₂
      change (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (u + v) y₂ =
        (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul u y₂ + (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul v y₂
      simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add])
    (fun c x₁ u => by
      apply TensorProduct.ext'; intro x₂ y₂
      change (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (c • u) y₂ =
        c • ((x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul u y₂)
      simp only [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul])

private theorem classicalSEqPart3_tmul (mul : A →ₗ[F] A →ₗ[F] A) (x₁ y₁ x₂ y₂ : A) :
    classicalSEqPart3 mul (x₁ ⊗ₜ[F] y₁) (x₂ ⊗ₜ[F] y₂) =
      (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂ := by rfl

private theorem preLieCYBEBilin_symm_aux (mul : A →ₗ[F] A →ₗ[F] A) (r₁ r₂ : A ⊗[F] A) :
    preLieCYBEBilin mul r₁ r₂ - preLieCYBEPartB mul r₁ r₂ +
        preLieCYBEPartB mul r₁ (TensorProduct.comm F A A r₂) =
      -(classicalSEqBilin mul r₂ r₁ - classicalSEqPart3 mul r₂ r₁) -
        classicalSEqPart3 mul r₁ r₂ := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction r₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      simp only [TensorProduct.comm_tmul, preLieCYBEBilin_tmul, preLieCYBEPartB_tmul,
        classicalSEqBilin_tmul, classicalSEqPart3_tmul, commBracket_apply,
        TensorProduct.tmul_sub, TensorProduct.sub_tmul]
      abel
    | add a b ha hb =>
      have h := congrArg₂ (· + ·) ha hb
      simp only [map_add, LinearMap.add_apply] at h ⊢
      calc
        _ = (preLieCYBEBilin mul (x₁ ⊗ₜ[F] y₁) a - preLieCYBEPartB mul (x₁ ⊗ₜ[F] y₁) a +
              preLieCYBEPartB mul (x₁ ⊗ₜ[F] y₁) (TensorProduct.comm F A A a)) +
            (preLieCYBEBilin mul (x₁ ⊗ₜ[F] y₁) b - preLieCYBEPartB mul (x₁ ⊗ₜ[F] y₁) b +
              preLieCYBEPartB mul (x₁ ⊗ₜ[F] y₁) (TensorProduct.comm F A A b)) := by abel
        _ = _ := by rw [h]; abel
  | add a b ha hb =>
    have h := congrArg₂ (· + ·) ha hb
    simp only [map_add, LinearMap.add_apply] at h ⊢
    calc
      _ = (preLieCYBEBilin mul a r₂ - preLieCYBEPartB mul a r₂ +
            preLieCYBEPartB mul a (TensorProduct.comm F A A r₂)) +
          (preLieCYBEBilin mul b r₂ - preLieCYBEPartB mul b r₂ +
            preLieCYBEPartB mul b (TensorProduct.comm F A A r₂)) := by abel
      _ = _ := by rw [h]; abel

/-- For any symmetric 2-tensor `r = σ(r)`, the classical Yang--Baxter expression `[[r, r]]`
equals the negation of the classical `S`-equation expression. -/
theorem preLieCYBE_eq_neg_classicalSEq_of_symm (mul : A →ₗ[F] A →ₗ[F] A) {r : A ⊗[F] A}
    (hr : IsSymmetricTensor r) :
    preLieCYBE mul r = -classicalSEq mul r := by
  have h := preLieCYBEBilin_symm_aux mul r r
  rw [(isSymmetricTensor_iff r).mp hr] at h
  rw [preLieCYBE_def, classicalSEq_def]
  calc
    preLieCYBEBilin mul r r =
        preLieCYBEBilin mul r r - preLieCYBEPartB mul r r + preLieCYBEPartB mul r r := by abel
    _ = -(classicalSEqBilin mul r r - classicalSEqPart3 mul r r) - classicalSEqPart3 mul r r := h
    _ = -classicalSEqBilin mul r r := by abel

/-- For a symmetric 2-tensor `r`, the classical Yang--Baxter equation `[[r, r]] = 0` is
equivalent to the classical `S`-equation `classicalSEq mul r = 0`. -/
theorem preLieCYBE_eq_zero_iff_classicalSEq_eq_zero_of_symm (mul : A →ₗ[F] A →ₗ[F] A)
    {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    preLieCYBE mul r = 0 ↔ classicalSEq mul r = 0 := by
  rw [preLieCYBE_eq_neg_classicalSEq_of_symm mul hr, neg_eq_zero]

/-- For any symmetric 2-tensor `r = σ(r)`, the `u`-generalized Yang--Baxter expression
`[[r, r]]_u` equals the negation of the `u`-generalized `S`-equation expression. -/
theorem genCYBE_eq_neg_genSEq_of_symm (mul : A →ₗ[F] A →ₗ[F] A) (u : A) {r : A ⊗[F] A}
    (hr : IsSymmetricTensor r) :
    genCYBE mul u r = -genSEq mul u r := by
  rw [genCYBE_def, genSEq_def, preLieCYBE_eq_neg_classicalSEq_of_symm mul hr]
  abel

/-- For a symmetric 2-tensor `r`, the `u`-generalized Yang--Baxter equation `[[r, r]]_u = 0`
is equivalent to the `u`-generalized `S`-equation `genSEq mul u r = 0`. -/
theorem genCYBE_eq_zero_iff_genSEq_eq_zero_of_symm (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    {r : A ⊗[F] A} (hr : IsSymmetricTensor r) :
    genCYBE mul u r = 0 ↔ genSEq mul u r = 0 := by
  rw [genCYBE_eq_neg_genSEq_of_symm mul u hr, neg_eq_zero]

end SymmetricSEquation

/-! ### 3. Vanishing of the Skew-Symmetry Correction for `(L, ad)`-Invariant Tensors -/

section SkewCorrectionVanishing

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

private theorem P_op_eq_alphaMap_add_rightMul (mul : A →ₗ[F] A →ₗ[F] A) (x : A) (s : A ⊗[F] A) :
    P_op mul x s =
      alphaMap mul s x +
        TensorProduct.map (LinearMap.id (R := F) (M := A)) (rightMul mul x) s := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [P_op_tmul, alphaMap_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      rightMul_apply, commBracket_apply, TensorProduct.tmul_sub]
    abel
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, alphaMap_add_r, map_add, h₁, h₂]
    abel

private theorem leftMul_tensor_eq_alphaMap_sub_ad (mul : A →ₗ[F] A →ₗ[F] A) (x : A)
    (s : A ⊗[F] A) :
    TensorProduct.map (leftMul mul x) (LinearMap.id (R := F) (M := A)) s =
      alphaMap mul s x -
        TensorProduct.map (LinearMap.id (R := F) (M := A)) (commBracket mul x) s := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, leftMul_apply, LinearMap.id_apply, alphaMap_tmul]
    abel
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, alphaMap_add_r, map_add, h₁, h₂]
    abel

private theorem P_op_comp_id_rightMul (mul : A →ₗ[F] A →ₗ[F] A) (x y : A) (s : A ⊗[F] A) :
    P_op mul x (TensorProduct.map (LinearMap.id (R := F) (M := A)) (rightMul mul y) s) =
      TensorProduct.map (LinearMap.id (R := F) (M := A)) (rightMul mul y)
        (TensorProduct.map (leftMul mul x) (LinearMap.id (R := F) (M := A)) s) +
      TensorProduct.map (LinearMap.id (R := F) (M := A))
        ((leftMul mul x).comp (rightMul mul y)) s := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, P_op_tmul, leftMul_apply,
      LinearMap.comp_apply]
  | add s₁ s₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    abel

/-- If `(A, mul)` is a pre-Lie algebra and `s ∈ A ⊗[F] A` is `(L, ad)`-invariant, then
`(P(x · y) - P(x) P(y))(s) = 0` for all `x, y ∈ A`. -/
theorem P_op_sub_comp_eq_zero_of_isLAdInvariant {mul : A →ₗ[F] A →ₗ[F] A} {s : A ⊗[F] A}
    (hmul : IsLeftSymmetric mul) (hs : IsLAdInvariant mul s) (x y : A) :
    (P_op mul (mul x y) - (P_op mul x).comp (P_op mul y)) s = 0 := by
  have hinv : ∀ z : A, alphaMap mul s z = 0 := isLAdInvariant_iff.mp hs
  have hP : ∀ z : A, P_op mul z s =
      TensorProduct.map (LinearMap.id (R := F) (M := A)) (rightMul mul z) s := fun z => by
    rw [P_op_eq_alphaMap_add_rightMul, hinv z, zero_add]
  have hL : TensorProduct.map (leftMul mul x) (LinearMap.id (R := F) (M := A)) s =
      -TensorProduct.map (LinearMap.id (R := F) (M := A)) (commBracket mul x) s := by
    rw [leftMul_tensor_eq_alphaMap_sub_ad, hinv x, zero_sub]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [hP (mul x y), hP y, P_op_comp_id_rightMul, hL, map_neg]
  have hcomp :
      -(TensorProduct.map (LinearMap.id (R := F) (M := A)) (rightMul mul y)
          (TensorProduct.map (LinearMap.id (R := F) (M := A)) (commBracket mul x) s)) +
        TensorProduct.map (LinearMap.id (R := F) (M := A))
          ((leftMul mul x).comp (rightMul mul y)) s =
      TensorProduct.map (LinearMap.id (R := F) (M := A))
        ((leftMul mul x).comp (rightMul mul y) - (rightMul mul y).comp (commBracket mul x)) s := by
    suffices ∀ t : A ⊗[F] A,
        -(TensorProduct.map (LinearMap.id (R := F) (M := A)) (rightMul mul y)
            (TensorProduct.map (LinearMap.id (R := F) (M := A)) (commBracket mul x) t)) +
          TensorProduct.map (LinearMap.id (R := F) (M := A))
            ((leftMul mul x).comp (rightMul mul y)) t =
        TensorProduct.map (LinearMap.id (R := F) (M := A))
          ((leftMul mul x).comp (rightMul mul y) -
            (rightMul mul y).comp (commBracket mul x)) t from this s
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, TensorProduct.tmul_sub]
      abel
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, neg_add]
      rw [← h₁, ← h₂]
      abel
  rw [hcomp]
  have hop : (leftMul mul x).comp (rightMul mul y) - (rightMul mul y).comp (commBracket mul x) =
      rightMul mul (mul x y) := by
    ext b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, leftMul_apply, rightMul_apply,
      commBracket_apply, map_sub]
    have hass := (isLeftSymmetric_iff mul).mp hmul b x y
    calc
      mul x (mul b y) - (mul (mul x b) y - mul (mul b x) y)
          = (mul (mul b x) y - mul b (mul x y)) - (mul (mul x b) y - mul x (mul b y)) +
              mul b (mul x y) := by abel
      _ = mul b (mul x y) := by rw [hass, sub_self, zero_add]
  rw [hop, sub_self]

/-- If `(A, mul)` is a pre-Lie algebra and `r - σ(r)` is `(L, ad)`-invariant, then the
skew-symmetry correction term `skewCorrection mul x r` vanishes for all `x ∈ A`. -/
theorem skewCorrection_eq_zero_of_isLAdInvariant {mul : A →ₗ[F] A →ₗ[F] A} {r : A ⊗[F] A}
    (hmul : IsLeftSymmetric mul) (hr : IsLAdInvariant mul (r - TensorProduct.comm F A A r))
    (x : A) :
    skewCorrection mul x r = 0 := by
  rw [skewCorrection_def]
  suffices ∀ t : A ⊗[F] A,
      skewCorrectionBilin mul x (r - TensorProduct.comm F A A r) t = 0 from this r
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [skewCorrectionBilin_tmul, P_op_sub_comp_eq_zero_of_isLAdInvariant hmul hr x a,
      TensorProduct.zero_tmul]
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, add_zero]

end SkewCorrectionVanishing

/-! ### 4. Jacobi Operator Expansion and Dual Product Identities -/

section JacobiExpansion

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

private theorem pair3_flip12 (a b c : Module.Dual F A) (t : (A ⊗[F] A) ⊗[F] A) :
    pair3 a b c
        (TensorProduct.map (TensorProduct.comm F A A).toLinearMap
          (LinearMap.id (R := F) (M := A)) t) =
      pair3 b a c t := by
  induction t using TensorProduct.inductionOn with
  | tmul r z =>
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
      pair3_tmul_left, pair2_comm]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]

private theorem pair3_uTerm (a b c : Module.Dual F A) (u : A) (t : A ⊗[F] A) :
    pair3 a b c (uTerm u t) = a u * pair2 b c t - b u * pair2 a c t := by
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    simp only [uTerm_tmul, map_sub, pair3_tmul, pair2_tmul]
    ring
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    ring

private theorem pair3_map_left (d : A →ₗ[F] A ⊗[F] A) (a b c : Module.Dual F A)
    (t : A ⊗[F] A) :
    pair3 a b c (TensorProduct.map d (LinearMap.id (R := F) (M := A)) t) =
      pair2 ((pair2 a b).comp d) c t := by
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, pair3_tmul_left, pair2_tmul,
      LinearMap.comp_apply]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]

private theorem pair3_assocSymm_map_right (d : A →ₗ[F] A ⊗[F] A) (a b c : Module.Dual F A)
    (t : A ⊗[F] A) :
    pair3 a b c
        ((TensorProduct.assoc F A A A).symm
          (TensorProduct.map (LinearMap.id (R := F) (M := A)) d t)) =
      pair2 a ((pair2 b c).comp d) t := by
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, pair2_tmul, LinearMap.comp_apply]
    generalize d q = s
    induction s using TensorProduct.inductionOn with
    | tmul y z =>
      simp only [TensorProduct.assoc_symm_tmul, pair3_tmul, pair2_tmul]
      ring
    | add s₁ s₂ h₁ h₂ =>
      simp only [TensorProduct.tmul_add, map_add, h₁, h₂, mul_add]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]

/-- Pairing the multiplicative `ω`-pre-Lie associator of `dualMulGen mul u r` with `thetaStar u`
against an element `x ∈ A` equals `pair3 a b c (jacobiOp u (alphaMap mul r) x)`. -/
theorem pair3_jacobiOp_dualMulGen (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (r : A ⊗[F] A)
    (a b c : Module.Dual F A) (x : A) :
    (dualMulGen mul u r (dualMulGen mul u r a b) c -
      dualMulGen mul u r a (dualMulGen mul u r b c) -
      dualMulGen mul u r (dualMulGen mul u r b a) c +
      dualMulGen mul u r b (dualMulGen mul u r a c) -
      (thetaStar u (dualMulGen mul u r a b) - thetaStar u (dualMulGen mul u r b a)) • c) x =
      pair3 a b c (jacobiOp u (alphaMap mul r) x) := by
  set d := alphaMap mul r
  have hd_eq : ∀ ξ η : Module.Dual F A, dualMul mul r ξ η = (pair2 ξ η).comp d := fun ξ η => by
    ext z; simp [d]
  have hgen_eq : ∀ ξ η : Module.Dual F A,
      dualMulGen mul u r ξ η = dualMul mul r ξ η + ξ u • η := fun ξ η => by
    ext z; simp
  have h0 : pair3 a b c (jacobiOp 0 d x) =
      pair2 (dualMul mul r a b) c (d x) - pair2 a (dualMul mul r b c) (d x) -
        pair2 (dualMul mul r b a) c (d x) + pair2 b (dualMul mul r a c) (d x) := by
    rw [jacobiOp_apply]
    simp only [TensorProduct.zero_tmul, map_zero, add_zero, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, pair3_flip12, pair3_map_left, pair3_assocSymm_map_right,
      ← hd_eq]
    ring
  rw [jacobiOp_eq_zero_add, map_add, h0, pair3_uTerm]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    thetaStar_apply, hgen_eq, pair2_add_left, pair2_add_right, pair2_smul_left, pair2_smul_right,
    dualMul_apply]
  ring

private noncomputable def alphaL (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    A →ₗ[F] A ⊗[F] A where
  toFun x := TensorProduct.map (leftMul mul x) (LinearMap.id (R := F) (M := A)) r
  map_add' x y := by rw [leftMul_add, TensorProduct.map_add_left]; rfl
  map_smul' c x := by rw [leftMul_smul, TensorProduct.map_smul_left]; rfl

private theorem alphaL_tmul (mul : A →ₗ[F] A →ₗ[F] A) (a b x : A) :
    alphaL mul (a ⊗ₜ[F] b) x = (mul x a) ⊗ₜ[F] b := by rfl

private noncomputable def alphaAd (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    A →ₗ[F] A ⊗[F] A where
  toFun x := TensorProduct.map (LinearMap.id (R := F) (M := A)) (commBracket mul x) r
  map_add' x y := by
    have h : commBracket mul (x + y) = commBracket mul x + commBracket mul y := by
      ext z; simp [commBracket_apply]
    rw [h, TensorProduct.map_add_right]; rfl
  map_smul' c x := by
    have h : commBracket mul (c • x) = c • commBracket mul x := by
      ext z; simp [commBracket_apply]
    rw [h, TensorProduct.map_smul_right]; rfl

private theorem alphaAd_tmul (mul : A →ₗ[F] A →ₗ[F] A) (a b x : A) :
    alphaAd mul (a ⊗ₜ[F] b) x = a ⊗ₜ[F] (commBracket mul x b) := by rfl

private theorem alphaMap_eq_alphaL_add_alphaAd (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A) :
    alphaMap mul r = alphaL mul r + alphaAd mul r := by
  ext x
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.add_apply, alphaMap_tmul, alphaL_tmul, alphaAd_tmul]
  | add r₁ r₂ h₁ h₂ =>
    have hL : alphaL mul (r₁ + r₂) x = alphaL mul r₁ x + alphaL mul r₂ x := by
      simp only [alphaL, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    have hA : alphaAd mul (r₁ + r₂) x = alphaAd mul r₁ x + alphaAd mul r₂ x := by
      simp only [alphaAd, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    simp only [LinearMap.add_apply] at h₁ h₂ ⊢
    rw [alphaMap_add_r, hL, hA, h₁, h₂]
    abel

/-- Inner `A ⊗ A` identity for the `y₁`-component of `jacobiOp 0 (alphaMap mul r) x`. -/
private theorem jacobi_inner_identity {mul : A →ₗ[F] A →ₗ[F] A} (hmul : IsLeftSymmetric mul)
    (x x₁ x₂ y₂ : A) :
    (mul (mul x x₁) x₂ ⊗ₜ[F] y₂ + x₂ ⊗ₜ[F] commBracket mul (mul x x₁) y₂) -
        (mul x x₂ ⊗ₜ[F] mul y₂ x₁ + x₂ ⊗ₜ[F] mul (commBracket mul x y₂) x₁) =
      P_op mul x (mul x₁ x₂ ⊗ₜ[F] y₂ + x₂ ⊗ₜ[F] commBracket mul x₁ y₂) +
        (P_op mul (mul x x₁) - (P_op mul x).comp (P_op mul x₁)) (x₂ ⊗ₜ[F] y₂) := by
  have hass := (isLeftSymmetric_iff mul).mp hmul y₂ x x₁
  simp only [map_add, P_op_tmul, LinearMap.sub_apply, LinearMap.comp_apply,
    commBracket_apply, map_sub, TensorProduct.tmul_sub]
  have hterm :
      x₂ ⊗ₜ[F] (mul (mul x x₁) y₂ - mul y₂ (mul x x₁)) -
        x₂ ⊗ₜ[F] (mul (mul x y₂) x₁ - mul (mul y₂ x) x₁) =
      x₂ ⊗ₜ[F] mul (mul x x₁) y₂ - x₂ ⊗ₜ[F] mul x (mul y₂ x₁) := by
    rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub]
    congr 1
    calc
      mul (mul x x₁) y₂ - mul y₂ (mul x x₁) - (mul (mul x y₂) x₁ - mul (mul y₂ x) x₁)
          = (mul (mul y₂ x) x₁ - mul y₂ (mul x x₁)) - (mul (mul x y₂) x₁ - mul x (mul y₂ x₁)) +
              (mul (mul x x₁) y₂ - mul x (mul y₂ x₁)) := by abel
      _ = mul (mul x x₁) y₂ - mul x (mul y₂ x₁) := by rw [hass, sub_self, zero_add]
  simp only [TensorProduct.tmul_sub] at hterm
  calc
    mul (mul x x₁) x₂ ⊗ₜ[F] y₂ +
        (x₂ ⊗ₜ[F] mul (mul x x₁) y₂ - x₂ ⊗ₜ[F] mul y₂ (mul x x₁)) -
        (mul x x₂ ⊗ₜ[F] mul y₂ x₁ +
          (x₂ ⊗ₜ[F] mul (mul x y₂) x₁ - x₂ ⊗ₜ[F] mul (mul y₂ x) x₁))
        = mul (mul x x₁) x₂ ⊗ₜ[F] y₂ - mul x x₂ ⊗ₜ[F] mul y₂ x₁ +
            ((x₂ ⊗ₜ[F] mul (mul x x₁) y₂ - x₂ ⊗ₜ[F] mul y₂ (mul x x₁)) -
              (x₂ ⊗ₜ[F] mul (mul x y₂) x₁ - x₂ ⊗ₜ[F] mul (mul y₂ x) x₁)) := by abel
    _ = mul (mul x x₁) x₂ ⊗ₜ[F] y₂ - mul x x₂ ⊗ₜ[F] mul y₂ x₁ +
          (x₂ ⊗ₜ[F] mul (mul x x₁) y₂ - x₂ ⊗ₜ[F] mul x (mul y₂ x₁)) := by rw [hterm]
    _ = _ := by abel

private theorem jacobi_part1_bilin {mul : A →ₗ[F] A →ₗ[F] A} (hmul : IsLeftSymmetric mul)
    (x : A) (r₁ r₂ : A ⊗[F] A) :
    let flip12 : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
      TensorProduct.map (TensorProduct.comm F A A).toLinearMap (LinearMap.id (R := F) (M := A))
    let anti12 : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
      LinearMap.id (R := F) (M := (A ⊗[F] A) ⊗[F] A) - flip12
    anti12 (TensorProduct.map (alphaMap mul r₂) (LinearMap.id (R := F) (M := A))
        (alphaMap mul r₁ x)) -
      anti12 ((TensorProduct.assoc F A A A).symm
        (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaL mul r₁)
          (alphaMap mul r₂ x))) =
      Q_op mul x (preLieCYBEBilin mul r₁ r₂ + classicalSEqPart3 mul r₁ r₂) +
        skewCorrectionBilin mul x (r₂ - TensorProduct.comm F A A r₂) r₁ := by
  intro flip12 anti12
  induction r₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction r₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      have hC1 : preLieCYBEBilin mul (x₁ ⊗ₜ[F] y₁) (x₂ ⊗ₜ[F] y₂) +
            classicalSEqPart3 mul (x₁ ⊗ₜ[F] y₁) (x₂ ⊗ₜ[F] y₂) =
          anti12 ((mul x₁ x₂ ⊗ₜ[F] y₂ + x₂ ⊗ₜ[F] commBracket mul x₁ y₂) ⊗ₜ[F] y₁) := by
        simp only [preLieCYBEBilin_tmul, classicalSEqPart3_tmul, anti12, flip12,
          LinearMap.sub_apply, LinearMap.id_apply, TensorProduct.add_tmul, map_add,
          TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
        abel
      have hQanti : ∀ (w : A ⊗[F] A) (z : A),
          Q_op mul x (anti12 (w ⊗ₜ[F] z)) =
            anti12 ((P_op mul x w) ⊗ₜ[F] z + w ⊗ₜ[F] commBracket mul x z) := by
        intro w z
        induction w using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [anti12, flip12, LinearMap.sub_apply, LinearMap.id_apply,
            TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
            map_sub, Q_op_tmul, P_op_tmul, TensorProduct.add_tmul, map_add]
          abel
        | add w₁ w₂ hw₁ hw₂ =>
          simp only [TensorProduct.add_tmul, map_add, hw₁, hw₂]
          abel
      have hPanti : ∀ (a b : A),
          ((P_op mul (mul x x₁) - (P_op mul x).comp (P_op mul x₁))
              (a ⊗ₜ[F] b - b ⊗ₜ[F] a)) ⊗ₜ[F] y₁ =
            anti12 (((P_op mul (mul x x₁) - (P_op mul x).comp (P_op mul x₁))
              (a ⊗ₜ[F] b)) ⊗ₜ[F] y₁) := by
        intro a b
        simp only [anti12, flip12, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
          map_sub, P_op_tmul, map_add, TensorProduct.sub_tmul, TensorProduct.add_tmul,
          TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
        abel
      rw [hC1, hQanti, skewCorrectionBilin_tmul, TensorProduct.comm_tmul, hPanti]
      simp only [alphaMap_tmul, TensorProduct.map_tmul, LinearMap.id_apply, alphaL_tmul,
        TensorProduct.assoc_symm_tmul, map_add]
      simp only [← map_add, ← map_sub]
      congr 1
      have hinner_t := congrArg (fun t => t ⊗ₜ[F] y₁) (jacobi_inner_identity hmul x x₁ x₂ y₂)
      simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, map_add] at hinner_t ⊢
      calc
        _ = (mul (mul x x₁) x₂ ⊗ₜ[F] y₂ ⊗ₜ[F] y₁ +
              x₂ ⊗ₜ[F] commBracket mul (mul x x₁) y₂ ⊗ₜ[F] y₁ -
              (mul x x₂ ⊗ₜ[F] mul y₂ x₁ ⊗ₜ[F] y₁ +
                x₂ ⊗ₜ[F] mul (commBracket mul x y₂) x₁ ⊗ₜ[F] y₁)) +
            (mul x₁ x₂ ⊗ₜ[F] y₂ ⊗ₜ[F] commBracket mul x y₁ +
              x₂ ⊗ₜ[F] commBracket mul x₁ y₂ ⊗ₜ[F] commBracket mul x y₁) := by abel
        _ = _ := by rw [hinner_t]; abel
    | add a b ha hb =>
      have hα : alphaMap mul (a + b) = alphaMap mul a + alphaMap mul b := by
        ext z; exact alphaMap_add_r mul a b z
      have hskew : ∀ s₁ s₂ t : A ⊗[F] A,
          skewCorrectionBilin mul x (s₁ + s₂) t =
            skewCorrectionBilin mul x s₁ t + skewCorrectionBilin mul x s₂ t := by
        intro s₁ s₂ t
        induction t using TensorProduct.inductionOn with
        | tmul p q => simp only [skewCorrectionBilin_tmul, map_add, TensorProduct.add_tmul]
        | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]; abel
      have hdiff : (a + b) - TensorProduct.comm F A A (a + b) =
          (a - TensorProduct.comm F A A a) + (b - TensorProduct.comm F A A b) := by
        rw [map_add]; abel
      have hsum := congrArg₂ (· + ·) ha hb
      rw [hdiff, hskew]
      simp only [hα, TensorProduct.map_add_left, LinearMap.add_apply, map_add] at hsum ⊢
      calc
        _ = (anti12 ((TensorProduct.map (alphaMap mul a) LinearMap.id)
                (alphaMap mul (x₁ ⊗ₜ[F] y₁) x)) -
              anti12 ((TensorProduct.assoc F A A A).symm
                ((TensorProduct.map LinearMap.id (alphaL mul (x₁ ⊗ₜ[F] y₁)))
                  (alphaMap mul a x)))) +
            (anti12 ((TensorProduct.map (alphaMap mul b) LinearMap.id)
                (alphaMap mul (x₁ ⊗ₜ[F] y₁) x)) -
              anti12 ((TensorProduct.assoc F A A A).symm
                ((TensorProduct.map LinearMap.id (alphaL mul (x₁ ⊗ₜ[F] y₁)))
                  (alphaMap mul b x)))) := by abel
        _ = _ := by rw [hsum]; abel
  | add a b ha hb =>
    have hL : alphaL mul (a + b) = alphaL mul a + alphaL mul b := by
      ext z; simp only [alphaL, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    have hsum := congrArg₂ (· + ·) ha hb
    simp only [alphaMap_add_r, hL, TensorProduct.map_add_right, LinearMap.add_apply, map_add]
      at hsum ⊢
    calc
      _ = (anti12 ((TensorProduct.map (alphaMap mul r₂) LinearMap.id) (alphaMap mul a x)) -
            anti12 ((TensorProduct.assoc F A A A).symm
              ((TensorProduct.map LinearMap.id (alphaL mul a)) (alphaMap mul r₂ x)))) +
          (anti12 ((TensorProduct.map (alphaMap mul r₂) LinearMap.id) (alphaMap mul b x)) -
            anti12 ((TensorProduct.assoc F A A A).symm
              ((TensorProduct.map LinearMap.id (alphaL mul b)) (alphaMap mul r₂ x)))) := by abel
      _ = _ := by rw [hsum]; abel

private theorem commBracket_jacobi_diff {mul : A →ₗ[F] A →ₗ[F] A} (hmul : IsLeftSymmetric mul)
    (x y₁ y₂ : A) :
    commBracket mul (commBracket mul x y₁) y₂ - commBracket mul (commBracket mul x y₂) y₁ =
      commBracket mul x (commBracket mul y₁ y₂) := by
  have hL : IsLieAdmissible mul := hmul.isLieAdmissible
  have hJ : commBracket mul x (commBracket mul y₁ y₂) +
      commBracket mul y₁ (commBracket mul y₂ x) +
      commBracket mul y₂ (commBracket mul x y₁) = 0 := hL x y₁ y₂
  have h1 : commBracket mul y₂ (commBracket mul x y₁) =
      -commBracket mul (commBracket mul x y₁) y₂ := commBracket_swap mul _ _
  have h2 : commBracket mul y₁ (commBracket mul y₂ x) =
      commBracket mul (commBracket mul x y₂) y₁ := by
    rw [commBracket_swap mul y₂ x, map_neg, commBracket_swap mul y₁, neg_neg]
  rw [h1, h2] at hJ
  calc
    commBracket mul (commBracket mul x y₁) y₂ - commBracket mul (commBracket mul x y₂) y₁
        = -(commBracket mul x (commBracket mul y₁ y₂) +
            commBracket mul (commBracket mul x y₂) y₁ +
            -commBracket mul (commBracket mul x y₁) y₂) +
          commBracket mul x (commBracket mul y₁ y₂) := by abel
    _ = commBracket mul x (commBracket mul y₁ y₂) := by rw [hJ, neg_zero, zero_add]

private theorem jacobi_part2_bilin {mul : A →ₗ[F] A →ₗ[F] A} (hmul : IsLeftSymmetric mul)
    (x : A) (r₁ r₂ : A ⊗[F] A) :
    let flip12 : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
      TensorProduct.map (TensorProduct.comm F A A).toLinearMap (LinearMap.id (R := F) (M := A))
    (-((TensorProduct.assoc F A A A).symm
        (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaAd mul r₂)
          (alphaMap mul r₁ x))) +
      flip12 ((TensorProduct.assoc F A A A).symm
        (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaAd mul r₁)
          (alphaMap mul r₂ x)))) =
      Q_op mul x (-classicalSEqPart3 mul r₁ r₂) := by
  intro flip12
  induction r₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction r₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      simp only [alphaMap_tmul, map_add, TensorProduct.map_tmul, LinearMap.id_apply, alphaAd_tmul,
        TensorProduct.assoc_symm_tmul, flip12, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        classicalSEqPart3_tmul, map_neg, Q_op_tmul]
      rw [commBracket_swap mul y₂ y₁, TensorProduct.tmul_neg]
      have hJ :
          -((x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (commBracket mul x y₁) y₂) +
            (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (commBracket mul x y₂) y₁ =
          -((x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul x (commBracket mul y₁ y₂)) := by
        rw [← commBracket_jacobi_diff hmul x y₁ y₂, TensorProduct.tmul_sub]
        abel
      calc
        -(((mul x x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂) +
            (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (commBracket mul x y₁) y₂) +
          (-((x₁ ⊗ₜ[F] mul x x₂) ⊗ₜ[F] commBracket mul y₁ y₂) +
            (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (commBracket mul x y₂) y₁)
            = -((mul x x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂) -
                (x₁ ⊗ₜ[F] mul x x₂) ⊗ₜ[F] commBracket mul y₁ y₂ +
              (-((x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (commBracket mul x y₁) y₂) +
                (x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul (commBracket mul x y₂) y₁) := by abel
        _ = -((mul x x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul y₁ y₂) -
              (x₁ ⊗ₜ[F] mul x x₂) ⊗ₜ[F] commBracket mul y₁ y₂ +
              -((x₁ ⊗ₜ[F] x₂) ⊗ₜ[F] commBracket mul x (commBracket mul y₁ y₂)) := by rw [hJ]
        _ = _ := by abel
    | add a b ha hb =>
      have hA : alphaAd mul (a + b) = alphaAd mul a + alphaAd mul b := by
        ext z; simp only [alphaAd, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
      have hsum := congrArg₂ (· + ·) ha hb
      simp only [hA, TensorProduct.map_add_right, LinearMap.add_apply, alphaMap_add_r, map_add,
        neg_add] at hsum ⊢
      calc
        _ = (-((TensorProduct.assoc F A A A).symm
                ((TensorProduct.map LinearMap.id (alphaAd mul a))
                  (alphaMap mul (x₁ ⊗ₜ[F] y₁) x))) +
              flip12 ((TensorProduct.assoc F A A A).symm
                ((TensorProduct.map LinearMap.id (alphaAd mul (x₁ ⊗ₜ[F] y₁)))
                  (alphaMap mul a x)))) +
            (-((TensorProduct.assoc F A A A).symm
                ((TensorProduct.map LinearMap.id (alphaAd mul b))
                  (alphaMap mul (x₁ ⊗ₜ[F] y₁) x))) +
              flip12 ((TensorProduct.assoc F A A A).symm
                ((TensorProduct.map LinearMap.id (alphaAd mul (x₁ ⊗ₜ[F] y₁)))
                  (alphaMap mul b x)))) := by abel
        _ = _ := by rw [hsum]
  | add a b ha hb =>
    have hA : alphaAd mul (a + b) = alphaAd mul a + alphaAd mul b := by
      ext z; simp only [alphaAd, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
    have hsum := congrArg₂ (· + ·) ha hb
    simp only [alphaMap_add_r, hA, TensorProduct.map_add_right, LinearMap.add_apply, map_add,
      neg_add] at hsum ⊢
    calc
      _ = (-((TensorProduct.assoc F A A A).symm
              ((TensorProduct.map LinearMap.id (alphaAd mul r₂)) (alphaMap mul a x))) +
            flip12 ((TensorProduct.assoc F A A A).symm
              ((TensorProduct.map LinearMap.id (alphaAd mul a)) (alphaMap mul r₂ x)))) +
          (-((TensorProduct.assoc F A A A).symm
              ((TensorProduct.map LinearMap.id (alphaAd mul r₂)) (alphaMap mul b x))) +
            flip12 ((TensorProduct.assoc F A A A).symm
              ((TensorProduct.map LinearMap.id (alphaAd mul b)) (alphaMap mul r₂ x)))) := by abel
      _ = _ := by rw [hsum]

/-- Classical Jacobi identity for `alphaMap mul r` in a pre-Lie algebra `(A, mul)`:
`J_{α_r}^0(x) = Q(x)[[r, r]] + skewCorrection(x, r)`. -/
theorem jacobiOp_alpha_zero {mul : A →ₗ[F] A →ₗ[F] A} (hmul : IsLeftSymmetric mul)
    (r : A ⊗[F] A) (x : A) :
    jacobiOp 0 (alphaMap mul r) x =
      Q_op mul x (preLieCYBE mul r) + skewCorrection mul x r := by
  let flip12 : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    TensorProduct.map (TensorProduct.comm F A A).toLinearMap (LinearMap.id (R := F) (M := A))
  let anti12 : ((A ⊗[F] A) ⊗[F] A) →ₗ[F] ((A ⊗[F] A) ⊗[F] A) :=
    LinearMap.id (R := F) (M := (A ⊗[F] A) ⊗[F] A) - flip12
  have h1 := jacobi_part1_bilin hmul x r r
  have h2 := jacobi_part2_bilin hmul x r r
  have hsplit :
      TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaMap mul r) =
        TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaL mul r) +
          TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaAd mul r) := by
    rw [alphaMap_eq_alphaL_add_alphaAd, TensorProduct.map_add_right]
  have hdecomp : jacobiOp 0 (alphaMap mul r) x =
      (anti12 (TensorProduct.map (alphaMap mul r) (LinearMap.id (R := F) (M := A))
          (alphaMap mul r x)) -
        anti12 ((TensorProduct.assoc F A A A).symm
          (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaL mul r)
            (alphaMap mul r x)))) +
      (-((TensorProduct.assoc F A A A).symm
          (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaAd mul r)
            (alphaMap mul r x))) +
        flip12 ((TensorProduct.assoc F A A A).symm
          (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaAd mul r)
            (alphaMap mul r x)))) := by
    rw [jacobiOp_apply]
    change anti12 (TensorProduct.map (alphaMap mul r) (LinearMap.id (R := F) (M := A))
        (alphaMap mul r x) -
      (TensorProduct.assoc F A A A).symm
        (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaMap mul r)
          (alphaMap mul r x)) +
      (TensorProduct.assoc F A A A).symm ((0 : A) ⊗ₜ[F] alphaMap mul r x)) = _
    rw [TensorProduct.zero_tmul, map_zero, add_zero, hsplit, LinearMap.add_apply, map_add,
      map_sub, map_add]
    have hanti : ∀ t : (A ⊗[F] A) ⊗[F] A, anti12 t = t - flip12 t := fun _ => rfl
    rw [hanti ((TensorProduct.assoc F A A A).symm
      (TensorProduct.map (LinearMap.id (R := F) (M := A)) (alphaAd mul r) (alphaMap mul r x)))]
    abel
  rw [hdecomp, h1, h2, preLieCYBE_def, skewCorrection_def]
  calc
    Q_op mul x (preLieCYBEBilin mul r r + classicalSEqPart3 mul r r) +
        skewCorrectionBilin mul x (r - TensorProduct.comm F A A r) r +
        Q_op mul x (-classicalSEqPart3 mul r r)
        = (Q_op mul x (preLieCYBEBilin mul r r + classicalSEqPart3 mul r r) +
            Q_op mul x (-classicalSEqPart3 mul r r)) +
          skewCorrectionBilin mul x (r - TensorProduct.comm F A A r) r := by abel
    _ = Q_op mul x (preLieCYBEBilin mul r r) +
          skewCorrectionBilin mul x (r - TensorProduct.comm F A A r) r := by
        rw [← map_add]
        congr 2
        abel

private theorem Q_op_uTerm_eq_uTerm_alphaMap {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hu : u ∈ rightAnnihilator mul) (r : A ⊗[F] A) (x : A) :
    Q_op mul x (uTerm u r) = uTerm u (alphaMap mul r x) := by
  have hxu : mul x u = 0 := (mem_rightAnnihilator.mp hu) x
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [uTerm_tmul, map_sub, Q_op_tmul, alphaMap_tmul, map_add, hxu,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
    abel
  | add r₁ r₂ h₁ h₂ =>
    rw [map_add, map_add, alphaMap_add_r, map_add, h₁, h₂]

/-- Generalized Jacobi identity for `alphaMap mul r` with `u ∈ Ann_R(A)`:
`J_{α_r}^u(x) = Q(x)[[r, r]]_u + skewCorrection(x, r)`. -/
theorem jacobiOp_alpha_eq {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hmul : IsLeftSymmetric mul) (hu : u ∈ rightAnnihilator mul) (r : A ⊗[F] A) (x : A) :
    jacobiOp u (alphaMap mul r) x =
      Q_op mul x (genCYBE mul u r) + skewCorrection mul x r := by
  rw [jacobiOp_eq_zero_add, jacobiOp_alpha_zero hmul r x,
    ← Q_op_uTerm_eq_uTerm_alphaMap hu r x, genCYBE_def, map_add]
  abel

end JacobiExpansion

/-! ### 5. Dual Pre-Lie and Multiplicative `ω`-Pre-Lie Algebra Structures -/

section DualStructuresSufficient

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

private theorem isMultiplicativeOmegaPreLie_dualMulGen_of_tensor_eq_zero
    {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A}
    (hmul : IsLeftSymmetric mul) (hu : u ∈ rightAnnihilator mul)
    (h : ∀ x : A, Q_op mul x (genCYBE mul u r) + skewCorrection mul x r = 0) :
    IsMultiplicativeOmegaPreLie (dualMulGen mul u r) (thetaStar u) := by
  rw [isMultiplicativeOmegaPreLie_iff]
  intro a b c
  ext x
  rw [← sub_eq_zero]
  have hp := pair3_jacobiOp_dualMulGen mul u r a b c x
  rw [jacobiOp_alpha_eq hmul hu r x, h x, map_zero] at hp
  simpa only [LinearMap.sub_apply] using hp

private theorem alphaMap_annihilator {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hu : u ∈ annihilator mul) (r : A ⊗[F] A) :
    alphaMap mul r u = 0 := by
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    have ha := (mem_annihilator.mp hu) a
    have hb := (mem_annihilator.mp hu) b
    simp [alphaMap_tmul, commBracket_apply, ha.1, hb.1, hb.2]
  | add r₁ r₂ h₁ h₂ =>
    rw [alphaMap_add_r, h₁, h₂, add_zero]

private theorem isLeftSymmetric_dualMulGen_iff_isMultiplicativeOmegaPreLie
    {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {r : A ⊗[F] A} (hu : u ∈ annihilator mul) :
    IsLeftSymmetric (dualMulGen mul u r) ↔
      IsMultiplicativeOmegaPreLie (dualMulGen mul u r) (thetaStar u) := by
  have hθ : ∀ a b : Module.Dual F A,
      thetaStar u (dualMulGen mul u r a b) - thetaStar u (dualMulGen mul u r b a) = 0 := by
    intro a b
    simp only [thetaStar_apply, dualMulGen_apply, alphaMap_annihilator hu r, map_zero, zero_add]
    ring
  rw [isLeftSymmetric_iff, isMultiplicativeOmegaPreLie_iff]
  constructor
  · intro h a b c
    rw [hθ a b, zero_smul]
    have hab := h a b c
    calc
      dualMulGen mul u r (dualMulGen mul u r a b) c -
          dualMulGen mul u r a (dualMulGen mul u r b c) -
          dualMulGen mul u r (dualMulGen mul u r b a) c +
          dualMulGen mul u r b (dualMulGen mul u r a c)
          = (dualMulGen mul u r (dualMulGen mul u r a b) c -
              dualMulGen mul u r a (dualMulGen mul u r b c)) -
            (dualMulGen mul u r (dualMulGen mul u r b a) c -
              dualMulGen mul u r b (dualMulGen mul u r a c)) := by abel
      _ = 0 := sub_eq_zero.mpr hab
  · intro h a b c
    have hab := h a b c
    rw [hθ a b, zero_smul] at hab
    apply sub_eq_zero.mp
    calc
      (dualMulGen mul u r (dualMulGen mul u r a b) c -
          dualMulGen mul u r a (dualMulGen mul u r b c)) -
        (dualMulGen mul u r (dualMulGen mul u r b a) c -
          dualMulGen mul u r b (dualMulGen mul u r a c))
          = dualMulGen mul u r (dualMulGen mul u r a b) c -
              dualMulGen mul u r a (dualMulGen mul u r b c) -
              dualMulGen mul u r (dualMulGen mul u r b a) c +
              dualMulGen mul u r b (dualMulGen mul u r a c) := by abel
      _ = 0 := hab

/-- Symmetric solutions of the classical `S`-equation induce a pre-Lie algebra structure on the
dual space `A*`. -/
theorem dualMul_isLeftSymmetric_of_symm_classicalSEq {mul : A →ₗ[F] A →ₗ[F] A} {r : A ⊗[F] A}
    (hmul : IsLeftSymmetric mul) (hsym : IsSymmetricTensor r) (hS : classicalSEq mul r = 0) :
    IsLeftSymmetric (dualMul mul r) := by
  rw [← dualMulGen_zero mul r]
  rw [isLeftSymmetric_dualMulGen_iff_isMultiplicativeOmegaPreLie (annihilator mul).zero_mem]
  refine isMultiplicativeOmegaPreLie_dualMulGen_of_tensor_eq_zero hmul
    (rightAnnihilator mul).zero_mem fun x => ?_
  rw [genCYBE_zero, preLieCYBE_eq_neg_classicalSEq_of_symm mul hsym, hS, neg_zero, map_zero,
    skewCorrection_eq_zero_of_symm mul x hsym, add_zero]

/-- Factorizable solutions of the classical Yang--Baxter equation induce a pre-Lie algebra
structure on the dual space `A*`. -/
theorem dualMul_isLeftSymmetric_of_factorizable {mul : A →ₗ[F] A →ₗ[F] A} {r : A ⊗[F] A}
    (hmul : IsLeftSymmetric mul) (hfac : IsFactorizableCYBESolution mul r) :
    IsLeftSymmetric (dualMul mul r) := by
  rcases isFactorizableCYBESolution_iff.mp hfac with ⟨hcybe, hinv, _⟩
  rw [← dualMulGen_zero mul r]
  rw [isLeftSymmetric_dualMulGen_iff_isMultiplicativeOmegaPreLie (annihilator mul).zero_mem]
  refine isMultiplicativeOmegaPreLie_dualMulGen_of_tensor_eq_zero hmul
    (rightAnnihilator mul).zero_mem fun x => ?_
  rw [genCYBE_zero, hcybe, map_zero, skewCorrection_eq_zero_of_isLAdInvariant hmul hinv x,
    add_zero]

/-- Symmetric solutions of the `u`-generalized `S`-equation with `u ∈ Ann_R(A)` induce a
multiplicative `ω`-pre-Lie algebra structure on `(A*, ∘_u, θ^*)`. -/
theorem dualMulGen_isMultiplicativeOmegaPreLie_of_symm_genSEq {mul : A →ₗ[F] A →ₗ[F] A}
    {u : A} {r : A ⊗[F] A} (hmul : IsLeftSymmetric mul) (hu : u ∈ rightAnnihilator mul)
    (hsym : IsSymmetricTensor r) (hS : genSEq mul u r = 0) :
    IsMultiplicativeOmegaPreLie (dualMulGen mul u r) (thetaStar u) := by
  refine isMultiplicativeOmegaPreLie_dualMulGen_of_tensor_eq_zero hmul hu fun x => ?_
  rw [genCYBE_eq_neg_genSEq_of_symm mul u hsym, hS, neg_zero, map_zero,
    skewCorrection_eq_zero_of_symm mul x hsym, add_zero]

/-- Factorizable solutions of the `u`-generalized Yang--Baxter equation with `u ∈ Ann_R(A)` induce
a multiplicative `ω`-pre-Lie algebra structure on `(A*, ∘_u, θ^*)`. -/
theorem dualMulGen_isMultiplicativeOmegaPreLie_of_factorizable {mul : A →ₗ[F] A →ₗ[F] A}
    {u : A} {r : A ⊗[F] A} (hmul : IsLeftSymmetric mul) (hu : u ∈ rightAnnihilator mul)
    (hfac : IsFactorizableGenCYBESolution mul u r) :
    IsMultiplicativeOmegaPreLie (dualMulGen mul u r) (thetaStar u) := by
  rcases isFactorizableGenCYBESolution_iff.mp hfac with ⟨hcybe, hinv, _⟩
  refine isMultiplicativeOmegaPreLie_dualMulGen_of_tensor_eq_zero hmul hu fun x => ?_
  rw [hcybe, map_zero, skewCorrection_eq_zero_of_isLAdInvariant hmul hinv x, add_zero]

/-- Symmetric solutions of the `u`-generalized `S`-equation with `u ∈ Ann(A)` induce an ordinary
pre-Lie algebra structure on `(A*, ∘_u)`. -/
theorem dualMulGen_isLeftSymmetric_of_symm_genSEq {mul : A →ₗ[F] A →ₗ[F] A}
    {u : A} {r : A ⊗[F] A} (hmul : IsLeftSymmetric mul) (hu : u ∈ annihilator mul)
    (hsym : IsSymmetricTensor r) (hS : genSEq mul u r = 0) :
    IsLeftSymmetric (dualMulGen mul u r) := by
  rw [isLeftSymmetric_dualMulGen_iff_isMultiplicativeOmegaPreLie hu]
  exact dualMulGen_isMultiplicativeOmegaPreLie_of_symm_genSEq hmul
    (annihilator_le_rightAnnihilator mul hu) hsym hS

/-- Factorizable solutions of the `u`-generalized Yang--Baxter equation with `u ∈ Ann(A)` induce
an ordinary pre-Lie algebra structure on `(A*, ∘_u)`. -/
theorem dualMulGen_isLeftSymmetric_of_factorizable {mul : A →ₗ[F] A →ₗ[F] A}
    {u : A} {r : A ⊗[F] A} (hmul : IsLeftSymmetric mul) (hu : u ∈ annihilator mul)
    (hfac : IsFactorizableGenCYBESolution mul u r) :
    IsLeftSymmetric (dualMulGen mul u r) := by
  rw [isLeftSymmetric_dualMulGen_iff_isMultiplicativeOmegaPreLie hu]
  exact dualMulGen_isMultiplicativeOmegaPreLie_of_factorizable hmul
    (annihilator_le_rightAnnihilator mul hu) hfac

end DualStructuresSufficient

section DualStructuresEquiv

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Module.Finite F A]

/-- Characterization of the multiplicative `ω`-pre-Lie algebra structure on `(A*, ∘_u, θ^*)`
for `u ∈ Ann_R(A)` via the `u`-generalized Yang--Baxter tensor identity. -/
theorem dualMulGen_isMultiplicativeOmegaPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hmul : IsLeftSymmetric mul) (hu : u ∈ rightAnnihilator mul) (r : A ⊗[F] A) :
    IsMultiplicativeOmegaPreLie (dualMulGen mul u r) (thetaStar u) ↔
      ∀ x : A, Q_op mul x (genCYBE mul u r) + skewCorrection mul x r = 0 := by
  refine ⟨fun h x => ?_, isMultiplicativeOmegaPreLie_dualMulGen_of_tensor_eq_zero hmul hu⟩
  rw [← jacobiOp_alpha_eq hmul hu r x]
  refine tensor3_eq_zero_of_pair3_eq_zero fun a b c => ?_
  rw [← pair3_jacobiOp_dualMulGen mul u r a b c x]
  have hab := (isMultiplicativeOmegaPreLie_iff.mp h) a b c
  simp only [hab, sub_self, LinearMap.zero_apply]

/-- Characterization of the dual pre-Lie algebra structure on `(A*, ∘)` via the classical
Yang--Baxter tensor identity. -/
theorem dualMul_isLeftSymmetric_iff {mul : A →ₗ[F] A →ₗ[F] A} (hmul : IsLeftSymmetric mul)
    (r : A ⊗[F] A) :
    IsLeftSymmetric (dualMul mul r) ↔
      ∀ x : A, Q_op mul x (preLieCYBE mul r) + skewCorrection mul x r = 0 := by
  rw [← dualMulGen_zero mul r,
    isLeftSymmetric_dualMulGen_iff_isMultiplicativeOmegaPreLie (annihilator mul).zero_mem,
    dualMulGen_isMultiplicativeOmegaPreLie_iff hmul (rightAnnihilator mul).zero_mem r]
  simp only [genCYBE_zero]

/-- Characterization of the dual pre-Lie algebra structure on `(A*, ∘_u)` for `u ∈ Ann(A)` via
the `u`-generalized Yang--Baxter tensor identity. -/
theorem dualMulGen_isLeftSymmetric_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    (hmul : IsLeftSymmetric mul) (hu : u ∈ annihilator mul) (r : A ⊗[F] A) :
    IsLeftSymmetric (dualMulGen mul u r) ↔
      ∀ x : A, Q_op mul x (genCYBE mul u r) + skewCorrection mul x r = 0 := by
  rw [isLeftSymmetric_dualMulGen_iff_isMultiplicativeOmegaPreLie hu]
  exact dualMulGen_isMultiplicativeOmegaPreLie_iff hmul (annihilator_le_rightAnnihilator mul hu) r

end DualStructuresEquiv

end Papers.arxiv_2606_04041
