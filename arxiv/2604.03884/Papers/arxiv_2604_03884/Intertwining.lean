module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrun Zhao, Nengkun Yu, "Formalizing CHSH
   Rigidity in Lean 4", arXiv:2604.03884, https://arxiv.org/abs/2604.03884. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03884.Defs
public import Papers.arxiv_2604_03884.TsirelsonAndGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Local Isometries, Intertwining Relations, and Expectation Bridge (`arXiv:2604.03884`)

This module formalizes the local extraction circuits and expectation bridge from Sections 4 and 5
of `main.tex` (`arXiv:2604.03884`):
1. The controlled gate `control`, ancilla embedding `embed`, extraction unitaries `unitaryUA` and
   `unitaryUB`, local isometries `VA` and `VB`, and the isometric tensor-regrouping equivalence
   `regSwap`.
2. Exact intertwining identities `(Z ⊗ I) V_A = V_A A₀` and `(H ⊗ I) V_B = V_B B₀`, and
   approximate intertwining norm bounds for `A₁` (`X`) and `B₁` (`H'`).
3. Comparison of physical and ideal CHSH vectors (`chshPhys`, `chshIdeal`) and the expectation
   bridge `chsh_to_K_expectation` (`Re⟨Ψ | K ⊗ I | Ψ⟩ ≥ 2√2 - δ(ε)`).

## Main definitions

* `Papers.arxiv_2604_03884.embed`, `control`, `unitaryUA`, `VA`, `unitaryUB`, `VB`: local
  extraction circuits and isometries.
* `Papers.arxiv_2604_03884.regSwapEquiv`, `regSwap`: canonical isometric regrouping
  `(Qubit ⊗ H_A) ⊗ (Qubit ⊗ H_B) ≃ₗᵢ (Qubit ⊗ Qubit) ⊗ (H_A ⊗ H_B)`.
* `Papers.arxiv_2604_03884.delta`, `extractedState`, `chshPhys`, `chshIdeal`: error parameter
  `δ(ε) = ε + 4√(c ε)`, extracted state `Ψ`, and physical/ideal CHSH vectors.

## Main results

* `Papers.arxiv_2604_03884.pauliZ_intertwine_VA`, `hadamard_intertwine_VB`: exact intertwining
  relations for `A₀` and `B₀`.
* `Papers.arxiv_2604_03884.norm_pauliX_intertwine_VA_le`,
  `norm_hadamardPrime_intertwine_VB_le`: approximate intertwining bounds for `A₁` and `B₁`.
* `Papers.arxiv_2604_03884.norm_chshIdeal_sub_chshPhys_le`:
  `‖CHSH_ideal - CHSH_phys‖ ≤ 4√(c ε)`.
* `Papers.arxiv_2604_03884.chsh_to_K_expectation`: `Re⟨Ψ | K ⊗ I | Ψ⟩ ≥ 2√2 - δ(ε)`.
-/

public section

namespace Papers.arxiv_2604_03884

open scoped TensorProduct InnerProductSpace

/-! ### Controlled gates, ancilla embeddings, and local isometries -/

section LocalIsometries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Ancilla embedding `S_aux = |aux⟩ ⊗ I : H →ₗ[ℂ] Qubit ⊗[ℂ] H` (`main.tex`, Section 5). -/
noncomputable def embed (aux : Qubit) : H →ₗ[ℂ] (Qubit ⊗[ℂ] H) :=
  (TensorProduct.mk ℂ Qubit H) aux

@[simp] theorem embed_apply (aux : Qubit) (v : H) : embed aux v = aux ⊗ₜ[ℂ] v := by
  simp [embed]

/-- Embedding with a unit ancilla vector preserves norms. -/
theorem norm_embed {aux : Qubit} (haux : ‖aux‖ = 1) (v : H) :
    ‖embed aux v‖ = ‖v‖ := by
  rw [embed_apply, TensorProduct.norm_tmul, haux, one_mul]

/-- Embedding with a unit ancilla vector is an isometry. -/
theorem isometry_embed {aux : Qubit} (haux : ‖aux‖ = 1) :
    Isometry (embed (H := H) aux) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_embed haux)

/-- Controlled gate `C_A = (|0⟩⟨0| ⊗ I) + (|1⟩⟨1| ⊗ A)` on `Qubit ⊗[ℂ] H`
(`main.tex`, Section 5). -/
noncomputable def control (A : H →ₗ[ℂ] H) : (Qubit ⊗[ℂ] H) →ₗ[ℂ] (Qubit ⊗[ℂ] H) :=
  TensorProduct.map proj0 (LinearMap.id : H →ₗ[ℂ] H) + TensorProduct.map proj1 A

@[simp] theorem control_ket0_tmul (A : H →ₗ[ℂ] H) (v : H) :
    control A (ket0 ⊗ₜ[ℂ] v) = ket0 ⊗ₜ[ℂ] v := by
  simp [control]

@[simp] theorem control_ket1_tmul (A : H →ₗ[ℂ] H) (v : H) :
    control A (ket1 ⊗ₜ[ℂ] v) = ket1 ⊗ₜ[ℂ] A v := by
  simp [control]

private theorem isSymmetric_proj0 : proj0.IsSymmetric := by
  intro x y
  simp only [proj0_apply, inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm x ket0, ← mul_comm]

private theorem isSymmetric_proj1 : proj1.IsSymmetric := by
  intro x y
  simp only [proj1_apply, inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm x ket1, ← mul_comm]

/-- For a binary observable `A`, the controlled gate `C_A` is itself a binary observable (hence
self-adjoint and unitary). -/
theorem isBinaryObservable_control (A : H →ₗ[ℂ] H) [hA : IsBinaryObservable A] :
    IsBinaryObservable (control A) where
  symm := by
    intro x y
    simp only [control, LinearMap.add_apply, inner_add_left, inner_add_right]
    rw [IsBinaryObservable.isSymmetric_tensorMap isSymmetric_proj0 (fun _ _ ↦ rfl) x y,
      IsBinaryObservable.isSymmetric_tensorMap isSymmetric_proj1 hA.symm x y]
  sq_one := by
    apply TensorProduct.ext'
    intro q v
    rw [qubit_decomp q]
    simp [TensorProduct.add_tmul, ← TensorProduct.smul_tmul']

/-- Alice's canonical extraction unitary `U_A = C_{A₁} (H ⊗ I) C_{A₀} (H ⊗ I)`
(`main.tex`, Sections 4–5). -/
noncomputable def unitaryUA (A0 A1 : H →ₗ[ℂ] H) :
    (Qubit ⊗[ℂ] H) →ₗ[ℂ] (Qubit ⊗[ℂ] H) :=
  control A1 ∘ₗ TensorProduct.map hadamard (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ
    control A0 ∘ₗ TensorProduct.map hadamard (LinearMap.id : H →ₗ[ℂ] H)

/-- Alice's local extraction isometry `V_A = U_A (|0⟩ ⊗ I)` (`main.tex`, Sections 4–5). -/
noncomputable def VA (A0 A1 : H →ₗ[ℂ] H) : H →ₗ[ℂ] (Qubit ⊗[ℂ] H) :=
  (unitaryUA A0 A1).comp (embed ket0)

/-- Bob's rotated extraction unitary `U_B = (R ⊗ I) U_A(B₀, B₁) (R† ⊗ I)`
(`main.tex`, Sections 4–5). -/
noncomputable def unitaryUB (B0 B1 : H →ₗ[ℂ] H) :
    (Qubit ⊗[ℂ] H) →ₗ[ℂ] (Qubit ⊗[ℂ] H) :=
  TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ
    unitaryUA B0 B1 ∘ₗ
    TensorProduct.map rotation.adjoint (LinearMap.id : H →ₗ[ℂ] H)

/-- Bob's local extraction isometry `V_B = U_B (|aux⟩ ⊗ I)` (`main.tex`, Sections 4–5). -/
noncomputable def VB (B0 B1 : H →ₗ[ℂ] H) : H →ₗ[ℂ] (Qubit ⊗[ℂ] H) :=
  (unitaryUB B0 B1).comp (embed auxState)

/-- `unitaryUA A0 A1` is an isometry whenever `A0, A1` are binary observables. -/
theorem isometry_unitaryUA (A0 A1 : H →ₗ[ℂ] H)
    [IsBinaryObservable A0] [IsBinaryObservable A1] :
    Isometry (unitaryUA A0 A1) := by
  have : IsBinaryObservable hadamard := isBinaryObservable_hadamard
  have hH : Isometry (TensorProduct.map hadamard (LinearMap.id : H →ₗ[ℂ] H)) :=
    have : IsBinaryObservable (TensorProduct.map hadamard (LinearMap.id : H →ₗ[ℂ] H)) :=
      IsBinaryObservable.rTensor hadamard
    IsBinaryObservable.isometry _
  have hC0 : Isometry (control A0) :=
    have : IsBinaryObservable (control A0) := isBinaryObservable_control A0
    IsBinaryObservable.isometry _
  have hC1 : Isometry (control A1) :=
    have : IsBinaryObservable (control A1) := isBinaryObservable_control A1
    IsBinaryObservable.isometry _
  exact hC1.comp (hH.comp (hC0.comp hH))

/-- `VA A0 A1` is a local isometry `H → Qubit ⊗ H`. -/
theorem isometry_VA (A0 A1 : H →ₗ[ℂ] H)
    [IsBinaryObservable A0] [IsBinaryObservable A1] :
    Isometry (VA A0 A1) :=
  (isometry_unitaryUA A0 A1).comp (isometry_embed norm_ket0)

/-- Bundle `VA A0 A1` as a `LinearIsometry`. -/
noncomputable def VAIsometry (A0 A1 : H →ₗ[ℂ] H)
    [IsBinaryObservable A0] [IsBinaryObservable A1] : H →ₗᵢ[ℂ] (Qubit ⊗[ℂ] H) :=
  { toLinearMap := VA A0 A1
    norm_map' := fun v ↦ by
      have h := (isometry_VA A0 A1).dist_eq v 0
      simpa [dist_zero_right] using h }

@[simp] theorem toLinearMap_VAIsometry (A0 A1 : H →ₗ[ℂ] H)
    [IsBinaryObservable A0] [IsBinaryObservable A1] :
    (VAIsometry A0 A1).toLinearMap = VA A0 A1 := by
  simp [VAIsometry]

/-- Simplified expression for Bob's isometry: `V_B = (R ⊗ I) ∘ V_A(B₀, B₁)`. -/
theorem VB_eq_rotation_comp_VA (B0 B1 : H →ₗ[ℂ] H) :
    VB B0 B1 = TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ VA B0 B1 := by
  have : IsBinaryObservable rotation := isBinaryObservable_rotation
  apply LinearMap.ext
  intro v
  simp only [VB, unitaryUB, VA, LinearMap.comp_apply, embed_apply, auxState_eq,
    TensorProduct.map_tmul, LinearMap.id_apply, rotation_adjoint,
    IsBinaryObservable.apply_apply]

private theorem isometry_linearMap_comp {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {f : F →ₗ[ℂ] G} {g : E →ₗ[ℂ] F} (hf : Isometry f) (hg : Isometry g) :
    Isometry (f ∘ₗ g) := by
  rw [LinearMap.coe_comp]
  exact hf.comp hg

/-- `unitaryUB B0 B1` is an isometry whenever `B0, B1` are binary observables. -/
theorem isometry_unitaryUB (B0 B1 : H →ₗ[ℂ] H)
    [IsBinaryObservable B0] [IsBinaryObservable B1] :
    Isometry (unitaryUB B0 B1) := by
  have : IsBinaryObservable rotation := isBinaryObservable_rotation
  have hR : Isometry (TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H)) :=
    have : IsBinaryObservable (TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H)) :=
      IsBinaryObservable.rTensor rotation
    IsBinaryObservable.isometry _
  rw [unitaryUB, rotation_adjoint]
  exact isometry_linearMap_comp hR (isometry_linearMap_comp (isometry_unitaryUA B0 B1) hR)

/-- `VB B0 B1` is a local isometry `H → Qubit ⊗ H`. -/
theorem isometry_VB (B0 B1 : H →ₗ[ℂ] H)
    [IsBinaryObservable B0] [IsBinaryObservable B1] :
    Isometry (VB B0 B1) := by
  have : IsBinaryObservable rotation := isBinaryObservable_rotation
  have hR : Isometry (TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H)) :=
    have : IsBinaryObservable (TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H)) :=
      IsBinaryObservable.rTensor rotation
    IsBinaryObservable.isometry _
  rw [VB_eq_rotation_comp_VA]
  exact isometry_linearMap_comp hR (isometry_VA B0 B1)

/-- Bundle `VB B0 B1` as a `LinearIsometry`. -/
noncomputable def VBIsometry (B0 B1 : H →ₗ[ℂ] H)
    [IsBinaryObservable B0] [IsBinaryObservable B1] : H →ₗᵢ[ℂ] (Qubit ⊗[ℂ] H) :=
  { toLinearMap := VB B0 B1
    norm_map' := fun v ↦ by
      have h := (isometry_VB B0 B1).dist_eq v 0
      simpa [dist_zero_right] using h }

@[simp] theorem toLinearMap_VBIsometry (B0 B1 : H →ₗ[ℂ] H)
    [IsBinaryObservable B0] [IsBinaryObservable B1] :
    (VBIsometry B0 B1).toLinearMap = VB B0 B1 := by
  simp [VBIsometry]

/-- Closed-form action of `V_A`:
`V_A(v) = (1/2) (|0⟩ ⊗ (v + A₀ v)) + (1/2) (|1⟩ ⊗ A₁ (v - A₀ v))`. -/
theorem VA_apply (A0 A1 : H →ₗ[ℂ] H) (v : H) :
    VA A0 A1 v =
      (2 : ℂ)⁻¹ • (ket0 ⊗ₜ[ℂ] (v + A0 v)) + (2 : ℂ)⁻¹ • (ket1 ⊗ₜ[ℂ] A1 (v - A0 v)) := by
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    push_cast
    rfl
  simp only [VA, unitaryUA, LinearMap.comp_apply, embed_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, hadamard_ket0, ← TensorProduct.smul_tmul', TensorProduct.add_tmul,
    map_smul, map_add, control_ket0_tmul, control_ket1_tmul, hadamard_ket1,
    TensorProduct.sub_tmul, map_sub, smul_add, smul_sub, smul_smul, hinv2]
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub]
  module

/-- Exact Alice intertwining for `A₀`: `(Z ⊗ I) V_A = V_A A₀` (`main.tex`, Section 4). -/
theorem pauliZ_intertwine_VA (A0 A1 : H →ₗ[ℂ] H) [IsBinaryObservable A0] :
    TensorProduct.map pauliZ (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ VA A0 A1 = VA A0 A1 ∘ₗ A0 := by
  apply LinearMap.ext
  intro v
  have hsq : A0 (A0 v) = v := IsBinaryObservable.apply_apply A0 v
  simp only [LinearMap.comp_apply, VA_apply, map_add, map_smul, TensorProduct.map_tmul,
    LinearMap.id_apply, pauliZ_ket0, pauliZ_ket1, hsq, TensorProduct.neg_tmul,
    map_sub, TensorProduct.tmul_add, TensorProduct.tmul_sub]
  module

/-- Exact algebraic formula for Alice's `A₁`-intertwining defect:
`((X ⊗ I) V_A - V_A A₁)(v) = -(1/2) |0⟩ ⊗ {A₀, A₁} v + (1/2) |1⟩ ⊗ A₁ {A₀, A₁} v`. -/
theorem pauliX_intertwine_VA_defect (A0 A1 : H →ₗ[ℂ] H) [IsBinaryObservable A1] (v : H) :
    (TensorProduct.map pauliX (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ VA A0 A1 - VA A0 A1 ∘ₗ A1) v =
      (-(2 : ℂ)⁻¹) • (ket0 ⊗ₜ[ℂ] (A0 ∘ₗ A1 + A1 ∘ₗ A0) v) +
        (2 : ℂ)⁻¹ • (ket1 ⊗ₜ[ℂ] A1 ((A0 ∘ₗ A1 + A1 ∘ₗ A0) v)) := by
  have hsq : A1 (A1 v) = v := IsBinaryObservable.apply_apply A1 v
  have hsq' : A1 (A1 (A0 v)) = A0 v := IsBinaryObservable.apply_apply A1 (A0 v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, VA_apply, map_add, map_sub, map_smul,
    TensorProduct.map_tmul, LinearMap.id_apply, pauliX_ket0, pauliX_ket1, hsq, hsq',
    LinearMap.add_apply, TensorProduct.tmul_add, TensorProduct.tmul_sub]
  module

/-- Exact Bob intertwining for `B₀`: `(H ⊗ I) V_B = V_B B₀` (`main.tex`, Section 4). -/
theorem hadamard_intertwine_VB (B0 B1 : H →ₗ[ℂ] H) [IsBinaryObservable B0] :
    TensorProduct.map hadamard (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ VB B0 B1 = VB B0 B1 ∘ₗ B0 := by
  have : IsBinaryObservable rotation := isBinaryObservable_rotation
  rw [VB_eq_rotation_comp_VA, ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]
  have hHR : hadamard ∘ₗ rotation = rotation ∘ₗ pauliZ := by
    rw [← rotation_conj_pauliZ, rotation_adjoint, LinearMap.comp_assoc,
      LinearMap.comp_assoc, this.sq_one, LinearMap.comp_id]
  have hsplit : TensorProduct.map (rotation ∘ₗ pauliZ) (LinearMap.id : H →ₗ[ℂ] H) =
      TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ
        TensorProduct.map pauliZ (LinearMap.id : H →ₗ[ℂ] H) := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp]
  rw [hHR, hsplit, LinearMap.comp_assoc, pauliZ_intertwine_VA, ← LinearMap.comp_assoc]

/-- Bob's `B₁`-intertwining defect equals `(R ⊗ I)` composed with Alice's defect for `(B₀, B₁)`. -/
theorem hadamardPrime_intertwine_VB_defect (B0 B1 : H →ₗ[ℂ] H) :
    TensorProduct.map hadamardPrime (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ VB B0 B1 - VB B0 B1 ∘ₗ B1 =
      TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ
        (TensorProduct.map pauliX (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ VA B0 B1 - VA B0 B1 ∘ₗ B1) := by
  have : IsBinaryObservable rotation := isBinaryObservable_rotation
  have hHpR : hadamardPrime ∘ₗ rotation = rotation ∘ₗ pauliX := by
    rw [← rotation_conj_pauliX, rotation_adjoint, LinearMap.comp_assoc,
      LinearMap.comp_assoc, this.sq_one, LinearMap.comp_id]
  have hsplit : TensorProduct.map (rotation ∘ₗ pauliX) (LinearMap.id : H →ₗ[ℂ] H) =
      TensorProduct.map rotation (LinearMap.id : H →ₗ[ℂ] H) ∘ₗ
        TensorProduct.map pauliX (LinearMap.id : H →ₗ[ℂ] H) := by
    rw [← TensorProduct.map_comp, LinearMap.id_comp]
  rw [VB_eq_rotation_comp_VA, LinearMap.comp_sub, ← LinearMap.comp_assoc,
    ← TensorProduct.map_comp, LinearMap.id_comp, hHpR, hsplit]
  simp only [LinearMap.comp_assoc]

end LocalIsometries

/-! ### Tensor regrouping `regSwap` and lifted intertwining norm bounds -/

section RegSwapAndIntertwining

variable {H_A H_B : Type*} [NormedAddCommGroup H_A] [NormedAddCommGroup H_B]
  [InnerProductSpace ℂ H_A] [InnerProductSpace ℂ H_B]

/-- Canonical linear isometry equivalence regrouping
`(Qubit ⊗ H_A) ⊗ (Qubit ⊗ H_B) ≃ₗᵢ (Qubit ⊗ Qubit) ⊗ (H_A ⊗ H_B)` (`main.tex`, Section 4–5). -/
noncomputable def regSwapEquiv :
    ((Qubit ⊗[ℂ] H_A) ⊗[ℂ] (Qubit ⊗[ℂ] H_B)) ≃ₗᵢ[ℂ]
      ((Qubit ⊗[ℂ] Qubit) ⊗[ℂ] (H_A ⊗[ℂ] H_B)) :=
  let assoc₁ := TensorProduct.assocIsometry ℂ Qubit H_A (Qubit ⊗[ℂ] H_B)
  let inner :=
    (TensorProduct.assocIsometry ℂ H_A Qubit H_B).symm.trans
      (((TensorProduct.commIsometry ℂ H_A Qubit).rTensor H_B).trans
        (TensorProduct.assocIsometry ℂ Qubit H_A H_B))
  let mapMid := inner.lTensor Qubit
  let assoc₂ := (TensorProduct.assocIsometry ℂ Qubit Qubit (H_A ⊗[ℂ] H_B)).symm
  assoc₁.trans (mapMid.trans assoc₂)

/-- The linear map underlying `regSwapEquiv` (`main.tex`, Section 5). -/
noncomputable def regSwap :
    ((Qubit ⊗[ℂ] H_A) ⊗[ℂ] (Qubit ⊗[ℂ] H_B)) →ₗ[ℂ]
      ((Qubit ⊗[ℂ] Qubit) ⊗[ℂ] (H_A ⊗[ℂ] H_B)) :=
  regSwapEquiv.toLinearEquiv.toLinearMap

@[simp] theorem regSwap_tmul (qA : Qubit) (a : H_A) (qB : Qubit) (b : H_B) :
    regSwap ((qA ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] (qB ⊗ₜ[ℂ] b)) = (qA ⊗ₜ[ℂ] qB) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b) := by
  simp [regSwap, regSwapEquiv]

/-- `regSwap` is an isometry. -/
theorem isometry_regSwap : Isometry (regSwap (H_A := H_A) (H_B := H_B)) :=
  regSwapEquiv.isometry

/-- `regSwap` preserves norms. -/
@[simp] theorem norm_regSwap (x : (Qubit ⊗[ℂ] H_A) ⊗[ℂ] (Qubit ⊗[ℂ] H_B)) :
    ‖regSwap x‖ = ‖x‖ :=
  regSwapEquiv.norm_map x

/-- `regSwap` preserves inner products. -/
@[simp] theorem inner_regSwap (x y : (Qubit ⊗[ℂ] H_A) ⊗[ℂ] (Qubit ⊗[ℂ] H_B)) :
    ⟪regSwap x, regSwap y⟫_ℂ = ⟪x, y⟫_ℂ :=
  regSwapEquiv.inner_map_map x y

/-- Action of `(O_A ⊗ O_B) ⊗ I` after `regSwap` equals `regSwap` after `(O_A ⊗ I) ⊗ (O_B ⊗ I)`. -/
theorem tensorMap_regSwap (O_A O_B : Qubit →ₗ[ℂ] Qubit)
    (x : (Qubit ⊗[ℂ] H_A) ⊗[ℂ] (Qubit ⊗[ℂ] H_B)) :
    TensorProduct.map (TensorProduct.map O_A O_B)
        (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (regSwap x) =
      regSwap (TensorProduct.map
        (TensorProduct.map O_A (LinearMap.id : H_A →ₗ[ℂ] H_A))
        (TensorProduct.map O_B (LinearMap.id : H_B →ₗ[ℂ] H_B)) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | tmul qA a =>
      induction v using TensorProduct.inductionOn with
      | tmul qB b => simp
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [TensorProduct.tmul_add, map_add, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]

/-- Exact norm identity for Alice's `A₁`-intertwining defect on any bipartite state `ψ`:
`‖(((X ⊗ I) V_A - V_A A₁) ⊗ I) ψ‖ = (1/√2) ‖({A₀, A₁} ⊗ I) ψ‖`. -/
theorem norm_pauliX_intertwine_VA_tensor (A0 A1 : H_A →ₗ[ℂ] H_A)
    [IsBinaryObservable A1] (ψ : H_A ⊗[ℂ] H_B) :
    ‖TensorProduct.map
        (TensorProduct.map pauliX (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ VA A0 A1 - VA A0 A1 ∘ₗ A1)
        (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ‖ =
      (Real.sqrt 2)⁻¹ * ‖applyAlice (H_B := H_B) (A0 ∘ₗ A1 + A1 ∘ₗ A0) ψ‖ := by
  set D := TensorProduct.map pauliX (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ VA A0 A1 - VA A0 A1 ∘ₗ A1
  set M := A0 ∘ₗ A1 + A1 ∘ₗ A0
  have hassoc : TensorProduct.assoc ℂ Qubit H_A H_B
      (TensorProduct.map D (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ) =
      (-(2 : ℂ)⁻¹) • (ket0 ⊗ₜ[ℂ] applyAlice M ψ) +
        (2 : ℂ)⁻¹ • (ket1 ⊗ₜ[ℂ] applyAlice A1 (applyAlice M ψ)) := by
    induction ψ using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, D, pauliX_intertwine_VA_defect,
        map_add, map_smul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
        TensorProduct.assoc_tmul, applyAlice_tmul, M]
    | add x y hx hy =>
      simp only [map_add, hx, hy, TensorProduct.tmul_add, smul_add]
      abel
  have hnorm_eq : ‖TensorProduct.map D (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ‖ ^ 2 =
      ((Real.sqrt 2)⁻¹ * ‖applyAlice (H_B := H_B) M ψ‖) ^ 2 := by
    rw [← TensorProduct.norm_assoc (TensorProduct.map D (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ), hassoc]
    have horth : ⟪(-(2 : ℂ)⁻¹) • (ket0 ⊗ₜ[ℂ] applyAlice M ψ),
        (2 : ℂ)⁻¹ • (ket1 ⊗ₜ[ℂ] applyAlice A1 (applyAlice M ψ))⟫_ℂ = 0 := by
      simp [inner_smul_left, inner_smul_right]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
    have hA1 : ‖applyAlice (H_B := H_B) A1 (applyAlice M ψ)‖ = ‖applyAlice M ψ‖ := by
      have : IsBinaryObservable (applyAlice (H_B := H_B) A1) := isBinaryObservable_applyAlice A1
      exact IsBinaryObservable.norm_map _ _
    simp only [norm_smul, TensorProduct.norm_tmul, norm_ket0, norm_ket1, one_mul, hA1,
      norm_neg, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_eq

/-- Exact norm identity for Bob's `B₁`-intertwining defect on any bipartite state `ψ`:
`‖(I ⊗ ((H' ⊗ I) V_B - V_B B₁)) ψ‖ = (1/√2) ‖(I ⊗ {B₀, B₁}) ψ‖`. -/
theorem norm_hadamardPrime_intertwine_VB_tensor (B0 B1 : H_B →ₗ[ℂ] H_B)
    [IsBinaryObservable B1] (ψ : H_A ⊗[ℂ] H_B) :
    ‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
        (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ VB B0 B1 -
          VB B0 B1 ∘ₗ B1) ψ‖ =
      (Real.sqrt 2)⁻¹ * ‖applyBob (H_A := H_A) (B0 ∘ₗ B1 + B1 ∘ₗ B0) ψ‖ := by
  have : IsBinaryObservable rotation := isBinaryObservable_rotation
  set D0 := TensorProduct.map pauliX (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ VA B0 B1 - VA B0 B1 ∘ₗ B1
  set R_id := TensorProduct.map rotation (LinearMap.id : H_B →ₗ[ℂ] H_B)
  have hRbin : IsBinaryObservable R_id := IsBinaryObservable.rTensor rotation
  have hR_l : IsBinaryObservable (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) R_id) :=
    IsBinaryObservable.lTensor R_id
  have hstep1 :
      TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
          (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ VB B0 B1 -
            VB B0 B1 ∘ₗ B1) ψ =
        TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) R_id
          (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) D0 ψ) := by
    rw [hadamardPrime_intertwine_VB_defect, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, LinearMap.comp_id]
  rw [hstep1, IsBinaryObservable.norm_map]
  have hcomm_eq1 : ∀ x : H_A ⊗[ℂ] H_B,
      TensorProduct.comm ℂ H_A (Qubit ⊗[ℂ] H_B)
        (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) D0 x) =
      TensorProduct.map D0 (LinearMap.id : H_A →ₗ[ℂ] H_A) (TensorProduct.comm ℂ H_A H_B x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have hcomm_eq2 : ∀ x : H_A ⊗[ℂ] H_B,
      TensorProduct.comm ℂ H_A H_B (applyBob (H_A := H_A) (B0 ∘ₗ B1 + B1 ∘ₗ B0) x) =
      applyAlice (H_B := H_A) (B0 ∘ₗ B1 + B1 ∘ₗ B0) (TensorProduct.comm ℂ H_A H_B x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [applyBob_tmul, applyAlice_tmul]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hcomm1 : ‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) D0 ψ‖ =
      ‖TensorProduct.map D0 (LinearMap.id : H_A →ₗ[ℂ] H_A) (TensorProduct.comm ℂ H_A H_B ψ)‖ := by
    rw [← TensorProduct.norm_comm (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) D0 ψ),
      hcomm_eq1]
  have hcomm2 : ‖applyBob (H_A := H_A) (B0 ∘ₗ B1 + B1 ∘ₗ B0) ψ‖ =
      ‖applyAlice (H_B := H_A) (B0 ∘ₗ B1 + B1 ∘ₗ B0) (TensorProduct.comm ℂ H_A H_B ψ)‖ := by
    rw [← TensorProduct.norm_comm (applyBob (H_A := H_A) (B0 ∘ₗ B1 + B1 ∘ₗ B0) ψ), hcomm_eq2]
  rw [hcomm1, hcomm2]
  exact norm_pauliX_intertwine_VA_tensor B0 B1 (TensorProduct.comm ℂ H_A H_B ψ)

/-- Sharp Alice `A₁`-intertwining bound:
`‖(((X ⊗ I) V_A - V_A A₁) ⊗ I) ψ‖ ≤ (1 + √2) √(√2 ε)`. -/
theorem norm_pauliX_intertwine_VA_sharp {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖TensorProduct.map
        (TensorProduct.map pauliX (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ VA S.A0 S.A1 -
          VA S.A0 S.A1 ∘ₗ S.A1)
        (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi‖ ≤
      (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
  have : IsBinaryObservable S.A1 := S.A1_bin
  rw [norm_pauliX_intertwine_VA_tensor]
  have h1 := norm_alice_anticomm_le hBias
  have hcoeff : (Real.sqrt 2)⁻¹ * (2 + Real.sqrt 2) = 1 + Real.sqrt 2 := by
    field_simp
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    nlinarith
  calc
    (Real.sqrt 2)⁻¹ * ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖
      ≤ (Real.sqrt 2)⁻¹ * ((2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
        rw [← mul_assoc, hcoeff]

/-- Sharp Bob `B₁`-intertwining bound:
`‖(I ⊗ ((H' ⊗ I) V_B - V_B B₁)) ψ‖ ≤ (1 + √2) √(√2 ε)`. -/
theorem norm_hadamardPrime_intertwine_VB_sharp {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
        (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ VB S.B0 S.B1 -
          VB S.B0 S.B1 ∘ₗ S.B1) S.psi‖ ≤
      (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
  have : IsBinaryObservable S.B1 := S.B1_bin
  rw [norm_hadamardPrime_intertwine_VB_tensor]
  have h1 := norm_bob_anticomm_le hBias
  have hcoeff : (Real.sqrt 2)⁻¹ * (2 + Real.sqrt 2) = 1 + Real.sqrt 2 := by
    field_simp
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    nlinarith
  calc
    (Real.sqrt 2)⁻¹ * ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖
      ≤ (Real.sqrt 2)⁻¹ * ((2 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
        rw [← mul_assoc, hcoeff]

/-- Section 4 Alice `A₁`-intertwining bound with `c = 128√2`:
`‖(((X ⊗ I) V_A - V_A A₁) ⊗ I) ψ‖ ≤ √(c ε)` (`main.tex`, Section 4). -/
theorem norm_pauliX_intertwine_VA_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖TensorProduct.map
        (TensorProduct.map pauliX (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ VA S.A0 S.A1 -
          VA S.A0 S.A1 ∘ₗ S.A1)
        (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi‖ ≤
      Real.sqrt (cConst * ε) := by
  have : IsBinaryObservable S.A1 := S.A1_bin
  rw [norm_pauliX_intertwine_VA_tensor]
  have hsq : ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖ ^ 2 ≤ cConst * ε :=
    norm_alice_anticomm_sq_le hBias
  have hle : ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖ ≤ Real.sqrt (cConst * ε) :=
    Real.le_sqrt_of_sq_le hsq
  have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_nonneg 2]
  calc
    (Real.sqrt 2)⁻¹ * ‖applyAlice (S.A0 ∘ₗ S.A1 + S.A1 ∘ₗ S.A0) S.psi‖
      ≤ 1 * Real.sqrt (cConst * ε) :=
        mul_le_mul hinv hle (norm_nonneg _) zero_le_one
    _ = Real.sqrt (cConst * ε) := one_mul _

/-- Section 4 Bob `B₁`-intertwining bound with `c = 128√2`:
`‖(I ⊗ ((H' ⊗ I) V_B - V_B B₁)) ψ‖ ≤ √(c ε)` (`main.tex`, Section 4). -/
theorem norm_hadamardPrime_intertwine_VB_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
        (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ VB S.B0 S.B1 -
          VB S.B0 S.B1 ∘ₗ S.B1) S.psi‖ ≤
      Real.sqrt (cConst * ε) := by
  have : IsBinaryObservable S.B1 := S.B1_bin
  rw [norm_hadamardPrime_intertwine_VB_tensor]
  have hsq : ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖ ^ 2 ≤ cConst * ε :=
    norm_bob_anticomm_sq_le hBias
  have hle : ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖ ≤ Real.sqrt (cConst * ε) :=
    Real.le_sqrt_of_sq_le hsq
  have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_nonneg 2]
  calc
    (Real.sqrt 2)⁻¹ * ‖applyBob (S.B0 ∘ₗ S.B1 + S.B1 ∘ₗ S.B0) S.psi‖
      ≤ 1 * Real.sqrt (cConst * ε) :=
        mul_le_mul hinv hle (norm_nonneg _) zero_le_one
    _ = Real.sqrt (cConst * ε) := one_mul _

end RegSwapAndIntertwining

/-! ### Ideal vs. physical CHSH comparison and expectation bridge -/

section ExpectationBridge

variable {H_A H_B : Type*} [NormedAddCommGroup H_A] [NormedAddCommGroup H_B]
  [InnerProductSpace ℂ H_A] [InnerProductSpace ℂ H_B]

/-- Error parameter `δ(ε) := ε + 4 √(c ε)` from Sections 4–5 of `main.tex`. -/
noncomputable def delta (ε : ℝ) : ℝ := ε + 4 * Real.sqrt (cConst * ε)

/-- Explicit formula for `delta ε`. -/
theorem delta_eq (ε : ℝ) : delta ε = ε + 4 * Real.sqrt (cConst * ε) := by
  simp [delta]

/-- Extracted state `|Ψ⟩ := regSwap ((V_A ⊗ V_B) |ψ⟩)` in `(Qubit ⊗ Qubit) ⊗ (H_A ⊗ H_B)`. -/
noncomputable def extractedState (S : CHSHStrategy H_A H_B) :
    (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] (H_A ⊗[ℂ] H_B) :=
  regSwap (TensorProduct.map (VA S.A0 S.A1) (VB S.B0 S.B1) S.psi)

/-- Explicit formula for `extractedState S`. -/
theorem extractedState_eq (S : CHSHStrategy H_A H_B) :
    extractedState S = regSwap (TensorProduct.map (VA S.A0 S.A1) (VB S.B0 S.B1) S.psi) := by
  simp [extractedState]

/-- Physical CHSH vector `CHSH_phys := regSwap ((V_A ⊗ V_B) CHSH |ψ⟩)`. -/
noncomputable def chshPhys (S : CHSHStrategy H_A H_B) :
    (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] (H_A ⊗[ℂ] H_B) :=
  regSwap (TensorProduct.map (VA S.A0 S.A1) (VB S.B0 S.B1)
    (chshOp S.A0 S.A1 S.B0 S.B1 S.psi))

/-- Ideal CHSH vector `CHSH_ideal := (K ⊗ I) |Ψ⟩`. -/
noncomputable def chshIdeal (S : CHSHStrategy H_A H_B) :
    (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] (H_A ⊗[ℂ] H_B) :=
  TensorProduct.map canonicalK (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B))
    (extractedState S)

/-- `|Ψ⟩` is a unit vector. -/
theorem norm_extractedState (S : CHSHStrategy H_A H_B) : ‖extractedState S‖ = 1 := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  rw [extractedState, norm_regSwap]
  have h := TensorProduct.norm_map (VAIsometry S.A0 S.A1) (VBIsometry S.B0 S.B1) S.psi
  simpa [VAIsometry, VBIsometry, S.psi_norm] using h

/-- Norm comparison `‖CHSH_ideal - CHSH_phys‖ ≤ 4 √(c ε)` (`main.tex`, Section 4). -/
theorem norm_chshIdeal_sub_chshPhys_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖chshIdeal S - chshPhys S‖ ≤ 4 * Real.sqrt (cConst * ε) := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have : IsBinaryObservable pauliZ := isBinaryObservable_pauliZ
  have : IsBinaryObservable pauliX := isBinaryObservable_pauliX
  have : IsBinaryObservable hadamard := isBinaryObservable_hadamard
  have : IsBinaryObservable hadamardPrime := isBinaryObservable_hadamardPrime
  set V_A := VA S.A0 S.A1
  set V_B := VB S.B0 S.B1
  set D_A := TensorProduct.map pauliX (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ V_A - V_A ∘ₗ S.A1
  set D_B := TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ V_B - V_B ∘ₗ S.B1
  have hA0 : TensorProduct.map pauliZ (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ V_A = V_A ∘ₗ S.A0 :=
    pauliZ_intertwine_VA S.A0 S.A1
  have hB0 : TensorProduct.map hadamard (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ V_B = V_B ∘ₗ S.B0 :=
    hadamard_intertwine_VB S.B0 S.B1
  have hterm : ∀ (O_A O_B : Qubit →ₗ[ℂ] Qubit) (A : H_A →ₗ[ℂ] H_A) (B : H_B →ₗ[ℂ] H_B),
      TensorProduct.map (TensorProduct.map O_A O_B)
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (extractedState S) -
        regSwap (TensorProduct.map V_A V_B (TensorProduct.map A B S.psi)) =
      regSwap (TensorProduct.map
        (TensorProduct.map O_A (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ V_A)
        (TensorProduct.map O_B (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ V_B) S.psi -
        TensorProduct.map (V_A ∘ₗ A) (V_B ∘ₗ B) S.psi) := by
    intro O_A O_B A B
    rw [extractedState, tensorMap_regSwap, ← map_sub]
    congr 1
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp]
  have hdiff : chshIdeal S - chshPhys S =
      regSwap (
        (TensorProduct.map (V_A ∘ₗ S.A0) D_B S.psi) +
        (TensorProduct.map D_A (V_B ∘ₗ S.B0) S.psi) -
        (TensorProduct.map D_A (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi +
          TensorProduct.map (V_A ∘ₗ S.A1) D_B S.psi)) := by
    have hI : chshIdeal S =
        TensorProduct.map (TensorProduct.map pauliZ hadamard) LinearMap.id (extractedState S) +
        TensorProduct.map (TensorProduct.map pauliZ hadamardPrime) LinearMap.id
          (extractedState S) +
        TensorProduct.map (TensorProduct.map pauliX hadamard) LinearMap.id (extractedState S) -
        TensorProduct.map (TensorProduct.map pauliX hadamardPrime) LinearMap.id
          (extractedState S) := by
      simp only [chshIdeal, canonicalK_eq, chshOp_eq, tensorMap_sub_left,
        TensorProduct.map_add_left, LinearMap.sub_apply, LinearMap.add_apply]
    have hP : chshPhys S =
        regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A0 S.B0 S.psi)) +
        regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A0 S.B1 S.psi)) +
        regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A1 S.B0 S.psi)) -
        regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A1 S.B1 S.psi)) := by
      simp only [chshPhys, chshOp_eq, LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add,
        V_A, V_B]
    have hsplit : chshIdeal S - chshPhys S =
        (TensorProduct.map (TensorProduct.map pauliZ hadamard) LinearMap.id (extractedState S) -
          regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A0 S.B0 S.psi))) +
        (TensorProduct.map (TensorProduct.map pauliZ hadamardPrime) LinearMap.id
          (extractedState S) -
          regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A0 S.B1 S.psi))) +
        (TensorProduct.map (TensorProduct.map pauliX hadamard) LinearMap.id (extractedState S) -
          regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A1 S.B0 S.psi))) -
        (TensorProduct.map (TensorProduct.map pauliX hadamardPrime) LinearMap.id
          (extractedState S) -
          regSwap (TensorProduct.map V_A V_B (TensorProduct.map S.A1 S.B1 S.psi))) := by
      rw [hI, hP]
      abel
    rw [hsplit, hterm, hterm, hterm, hterm, ← map_add, ← map_add, ← map_sub]
    congr 1
    have ht00 : TensorProduct.map (TensorProduct.map pauliZ LinearMap.id ∘ₗ V_A)
          (TensorProduct.map hadamard LinearMap.id ∘ₗ V_B) S.psi -
        TensorProduct.map (V_A ∘ₗ S.A0) (V_B ∘ₗ S.B0) S.psi = 0 := by
      rw [hA0, hB0, sub_self]
    have ht01 : TensorProduct.map (TensorProduct.map pauliZ LinearMap.id ∘ₗ V_A)
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi -
        TensorProduct.map (V_A ∘ₗ S.A0) (V_B ∘ₗ S.B1) S.psi =
        TensorProduct.map (V_A ∘ₗ S.A0) D_B S.psi := by
      rw [hA0, show D_B = TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1 from
          rfl,
        tensorMap_sub_right, LinearMap.sub_apply]
    have ht10 : TensorProduct.map (TensorProduct.map pauliX LinearMap.id ∘ₗ V_A)
          (TensorProduct.map hadamard LinearMap.id ∘ₗ V_B) S.psi -
        TensorProduct.map (V_A ∘ₗ S.A1) (V_B ∘ₗ S.B0) S.psi =
        TensorProduct.map D_A (V_B ∘ₗ S.B0) S.psi := by
      rw [hB0, show D_A = TensorProduct.map pauliX LinearMap.id ∘ₗ V_A - V_A ∘ₗ S.A1 from rfl,
        tensorMap_sub_left, LinearMap.sub_apply]
    have ht11 : TensorProduct.map (TensorProduct.map pauliX LinearMap.id ∘ₗ V_A)
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi -
        TensorProduct.map (V_A ∘ₗ S.A1) (V_B ∘ₗ S.B1) S.psi =
        TensorProduct.map D_A (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi +
          TensorProduct.map (V_A ∘ₗ S.A1) D_B S.psi := by
      simp only [D_A, D_B, tensorMap_sub_left, tensorMap_sub_right, LinearMap.sub_apply]
      abel
    rw [ht00, ht01, ht10, ht11, zero_add]
  have hVA_A1_norm : ∀ x, ‖TensorProduct.map (V_A ∘ₗ S.A1) (LinearMap.id : (Qubit ⊗[ℂ] H_B) →ₗ[ℂ] _)
      x‖ = ‖x‖ := fun x ↦
    norm_tensorMap_of_isometry
      (isometry_linearMap_comp (isometry_VA S.A0 S.A1) (IsBinaryObservable.isometry S.A1))
      isometry_id x
  have hVA_A0_norm : ∀ x, ‖TensorProduct.map (V_A ∘ₗ S.A0) (LinearMap.id : (Qubit ⊗[ℂ] H_B) →ₗ[ℂ] _)
      x‖ = ‖x‖ := fun x ↦
    norm_tensorMap_of_isometry
      (isometry_linearMap_comp (isometry_VA S.A0 S.A1) (IsBinaryObservable.isometry S.A0))
      isometry_id x
  have hVB_B0_norm : ∀ x, ‖TensorProduct.map (LinearMap.id : (Qubit ⊗[ℂ] H_A) →ₗ[ℂ] _)
      (V_B ∘ₗ S.B0) x‖ = ‖x‖ := fun x ↦
    norm_tensorMap_of_isometry isometry_id
      (isometry_linearMap_comp (isometry_VB S.B0 S.B1) (IsBinaryObservable.isometry S.B0)) x
  have hHp_VB_norm : ∀ x, ‖TensorProduct.map (LinearMap.id : (Qubit ⊗[ℂ] H_A) →ₗ[ℂ] _)
      (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ V_B) x‖ = ‖x‖ :=
    fun x ↦
      have : IsBinaryObservable (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B)) :=
        IsBinaryObservable.rTensor hadamardPrime
      norm_tensorMap_of_isometry isometry_id
        (isometry_linearMap_comp (IsBinaryObservable.isometry _) (isometry_VB S.B0 S.B1)) x
  have hn1 : ‖TensorProduct.map (V_A ∘ₗ S.A0) D_B S.psi‖ ≤ Real.sqrt (cConst * ε) := by
    have hcomp : TensorProduct.map (V_A ∘ₗ S.A0) D_B S.psi =
        TensorProduct.map (V_A ∘ₗ S.A0) (LinearMap.id : (Qubit ⊗[ℂ] H_B) →ₗ[ℂ] _)
          (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) D_B S.psi) := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [hcomp, hVA_A0_norm]
    exact norm_hadamardPrime_intertwine_VB_le hBias
  have hn2 : ‖TensorProduct.map D_A (V_B ∘ₗ S.B0) S.psi‖ ≤ Real.sqrt (cConst * ε) := by
    have hcomp : TensorProduct.map D_A (V_B ∘ₗ S.B0) S.psi =
        TensorProduct.map (LinearMap.id : (Qubit ⊗[ℂ] H_A) →ₗ[ℂ] _) (V_B ∘ₗ S.B0)
          (TensorProduct.map D_A (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi) := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [hcomp, hVB_B0_norm]
    exact norm_pauliX_intertwine_VA_le hBias
  have hn3 : ‖TensorProduct.map D_A (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi‖ ≤
      Real.sqrt (cConst * ε) := by
    have hcomp : TensorProduct.map D_A (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi =
        TensorProduct.map (LinearMap.id : (Qubit ⊗[ℂ] H_A) →ₗ[ℂ] _)
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B)
          (TensorProduct.map D_A (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi) := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [hcomp, hHp_VB_norm]
    exact norm_pauliX_intertwine_VA_le hBias
  have hn4 : ‖TensorProduct.map (V_A ∘ₗ S.A1) D_B S.psi‖ ≤ Real.sqrt (cConst * ε) := by
    have hcomp : TensorProduct.map (V_A ∘ₗ S.A1) D_B S.psi =
        TensorProduct.map (V_A ∘ₗ S.A1) (LinearMap.id : (Qubit ⊗[ℂ] H_B) →ₗ[ℂ] _)
          (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) D_B S.psi) := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [hcomp, hVA_A1_norm]
    exact norm_hadamardPrime_intertwine_VB_le hBias
  rw [hdiff, norm_regSwap]
  have htri1 := norm_sub_le
    (TensorProduct.map (V_A ∘ₗ S.A0) D_B S.psi + TensorProduct.map D_A (V_B ∘ₗ S.B0) S.psi)
    (TensorProduct.map D_A (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi +
      TensorProduct.map (V_A ∘ₗ S.A1) D_B S.psi)
  have htri2 := norm_add_le
    (TensorProduct.map (V_A ∘ₗ S.A0) D_B S.psi) (TensorProduct.map D_A (V_B ∘ₗ S.B0) S.psi)
  have htri3 := norm_add_le
    (TensorProduct.map D_A (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B) S.psi)
    (TensorProduct.map (V_A ∘ₗ S.A1) D_B S.psi)
  linarith

/-- State extraction expectation bridge (`main.tex`, Sections 4 & 5):
`Re⟨Ψ | (K ⊗ I) | Ψ⟩ ≥ 2√2 - δ(ε)` where `Ψ = regSwap ((V_A ⊗ V_B) |ψ⟩)`. -/
theorem chsh_to_K_expectation {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    let V_A : H_A →ₗ[ℂ] (Qubit ⊗[ℂ] H_A) := VA (H := H_A) S.A0 S.A1
    let V_B : H_B →ₗ[ℂ] (Qubit ⊗[ℂ] H_B) := VB (H := H_B) S.B0 S.B1
    let Ψ : (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] (H_A ⊗[ℂ] H_B) :=
      regSwap (TensorProduct.map V_A V_B S.psi)
    Complex.re
        ⟪Ψ, TensorProduct.map canonicalK
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) Ψ⟫_ℂ ≥
      2 * Real.sqrt 2 - delta ε := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  change Complex.re ⟪extractedState S, chshIdeal S⟫_ℂ ≥ 2 * Real.sqrt 2 - delta ε
  have hphys : Complex.re ⟪extractedState S, chshPhys S⟫_ℂ = chshBias S := by
    rw [extractedState, chshPhys, inner_regSwap,
      inner_tensorMap_of_isometry (isometry_VA S.A0 S.A1) (isometry_VB S.B0 S.B1), chshBias_eq]
  have hcs : Complex.re ⟪extractedState S, chshPhys S - chshIdeal S⟫_ℂ ≤
      4 * Real.sqrt (cConst * ε) := by
    calc
      Complex.re ⟪extractedState S, chshPhys S - chshIdeal S⟫_ℂ
        ≤ ‖extractedState S‖ * ‖chshPhys S - chshIdeal S‖ := by
          simpa [RCLike.re_to_complex] using
            re_inner_le_norm (𝕜 := ℂ) (extractedState S) (chshPhys S - chshIdeal S)
      _ = ‖chshIdeal S - chshPhys S‖ := by
        rw [norm_extractedState, one_mul, norm_sub_rev]
      _ ≤ 4 * Real.sqrt (cConst * ε) := norm_chshIdeal_sub_chshPhys_le hBias
  rw [inner_sub_right, Complex.sub_re, hphys] at hcs
  rw [delta]
  linarith

end ExpectationBridge

end Papers.arxiv_2604_03884
