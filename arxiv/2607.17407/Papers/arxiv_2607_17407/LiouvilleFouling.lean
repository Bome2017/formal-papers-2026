module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.LiouvilleTensors

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

/-!
# Section 7 Obstruction Equations and Tensor Solutions on the Liouville Half-Plane

This module formalizes the degree 0–3 obstruction characterizations (`R_{T₃} = 0`, `R_{T₂} = 0`,
explicit `liouvilleT1`, and `R_{T₀} = 0`) on `M' = halfPlaneOpen` for Section 7
(`ReebCosy.tex`, lines 1552–1575, `arXiv:2607.17407v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti TopologicalSpace VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero
  isClosed_mextDerivₗ)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "𝔛M'" => Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯
local notation "Ω¹M'" => SmoothForm I2 halfPlaneOpen ℝ 1
local notation "𝒯M'" => ContravariantTensor I2 halfPlaneOpen

section ObstructionEquationsAndSolutions

/-! #### Degree 3 (`R_{T₃} = 0`) -/

/-- Explicit `(4, 0)`-tensor solution `T₃` on `M'` with parameter `a₃ : ℝ`
(`ReebCosy.tex`, lines 1554–1561). -/
def liouvilleT3 (a₃ : ℝ) : 𝒯M' 4 :=
  halfPlaneSymmTensor3 ((12 * a₃) • invCoordUSq) 0 ((4 * a₃) • invCoordUSq) 0
    ((12 * a₃) • invCoordUSq)

theorem liouvilleT3_def (a₃ : ℝ) :
    liouvilleT3 a₃ =
      halfPlaneSymmTensor3 ((12 * a₃) • invCoordUSq) 0 ((4 * a₃) • invCoordUSq) 0
        ((12 * a₃) • invCoordUSq) := by rfl

theorem isSymmetric_liouvilleT3 (a₃ : ℝ) : (liouvilleT3 a₃).IsSymmetric :=
  isSymmetric_halfPlaneSymmTensor3 _ _ _ _ _

private theorem hct4_card (p : Fin 4 → Bool) :
    (halfPlaneCountTrue p).1 =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) +
        (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
  rw [halfPlaneCountTrue_eq_card, Finset.card_filter, Fin.sum_univ_four]

private theorem hct3_card (p : Fin 3 → Bool) :
    (halfPlaneCountTrue p).1 =
      (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
  rw [halfPlaneCountTrue_eq_card, Finset.card_filter, Fin.sum_univ_three]

private theorem hct4_fin (b₀ b₁ b₂ b₃ : Bool) :
    halfPlaneCountTrue ![b₀, b₁, b₂, b₃] =
      ⟨(if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
        (if b₂ then 1 else 0) + (if b₃ then 1 else 0), by
          cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide⟩ :=
  Fin.ext (hct4_card ![b₀, b₁, b₂, b₃])

private theorem hct3_fin (b₀ b₁ b₂ : Bool) :
    halfPlaneCountTrue ![b₀, b₁, b₂] =
      ⟨(if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0), by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> decide⟩ :=
  Fin.ext (hct3_card ![b₀, b₁, b₂])

private theorem evalForms_symm_fin {k : ℕ}
    (c : Fin (k + 1) → C^∞⟮I2, halfPlaneOpen; ℝ⟯) (α : Fin k → Ω¹M') (b : Fin k → Bool)
    (h : α = fun j ↦ halfPlaneBasisForm (b j)) :
    evalForms (halfPlaneSymmTensor c) α = c (halfPlaneCountTrue b) := by
  rw [h, evalForms_halfPlaneSymmTensor_basis]

theorem evalForms_liouvilleT3_uuuu (a₃ : ℝ) (p : halfPlaneOpen) :
    evalForms (liouvilleT3 a₃) ![coordFormU, coordFormU, coordFormU, coordFormU] p =
      12 * a₃ / p.1 0 ^ 2 := by
  have heq := evalForms_symm_fin
    ![(12 * a₃) • invCoordUSq, 0, (4 * a₃) • invCoordUSq, 0, (12 * a₃) • invCoordUSq]
    ![coordFormU, coordFormU, coordFormU, coordFormU]
    ![false, false, false, false] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT3_def, halfPlaneSymmTensor3_def, heq, hct4_fin]
  simp [invCoordUSq_apply, div_eq_mul_inv]

theorem evalForms_liouvilleT3_uuuv (a₃ : ℝ) (p : halfPlaneOpen) :
    evalForms (liouvilleT3 a₃) ![coordFormU, coordFormU, coordFormU, coordFormV] p = 0 := by
  have heq := evalForms_symm_fin
    ![(12 * a₃) • invCoordUSq, 0, (4 * a₃) • invCoordUSq, 0, (12 * a₃) • invCoordUSq]
    ![coordFormU, coordFormU, coordFormU, coordFormV]
    ![false, false, false, true] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT3_def, halfPlaneSymmTensor3_def, heq, hct4_fin]; simp

theorem evalForms_liouvilleT3_uuvv (a₃ : ℝ) (p : halfPlaneOpen) :
    evalForms (liouvilleT3 a₃) ![coordFormU, coordFormU, coordFormV, coordFormV] p =
      4 * a₃ / p.1 0 ^ 2 := by
  have heq := evalForms_symm_fin
    ![(12 * a₃) • invCoordUSq, 0, (4 * a₃) • invCoordUSq, 0, (12 * a₃) • invCoordUSq]
    ![coordFormU, coordFormU, coordFormV, coordFormV]
    ![false, false, true, true] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT3_def, halfPlaneSymmTensor3_def, heq, hct4_fin]
  simp [invCoordUSq_apply, div_eq_mul_inv]

theorem evalForms_liouvilleT3_uvvv (a₃ : ℝ) (p : halfPlaneOpen) :
    evalForms (liouvilleT3 a₃) ![coordFormU, coordFormV, coordFormV, coordFormV] p = 0 := by
  have heq := evalForms_symm_fin
    ![(12 * a₃) • invCoordUSq, 0, (4 * a₃) • invCoordUSq, 0, (12 * a₃) • invCoordUSq]
    ![coordFormU, coordFormV, coordFormV, coordFormV]
    ![false, true, true, true] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT3_def, halfPlaneSymmTensor3_def, heq, hct4_fin]; simp

theorem evalForms_liouvilleT3_vvvv (a₃ : ℝ) (p : halfPlaneOpen) :
    evalForms (liouvilleT3 a₃) ![coordFormV, coordFormV, coordFormV, coordFormV] p =
      12 * a₃ / p.1 0 ^ 2 := by
  have heq := evalForms_symm_fin
    ![(12 * a₃) • invCoordUSq, 0, (4 * a₃) • invCoordUSq, 0, (12 * a₃) • invCoordUSq]
    ![coordFormV, coordFormV, coordFormV, coordFormV]
    ![true, true, true, true] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT3_def, halfPlaneSymmTensor3_def, heq, hct4_fin]
  simp [invCoordUSq_apply, div_eq_mul_inv]

private theorem pair01_upd {V : Type*} (ξ : Fin 4 → V) {i : Fin 2} (w : V) :
    ![Function.update ξ ⟨i.1, by omega⟩ w 0, Function.update ξ ⟨i.1, by omega⟩ w 1] =
      Function.update ![ξ 0, ξ 1] i w := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

private theorem pair23_upd {V : Type*} (ξ : Fin 4 → V) {i : Fin 2} (w : V) :
    ![Function.update ξ ⟨i.1 + 2, by omega⟩ w 2,
      Function.update ξ ⟨i.1 + 2, by omega⟩ w 3] =
      Function.update ![ξ 2, ξ 3] i w := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

private theorem cmm2_update_add {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    (M₁ M₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) ℝ)
    (ξ : Fin 4 → V) (i : Fin 4) (x y : V) :
    M₁ ![update ξ i (x + y) 0, update ξ i (x + y) 1] *
        M₂ ![update ξ i (x + y) 2, update ξ i (x + y) 3] =
      M₁ ![update ξ i x 0, update ξ i x 1] * M₂ ![update ξ i x 2, update ξ i x 3] +
        M₁ ![update ξ i y 0, update ξ i y 1] * M₂ ![update ξ i y 2, update ξ i y 3] := by
  rcases i with ⟨i, hi⟩
  rcases lt_or_ge i 2 with h2 | h2
  · let i' : Fin 2 := ⟨i, h2⟩
    have h01 : ∀ w, ![update ξ ⟨i, hi⟩ w 0, update ξ ⟨i, hi⟩ w 1] = update ![ξ 0, ξ 1] i' w :=
      fun w ↦ pair01_upd ξ (i := i') w
    have h23 : ∀ w, ![update ξ ⟨i, hi⟩ w 2, update ξ ⟨i, hi⟩ w 3] = ![ξ 2, ξ 3] := fun w ↦ by
      ext j; fin_cases j <;> simp [Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (2 : Fin 4) ≠ ⟨i, hi⟩), Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (3 : Fin 4) ≠ ⟨i, hi⟩)]
    simp only [h01, h23, M₁.map_update_add, add_mul]
  · let i' : Fin 2 := ⟨i - 2, by omega⟩
    have hidx : (⟨i'.1 + 2, by omega⟩ : Fin 4) = ⟨i, hi⟩ := Fin.ext (by dsimp [i']; omega)
    have h23 : ∀ w, ![update ξ ⟨i, hi⟩ w 2, update ξ ⟨i, hi⟩ w 3] = update ![ξ 2, ξ 3] i' w :=
      fun w ↦ by rw [← hidx]; exact pair23_upd ξ (i := i') w
    have h01 : ∀ w, ![update ξ ⟨i, hi⟩ w 0, update ξ ⟨i, hi⟩ w 1] = ![ξ 0, ξ 1] := fun w ↦ by
      ext j; fin_cases j <;> simp [Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (0 : Fin 4) ≠ ⟨i, hi⟩), Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (1 : Fin 4) ≠ ⟨i, hi⟩)]
    simp only [h01, h23, M₂.map_update_add, mul_add]

private theorem cmm2_update_smul {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    (M₁ M₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) ℝ)
    (ξ : Fin 4 → V) (i : Fin 4) (c : ℝ) (x : V) :
    M₁ ![update ξ i (c • x) 0, update ξ i (c • x) 1] *
        M₂ ![update ξ i (c • x) 2, update ξ i (c • x) 3] =
      c • (M₁ ![update ξ i x 0, update ξ i x 1] * M₂ ![update ξ i x 2, update ξ i x 3]) := by
  rcases i with ⟨i, hi⟩
  rcases lt_or_ge i 2 with h2 | h2
  · let i' : Fin 2 := ⟨i, h2⟩
    have h01 : ∀ w, ![update ξ ⟨i, hi⟩ w 0, update ξ ⟨i, hi⟩ w 1] = update ![ξ 0, ξ 1] i' w :=
      fun w ↦ pair01_upd ξ (i := i') w
    have h23 : ∀ w, ![update ξ ⟨i, hi⟩ w 2, update ξ ⟨i, hi⟩ w 3] = ![ξ 2, ξ 3] := fun w ↦ by
      ext j; fin_cases j <;> simp [Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (2 : Fin 4) ≠ ⟨i, hi⟩), Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (3 : Fin 4) ≠ ⟨i, hi⟩)]
    simp only [h01, h23, M₁.map_update_smul, smul_eq_mul]; ring
  · let i' : Fin 2 := ⟨i - 2, by omega⟩
    have hidx : (⟨i'.1 + 2, by omega⟩ : Fin 4) = ⟨i, hi⟩ := Fin.ext (by dsimp [i']; omega)
    have h23 : ∀ w, ![update ξ ⟨i, hi⟩ w 2, update ξ ⟨i, hi⟩ w 3] = update ![ξ 2, ξ 3] i' w :=
      fun w ↦ by rw [← hidx]; exact pair23_upd ξ (i := i') w
    have h01 : ∀ w, ![update ξ ⟨i, hi⟩ w 0, update ξ ⟨i, hi⟩ w 1] = ![ξ 0, ξ 1] := fun w ↦ by
      ext j; fin_cases j <;> simp [Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (0 : Fin 4) ≠ ⟨i, hi⟩), Function.update_of_ne (mt (congrArg Fin.val) (by simp; omega) :
        (1 : Fin 4) ≠ ⟨i, hi⟩)]
    simp only [h01, h23, M₂.map_update_smul, smul_eq_mul]; ring

/-- Tensor product `S ⊗ T` of two contravariant `(2, 0)`-tensor fields. -/
def tensorProd2 {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    (S T : ContravariantTensor I Q 2) : ContravariantTensor I Q 4 where
  toFun q :=
    { toMultilinearMap :=
        { toFun := fun ξ ↦ S q ![ξ 0, ξ 1] * T q ![ξ 2, ξ 3]
          map_update_add' := fun {inst} ξ i x y ↦ by
            cases Subsingleton.elim inst (instDecidableEqFin 4)
            exact cmm2_update_add (S q) (T q) ξ i x y
          map_update_smul' := fun {inst} ξ i c x ↦ by
            cases Subsingleton.elim inst (instDecidableEqFin 4)
            exact cmm2_update_smul (S q) (T q) ξ i c x }
      cont :=
        ((S q).cont.comp (continuous_pi fun i ↦ by
            fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1])).mul
          ((T q).cont.comp (continuous_pi fun i ↦ by
            fin_cases i <;> [exact continuous_apply 2; exact continuous_apply 3])) }
  contMDiff_eval α := by
    have heq : (fun q : Q ↦ S q ![degreeOneEquiv (α 0) q, degreeOneEquiv (α 1) q] *
        T q ![degreeOneEquiv (α 2) q, degreeOneEquiv (α 3) q]) =
        fun q ↦ evalForms S ![α 0, α 1] q * evalForms T ![α 2, α 3] q := funext fun q ↦ by
      rw [evalForms_apply, evalForms_apply]
      congr 1 <;> congr 1 <;> ext i <;> fin_cases i <;> rfl
    change ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun q : Q ↦ S q ![degreeOneEquiv (α 0) q, degreeOneEquiv (α 1) q] *
        T q ![degreeOneEquiv (α 2) q, degreeOneEquiv (α 3) q])
    rw [heq]; exact (evalForms S ![α 0, α 1]).contMDiff.mul (evalForms T ![α 2, α 3]).contMDiff

@[simp] theorem tensorProd2_apply {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] (S T : ContravariantTensor I Q 2) (q : Q)
    (ξ : Fin 4 → TangentSpace I q →L[ℝ] ℝ) :
    tensorProd2 S T q ξ = S q ![ξ 0, ξ 1] * T q ![ξ 2, ξ 3] := by rfl

/-- Symmetrized-square representation `T₃ = 3 a₃ (g* ⊙ g*)` of `liouvilleT3 a₃`. -/
theorem liouvilleT3_eq_smul_symmetrize_dualMetricTensor (a₃ : ℝ) :
    liouvilleT3 a₃ =
      (3 * a₃) • symmetrize (tensorProd2 (dualMetricTensor halfPlaneMetric)
        (dualMetricTensor halfPlaneMetric)) := by
  let G := symmetrize (tensorProd2 (dualMetricTensor halfPlaneMetric)
    (dualMetricTensor halfPlaneMetric))
  have hG : G.IsSymmetric := isSymmetric_symmetrize _
  rw [liouvilleT3_def, halfPlaneSymmTensor3_def,
    (halfPlaneSymmTensor_eq_iff (hG.smul (3 * a₃)) _).mpr]
  intro m; ext p
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [evalForms_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, evalForms_apply,
    symmetrize_apply]
  have hterm (σ : Equiv.Perm (Fin 4)) :
      tensorProd2 (dualMetricTensor halfPlaneMetric) (dualMetricTensor halfPlaneMetric) p
          ((fun j : Fin 4 ↦ degreeOneEquiv (halfPlaneBasisForm (decide (j.val < m.val))) p) ∘ σ) =
        (if decide ((σ 0).val < m.val) = decide ((σ 1).val < m.val) ∧
            decide ((σ 2).val < m.val) = decide ((σ 3).val < m.val) then
          (2 / p.1 0) ^ 2 else 0) := by
    rw [tensorProd2_apply]
    have hdu (α β : Ω¹M') :
        dualMetricTensor halfPlaneMetric p ![degreeOneEquiv α p, degreeOneEquiv β p] =
          evalForms (dualMetricTensor halfPlaneMetric) ![α, β] p := by
      rw [evalForms_apply]; congr 1; exact funext fun i ↦ by fin_cases i <;> rfl
    have hdual (a b : Bool) :
        dualMetricTensor halfPlaneMetric p
            ![degreeOneEquiv (halfPlaneBasisForm a) p, degreeOneEquiv (halfPlaneBasisForm b) p] =
          if a = b then 2 / p.1 0 else 0 := by
      rw [hdu]; cases a <;> cases b
      · rw [halfPlaneBasisForm_false, evalForms_dualMetricTensor_uu]; rfl
      · rw [halfPlaneBasisForm_false, halfPlaneBasisForm_true, evalForms_dualMetricTensor_uv]; rfl
      · rw [halfPlaneBasisForm_true, halfPlaneBasisForm_false, evalForms_dualMetricTensor_vu]; rfl
      · rw [halfPlaneBasisForm_true, evalForms_dualMetricTensor_vv]; rfl
    have hs1 := hdual (decide ((σ 0).val < m.val)) (decide ((σ 1).val < m.val))
    have hs2 := hdual (decide ((σ 2).val < m.val)) (decide ((σ 3).val < m.val))
    change dualMetricTensor halfPlaneMetric p
        ![degreeOneEquiv (halfPlaneBasisForm (decide ((σ 0).val < m.val))) p,
          degreeOneEquiv (halfPlaneBasisForm (decide ((σ 1).val < m.val))) p] *
      dualMetricTensor halfPlaneMetric p
        ![degreeOneEquiv (halfPlaneBasisForm (decide ((σ 2).val < m.val))) p,
          degreeOneEquiv (halfPlaneBasisForm (decide ((σ 3).val < m.val))) p] = _
    rw [hs1, hs2]
    by_cases h1 : decide ((σ 0).val < m.val) = decide ((σ 1).val < m.val) <;>
      by_cases h2 : decide ((σ 2).val < m.val) = decide ((σ 3).val < m.val) <;>
      simp [h1, h2]; ring
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  fin_cases m <;> dsimp only
  · have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        decide ((σ 0).val < 0) = decide ((σ 1).val < 0) ∧
          decide ((σ 2).val < 0) = decide ((σ 3).val < 0)).card =
        24 := by decide
    rw [hcard]; simp [Nat.factorial]; field_simp [hp]; ring
  · have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        decide ((σ 0).val < 1) = decide ((σ 1).val < 1) ∧
          decide ((σ 2).val < 1) = decide ((σ 3).val < 1)).card =
        0 := by decide
    rw [hcard]; simp
  · have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        decide ((σ 0).val < 2) = decide ((σ 1).val < 2) ∧
          decide ((σ 2).val < 2) = decide ((σ 3).val < 2)).card =
        8 := by decide
    rw [hcard]; simp [Nat.factorial]; field_simp [hp]; ring
  · have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        decide ((σ 0).val < 3) = decide ((σ 1).val < 3) ∧
          decide ((σ 2).val < 3) = decide ((σ 3).val < 3)).card =
        0 := by decide
    rw [hcard]; simp
  · have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        decide ((σ 0).val < 4) = decide ((σ 1).val < 4) ∧
          decide ((σ 2).val < 4) = decide ((σ 3).val < 4)).card =
        24 := by decide
    rw [hcard]; simp [Nat.factorial]; field_simp [hp]; ring

private theorem covDeriv_liouvilleT3_zero (a₃ : ℝ) :
    covDerivTensor halfPlaneMetric coordVecU (liouvilleT3 a₃) = 0 ∧
      covDerivTensor halfPlaneMetric coordVecV (liouvilleT3 a₃) = 0 := by
  let c : Fin 5 → C^∞⟮I2, halfPlaneOpen; ℝ⟯ :=
    ![(12 * a₃) • invCoordUSq, 0, (4 * a₃) • invCoordUSq, 0, (12 * a₃) • invCoordUSq]
  have hcU (n : ℕ) (p : halfPlaneOpen) :
      partialU (halfPlaneCGet c n) p + (4 / (2 * p.1 0)) * halfPlaneCGet c n p = 0 := by
    have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
    rcases lt_or_ge n 5 with hn | hn
    · rw [halfPlaneCGet_lt c hn]
      interval_cases n
      · rw [show c ⟨0, by omega⟩ = (12 * a₃) • invCoordUSq from rfl,
          partialU_smul_map, partialU_invCoordUSq]
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, invCoordUSq_apply, smul_eq_mul]
        field_simp [hp]; ring
      · rw [show c ⟨1, by omega⟩ = 0 from rfl, partialU_zero_map p,
          ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, add_zero]
      · rw [show c ⟨2, by omega⟩ = (4 * a₃) • invCoordUSq from rfl,
          partialU_smul_map, partialU_invCoordUSq]
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, invCoordUSq_apply, smul_eq_mul]
        field_simp [hp]; ring
      · rw [show c ⟨3, by omega⟩ = 0 from rfl, partialU_zero_map p,
          ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, add_zero]
      · rw [show c ⟨4, by omega⟩ = (12 * a₃) • invCoordUSq from rfl,
          partialU_smul_map, partialU_invCoordUSq]
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, invCoordUSq_apply, smul_eq_mul]
        field_simp [hp]; ring
    · rw [halfPlaneCGet_ge c hn, partialU_zero_map p, ContMDiffMap.coe_zero, Pi.zero_apply,
        mul_zero, add_zero]
  have hcV (n : ℕ) (p : halfPlaneOpen) : partialV (halfPlaneCGet c n) p = 0 := by
    rcases lt_or_ge n 5 with hn | hn
    · rw [halfPlaneCGet_lt c hn]
      interval_cases n
      · rw [show c ⟨0, by omega⟩ = (12 * a₃) • invCoordUSq from rfl,
          partialV_smul_map, partialV_invCoordUSq, mul_zero]
      · rw [show c ⟨1, by omega⟩ = 0 from rfl, partialV_zero_map p]
      · rw [show c ⟨2, by omega⟩ = (4 * a₃) • invCoordUSq from rfl,
          partialV_smul_map, partialV_invCoordUSq, mul_zero]
      · rw [show c ⟨3, by omega⟩ = 0 from rfl, partialV_zero_map p]
      · rw [show c ⟨4, by omega⟩ = (12 * a₃) • invCoordUSq from rfl,
          partialV_smul_map, partialV_invCoordUSq, mul_zero]
    · rw [halfPlaneCGet_ge c hn, partialV_zero_map p]
  rw [liouvilleT3_def, halfPlaneSymmTensor3_def]
  constructor <;> refine evalForms_eq_of_eq_on_halfPlaneBasis fun b ↦ ?_ <;> ext p
  · simp only [evalForms_covDeriv_U_symm, Nat.cast_ofNat, evalForms_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    exact hcU (halfPlaneCountTrue b).1 p
  · rw [evalForms_covDeriv_V_symm, hcV, zero_sub, evalForms_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
    have hm : (halfPlaneCountTrue b).1 < 5 := (halfPlaneCountTrue b).isLt
    generalize hmv : (halfPlaneCountTrue b).1 = m at hm ⊢
    interval_cases m
    · rw [halfPlaneCGet_lt _ (by omega)]; dsimp [c]; simp
    · rw [halfPlaneCGet_lt _ (by omega), halfPlaneCGet_lt _ (by omega)]; dsimp [c]
      simp only [invCoordUSq_apply]; field_simp [hp]; ring
    · rw [halfPlaneCGet_lt _ (by omega), halfPlaneCGet_lt _ (by omega)]; dsimp [c]; simp
    · rw [halfPlaneCGet_lt _ (by omega), halfPlaneCGet_lt _ (by omega)]; dsimp [c]
      simp only [invCoordUSq_apply]; field_simp [hp]; ring
    · rw [halfPlaneCGet_ge _ (by omega), halfPlaneCGet_lt _ (by omega)]; dsimp [c]; simp

private theorem eq_zero_of_partialV_ode_two
    {f g : C^∞⟮I2, halfPlaneOpen; ℝ⟯} {w : halfPlaneOpen → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hw_v : ∀ y : halfPlaneOpen,
      w y = w (halfPlanePt (y.1 0) 0 ((mem_halfPlaneOpen_iff y.1).mp y.2)))
    (hw_ne : ∀ y : halfPlaneOpen, w y ≠ 0)
    (hf_eq : ∀ y : halfPlaneOpen, w y * f y = f (halfPlanePt 1 (y.1 1) one_pos))
    (hg_eq : ∀ y : halfPlaneOpen, w y * g y = g (halfPlanePt 1 (y.1 1) one_pos))
    (hg_v : ∀ y : halfPlaneOpen, partialV g y = (c / y.1 0) * f y) :
    f = 0 := by
  ext p
  have hdiff_g : MDifferentiable I2 𝓘(ℝ, ℝ) g := g.contMDiff.mdifferentiable (by simp)
  have hslice := partialV_slice_one hdiff_g hw_v hg_eq (halfPlanePt 2 (p.1 1) (by norm_num))
  simp only [halfPlanePt_one] at hslice
  rw [hg_v (halfPlanePt 2 (p.1 1) (by norm_num)), hg_v (halfPlanePt 1 (p.1 1) one_pos)] at hslice
  simp only [halfPlanePt_zero] at hslice
  have hf2 := hf_eq (halfPlanePt 2 (p.1 1) (by norm_num))
  simp only [halfPlanePt_one] at hf2
  have h2 : (c / 2) * f (halfPlanePt 1 (p.1 1) one_pos) =
      c * f (halfPlanePt 1 (p.1 1) one_pos) := by
    calc (c / 2) * f (halfPlanePt 1 (p.1 1) one_pos)
        = (c / 2) * (w (halfPlanePt 2 (p.1 1) (by norm_num)) *
            f (halfPlanePt 2 (p.1 1) (by norm_num))) := by rw [hf2]
      _ = w (halfPlanePt 2 (p.1 1) (by norm_num)) *
            ((c / 2) * f (halfPlanePt 2 (p.1 1) (by norm_num))) := by ring
      _ = c / 1 * f (halfPlanePt 1 (p.1 1) one_pos) := hslice
      _ = c * f (halfPlanePt 1 (p.1 1) one_pos) := by ring
  have hf1 : f (halfPlanePt 1 (p.1 1) one_pos) = 0 :=
    (mul_eq_zero.mp (by linarith : (c / 2) * f (halfPlanePt 1 (p.1 1) one_pos) = 0)).resolve_left
      (div_ne_zero hc two_ne_zero)
  have hp_eq := hf_eq p; rw [hf1] at hp_eq
  exact (mul_eq_zero.mp hp_eq).resolve_left (hw_ne p)

/-- Characterization of `R_{T₃} = 0` on `M'` (`ReebCosy.tex`, lines 1552–1561). -/
theorem foulingObstruction_halfPlaneSymmTensor3_eq_zero_iff
    (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    foulingObstruction halfPlaneMetric (halfPlaneSymmTensor3 A₃ B₃ C₃ D₃ F₃) = 0 ↔
      ∃ a₃ : ℝ, (∀ p : halfPlaneOpen, A₃ p = 12 * a₃ / p.1 0 ^ 2) ∧ B₃ = 0 ∧
        (∀ p : halfPlaneOpen, C₃ p = 4 * a₃ / p.1 0 ^ 2) ∧ D₃ = 0 ∧
        (∀ p : halfPlaneOpen, F₃ p = 12 * a₃ / p.1 0 ^ 2) := by
  rw [halfPlaneSymmTensor3_def]
  let c : Fin 5 → C^∞⟮I2, halfPlaneOpen; ℝ⟯ := ![A₃, B₃, C₃, D₃, F₃]
  have hdiff (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) : MDifferentiable I2 𝓘(ℝ, ℝ) f :=
    f.contMDiff.mdifferentiable (by simp)
  refine ⟨fun hR ↦ ?_, fun ⟨a₃, hA, hB, hC, hD, hF⟩ ↦ ?_⟩
  · have hcomp (b : Fin 5 → Bool) (p : halfPlaneOpen) :
        ((∑ i : Fin 4,
          if b i.succ then
            let idx := (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1
            partialV (halfPlaneCGet c idx) p -
              (((4 - idx : ℕ) : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx + 1) p) +
              (idx : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx - 1) p
          else
            let idx := (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1
            partialU (halfPlaneCGet c idx) p + ((4 : ℝ) / (2 * p.1 0)) * halfPlaneCGet c idx p) -
          (if b 0 then
            let idx := (halfPlaneCountTrue (Fin.tail b)).1
            partialV (halfPlaneCGet c idx) p -
              (((4 - idx : ℕ) : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx + 1) p) +
              (idx : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx - 1) p
          else
            let idx := (halfPlaneCountTrue (Fin.tail b)).1
            partialU (halfPlaneCGet c idx) p +
              ((4 : ℝ) / (2 * p.1 0)) * halfPlaneCGet c idx p)) = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h0 := congrArg (fun S : 𝒯M' 5 ↦ evalForms S (fun j ↦ halfPlaneBasisForm (b j)) p) hR
      rw [evalForms_R_symm, evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero two_ne_zero hp)
    have ex (b : Fin 5 → Bool) (p : halfPlaneOpen) := hcomp b p
    have e1 (p : halfPlaneOpen) : partialU A₃ p + (2 / p.1 0) * A₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![false, false, false, false, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e2 (p : halfPlaneOpen) : 2 * partialU B₃ p + (2 / p.1 0) * B₃ p + partialV A₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![false, true, false, false, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e3 (p : halfPlaneOpen) :
        partialU C₃ p + 2 * partialV B₃ p + (1 / p.1 0) * A₃ p - (1 / p.1 0) * C₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![false, true, true, false, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e4 (p : halfPlaneOpen) :
        partialV C₃ p - (1 / p.1 0) * D₃ p + (1 / p.1 0) * B₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![false, true, true, true, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e5 (p : halfPlaneOpen) :
        -partialU F₃ p + 4 * partialV D₃ p - (4 / p.1 0) * F₃ p + (6 / p.1 0) * C₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![false, true, true, true, true] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e7 (p : halfPlaneOpen) :
        partialU F₃ p + 2 * partialV D₃ p + (1 / p.1 0) * F₃ p + (3 / p.1 0) * C₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![true, true, true, true, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e8 (p : halfPlaneOpen) :
        2 * partialU D₃ p + partialV C₃ p + (3 / p.1 0) * D₃ p + (1 / p.1 0) * B₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![true, true, true, false, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e9 (p : halfPlaneOpen) : partialU C₃ p + (2 / p.1 0) * C₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![true, true, false, false, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e10 (p : halfPlaneOpen) :
        4 * partialU B₃ p - partialV A₃ p + (10 / p.1 0) * B₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := ex ![true, false, false, false, false] p
      simp [Fin.sum_univ_four, hct4_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have hA_ode := eq_div_u_sq_of_partialU_add_two_div_u (hdiff A₃) e1
    have hC_ode := eq_div_u_sq_of_partialU_add_two_div_u (hdiff C₃) e9
    have hB_ode_eq (p : halfPlaneOpen) : partialU B₃ p + (2 / p.1 0) * B₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h2 := e2 p; have h10 := e10 p
      field_simp [hp] at h2 h10 ⊢; linarith
    have hB_ode := eq_div_u_sq_of_partialU_add_two_div_u (hdiff B₃) hB_ode_eq
    have hF_ode_eq (p : halfPlaneOpen) : partialU F₃ p + (2 / p.1 0) * F₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h5 := e5 p; have h7 := e7 p
      field_simp [hp] at h5 h7 ⊢; linarith
    have hw_ne (y : halfPlaneOpen) : y.1 0 ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((mem_halfPlaneOpen_iff y.1).mp y.2).ne'
    have hmul_ode {f : C^∞⟮I2, halfPlaneOpen; ℝ⟯}
        (hode : ∀ y : halfPlaneOpen, f y = f (halfPlanePt 1 (y.1 1) one_pos) / y.1 0 ^ 2)
        (y : halfPlaneOpen) : y.1 0 ^ 2 * f y = f (halfPlanePt 1 (y.1 1) one_pos) := by
      have hy : y.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff y.1).mp y.2).ne'
      rw [hode y]; field_simp [hy]
    have hB_zero : B₃ = 0 :=
      eq_zero_of_partialV_ode_two (f := B₃) (g := A₃) (w := fun y ↦ y.1 0 ^ 2) two_ne_zero
        (fun _ ↦ by simp) hw_ne (hmul_ode hB_ode) (hmul_ode hA_ode) fun y ↦ by
          have hp : y.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff y.1).mp y.2).ne'
          have h2 := e2 y; have hB := hB_ode_eq y
          field_simp [hp] at h2 hB ⊢; linarith
    have hB_pt (p : halfPlaneOpen) : B₃ p = 0 := by rw [hB_zero]; rfl
    have hD_ode_eq (p : halfPlaneOpen) : partialU D₃ p + (2 / p.1 0) * D₃ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h4 := e4 p; have h8 := e8 p; rw [hB_pt p] at h4 h8
      field_simp [hp] at h4 h8 ⊢; linarith
    have hD_ode := eq_div_u_sq_of_partialU_add_two_div_u (hdiff D₃) hD_ode_eq
    have hD_zero : D₃ = 0 :=
      eq_zero_of_partialV_ode_two (f := D₃) (g := C₃) (w := fun y ↦ y.1 0 ^ 2) one_ne_zero
        (fun _ ↦ by simp) hw_ne (hmul_ode hD_ode) (hmul_ode hC_ode) fun y ↦ by
          have hp : y.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff y.1).mp y.2).ne'
          have h4 := e4 y; rw [hB_pt y] at h4
          field_simp [hp] at h4 ⊢; linarith
    have hD_pt (p : halfPlaneOpen) : D₃ p = 0 := by rw [hD_zero]; rfl
    have hB_v (p : halfPlaneOpen) : partialV B₃ p = 0 := by
      rw [partialV_eq, show (B₃ : halfPlaneOpen → ℝ) = fun _ ↦ 0 from funext hB_pt, ← partialV_eq]
      exact partialV_const 0 p
    have hD_v (p : halfPlaneOpen) : partialV D₃ p = 0 := by
      rw [partialV_eq, show (D₃ : halfPlaneOpen → ℝ) = fun _ ↦ 0 from funext hD_pt, ← partialV_eq]
      exact partialV_const 0 p
    have hC_v (p : halfPlaneOpen) : partialV C₃ p = 0 := by
      have h4 := e4 p; rw [hB_pt, hD_pt] at h4; simpa using h4
    let a₃ : ℝ := C₃ (halfPlanePt 1 0 one_pos) / 4
    have hC_const (p : halfPlaneOpen) : C₃ p = 4 * a₃ / p.1 0 ^ 2 := by
      have hv := eq_of_partialV_eq_zero (hdiff C₃) hC_v
        (p₁ := halfPlanePt 1 (p.1 1) one_pos) (p₂ := halfPlanePt 1 0 one_pos)
        (by simp only [halfPlanePt_zero])
      rw [hC_ode p, hv]; dsimp [a₃]; ring
    have hA_eq_3C (p : halfPlaneOpen) : A₃ p = 3 * C₃ p := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h3 := e3 p; have h9 := e9 p; rw [hB_v p] at h3
      field_simp [hp] at h3 h9 ⊢; linarith
    have hF_eq_3C (p : halfPlaneOpen) : F₃ p = 3 * C₃ p := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h7 := e7 p; have hF := hF_ode_eq p; rw [hD_v p] at h7
      field_simp [hp] at h7 hF ⊢; linarith
    refine ⟨a₃, fun p ↦ ?_, hB_zero, hC_const, hD_zero, fun p ↦ ?_⟩
    · rw [hA_eq_3C p, hC_const p]; ring
    · rw [hF_eq_3C p, hC_const p]; ring
  · have hT_eq : halfPlaneSymmTensor c = liouvilleT3 a₃ := by
      rw [liouvilleT3_def, halfPlaneSymmTensor3_def]; congr 1; funext m; fin_cases m
      · ext p; simp [c, hA p, div_eq_mul_inv, mul_comm]
      · exact hB
      · ext p; simp [c, hC p, div_eq_mul_inv, mul_comm]
      · exact hD
      · ext p; simp [c, hF p, div_eq_mul_inv, mul_comm]
    rw [hT_eq]
    refine evalForms_eq_of_eq_on_halfPlaneBasis fun b ↦ ?_; ext p
    rw [evalForms_foulingObstruction_halfPlaneBasis, evalForms_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    have hcovU := (covDeriv_liouvilleT3_zero a₃).1
    have hcovV := (covDeriv_liouvilleT3_zero a₃).2
    have hterm (b₀ : Bool) (β : Fin 4 → Bool) :
        evalForms (covDerivTensor halfPlaneMetric
            (if b₀ then coordVecV else coordVecU) (liouvilleT3 a₃))
          (fun j ↦ halfPlaneBasisForm (β j)) p = 0 := by
      cases b₀ <;> simp [hcovU, hcovV]
    simp_rw [hterm]; simp

/-- Canonical basis characterization of `R_{T₃} = 0` for any symmetric `(4, 0)`-tensor on `M'`. -/
theorem foulingObstruction_four_eq_zero_iff {T₃ : 𝒯M' 4} (hT₃ : T₃.IsSymmetric) :
    foulingObstruction halfPlaneMetric T₃ = 0 ↔ ∃ a₃ : ℝ, T₃ = liouvilleT3 a₃ := by
  obtain ⟨⟨A₃, B₃, C₃, D₃, F₃⟩, hT_eq, _⟩ := exists_unique_halfPlaneSymmTensor3 hT₃
  dsimp only at hT_eq
  rw [hT_eq, foulingObstruction_halfPlaneSymmTensor3_eq_zero_iff]
  refine ⟨fun ⟨a₃, hA, hB, hC, hD, hF⟩ ↦ ⟨a₃, ?_⟩, fun ⟨a₃, heq⟩ ↦ ?_⟩
  · rw [halfPlaneSymmTensor3_def, liouvilleT3_def, halfPlaneSymmTensor3_def]
    congr 1; funext m; fin_cases m
    · ext q; simp [hA q, div_eq_mul_inv, mul_comm]
    · exact hB
    · ext q; simp [hC q, div_eq_mul_inv, mul_comm]
    · exact hD
    · ext q; simp [hF q, div_eq_mul_inv, mul_comm]
  · have hcomp (b : Fin 4 → Bool) (p : halfPlaneOpen) := by
      have h := congrArg (fun T : 𝒯M' 4 ↦ evalForms T (fun j ↦ halfPlaneBasisForm (b j)) p) heq
      rw [halfPlaneSymmTensor3_def, evalForms_halfPlaneSymmTensor_basis, liouvilleT3_def,
        halfPlaneSymmTensor3_def, evalForms_halfPlaneSymmTensor_basis] at h
      exact h
    refine ⟨a₃, fun p ↦ ?_, ?_, fun p ↦ ?_, ?_, fun p ↦ ?_⟩
    · have h := hcomp ![false, false, false, false] p
      rw [hct4_fin] at h; simpa [div_eq_mul_inv, mul_comm] using h
    · ext p; have h := hcomp ![false, false, false, true] p
      rw [hct4_fin] at h; simpa using h
    · have h := hcomp ![false, false, true, true] p
      rw [hct4_fin] at h; simpa [div_eq_mul_inv, mul_comm] using h
    · ext p; have h := hcomp ![false, true, true, true] p
      rw [hct4_fin] at h; simpa using h
    · have h := hcomp ![true, true, true, true] p
      rw [hct4_fin] at h; simpa [div_eq_mul_inv, mul_comm] using h

/-! #### Degree 2 (`R_{T₂} = 0 ↔ T₂ = 0`) -/

/-- Characterization of `R_{T₂} = 0` on `M'` (`ReebCosy.tex`, line 1562):
`R_{T₂} = 0` iff `T₂ = 0`. -/
theorem foulingObstruction_halfPlaneSymmTensor2_eq_zero_iff
    (A₂ B₂ C₂ D₂ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    foulingObstruction halfPlaneMetric (halfPlaneSymmTensor2 A₂ B₂ C₂ D₂) = 0 ↔
      A₂ = 0 ∧ B₂ = 0 ∧ C₂ = 0 ∧ D₂ = 0 := by
  rw [halfPlaneSymmTensor2_def]
  let c : Fin 4 → C^∞⟮I2, halfPlaneOpen; ℝ⟯ := ![A₂, B₂, C₂, D₂]
  have hdiff (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) : MDifferentiable I2 𝓘(ℝ, ℝ) f :=
    f.contMDiff.mdifferentiable (by simp)
  refine ⟨fun hR ↦ ?_, ?_⟩
  · have hcomp (b : Fin 4 → Bool) (p : halfPlaneOpen) :
        ((∑ i : Fin 3,
          if b i.succ then
            let idx := (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1
            partialV (halfPlaneCGet c idx) p -
              (((3 - idx : ℕ) : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx + 1) p) +
              (idx : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx - 1) p
          else
            let idx := (halfPlaneCountTrue (Function.update (Fin.tail b) i (b 0))).1
            partialU (halfPlaneCGet c idx) p + ((3 : ℝ) / (2 * p.1 0)) * halfPlaneCGet c idx p) -
          (if b 0 then
            let idx := (halfPlaneCountTrue (Fin.tail b)).1
            partialV (halfPlaneCGet c idx) p -
              (((3 - idx : ℕ) : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx + 1) p) +
              (idx : ℝ) * (2 * p.1 0)⁻¹ * halfPlaneCGet c (idx - 1) p
          else
            let idx := (halfPlaneCountTrue (Fin.tail b)).1
            partialU (halfPlaneCGet c idx) p +
              ((3 : ℝ) / (2 * p.1 0)) * halfPlaneCGet c idx p)) = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h0 := congrArg (fun S : 𝒯M' 4 ↦ evalForms S (fun j ↦ halfPlaneBasisForm (b j)) p) hR
      rw [evalForms_R_symm, evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left (div_ne_zero two_ne_zero hp)
    have e1 (p : halfPlaneOpen) : partialU A₂ p + (3 / (2 * p.1 0)) * A₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![false, false, false, false] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e2 (p : halfPlaneOpen) : partialU B₂ p + partialV A₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![false, false, false, true] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h
      have hlin : (2 * p.1 0) * (partialU B₂ p + partialV A₂ p) = 0 := by linarith
      exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero two_ne_zero hp)
    have e3 (p : halfPlaneOpen) : 3 * partialU B₂ p - partialV A₂ p + (6 / p.1 0) * B₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![true, false, false, false] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e4 (p : halfPlaneOpen) :
        2 * partialV B₂ p + (1 / p.1 0) * A₂ p - (2 / p.1 0) * C₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![false, false, true, true] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e5 (p : halfPlaneOpen) : partialU C₂ p + (3 / (2 * p.1 0)) * C₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![true, true, false, false] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e6 (p : halfPlaneOpen) :
        3 * partialV C₂ p - partialU D₂ p + (3 / p.1 0) * B₂ p - (3 / p.1 0) * D₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![false, true, true, true] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e7 (p : halfPlaneOpen) :
        partialV C₂ p + partialU D₂ p + (1 / p.1 0) * B₂ p + (1 / p.1 0) * D₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![true, true, true, false] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have e8 (p : halfPlaneOpen) : partialV D₂ p + (3 / (2 * p.1 0)) * C₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h := hcomp ![true, true, true, true] p
      simp [Fin.sum_univ_three, hct3_card, c] at h
      field_simp [hp] at h ⊢; linarith
    have hA_ode := eq_div_u_sqrt_u_of_partialU_add_three_halves_div_u (hdiff A₂) e1
    have hC_ode := eq_div_u_sqrt_u_of_partialU_add_three_halves_div_u (hdiff C₂) e5
    have hB_ode_eq (p : halfPlaneOpen) : partialU B₂ p + (3 / (2 * p.1 0)) * B₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h2 := congrArg (· * p.1 0) (e2 p); rw [zero_mul] at h2
      have h3 := e3 p; field_simp [hp] at h3 ⊢; linarith
    have hB_ode := eq_div_u_sqrt_u_of_partialU_add_three_halves_div_u (hdiff B₂) hB_ode_eq
    have hw_ne (y : halfPlaneOpen) : y.1 0 * Real.sqrt (y.1 0) ≠ 0 :=
      let hy := (mem_halfPlaneOpen_iff y.1).mp y.2
      mul_ne_zero hy.ne' (Real.sqrt_ne_zero'.mpr hy)
    have hmul_ode {f : C^∞⟮I2, halfPlaneOpen; ℝ⟯}
        (hode : ∀ y : halfPlaneOpen,
          f y = f (halfPlanePt 1 (y.1 1) one_pos) / (y.1 0 * Real.sqrt (y.1 0)))
        (y : halfPlaneOpen) :
        y.1 0 * Real.sqrt (y.1 0) * f y = f (halfPlanePt 1 (y.1 1) one_pos) := by
      have hy := (mem_halfPlaneOpen_iff y.1).mp y.2
      rw [hode y]; field_simp [hy.ne', (Real.sqrt_ne_zero'.mpr hy)]
    have hB_zero : B₂ = 0 :=
      eq_zero_of_partialV_ode_two (f := B₂) (g := A₂)
        (w := fun y ↦ y.1 0 * Real.sqrt (y.1 0)) (c := 3 / 2) (by norm_num)
        (fun _ ↦ by simp) hw_ne (hmul_ode hB_ode) (hmul_ode hA_ode) fun y ↦ by
          have hp : y.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff y.1).mp y.2).ne'
          have h2 := congrArg (· * (2 * y.1 0)) (e2 y); rw [zero_mul] at h2
          have hB := hB_ode_eq y; field_simp [hp] at hB ⊢; linarith
    have hB_pt (p : halfPlaneOpen) : B₂ p = 0 := by rw [hB_zero]; rfl
    have hD_ode_eq (p : halfPlaneOpen) : partialU D₂ p + (3 / (2 * p.1 0)) * D₂ p = 0 := by
      have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have h6 := e6 p; have h7 := e7 p; rw [hB_pt p] at h6 h7
      field_simp [hp] at h6 h7 ⊢; linarith
    have hD_ode := eq_div_u_sqrt_u_of_partialU_add_three_halves_div_u (hdiff D₂) hD_ode_eq
    have hD_zero : D₂ = 0 :=
      eq_zero_of_partialV_ode_two (f := D₂) (g := C₂)
        (w := fun y ↦ y.1 0 * Real.sqrt (y.1 0)) (c := 1 / 2) (by norm_num)
        (fun _ ↦ by simp) hw_ne (hmul_ode hD_ode) (hmul_ode hC_ode) fun y ↦ by
          have hp : y.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff y.1).mp y.2).ne'
          have h7 := e7 y; have hD := hD_ode_eq y; rw [hB_pt y] at h7
          field_simp [hp] at h7 hD ⊢; linarith
    have hD_pt (p : halfPlaneOpen) : D₂ p = 0 := by rw [hD_zero]; rfl
    have hC_zero : C₂ = 0 := by
      ext p; have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have hvD : partialV D₂ p = 0 := by
        rw [partialV_eq, show (D₂ : halfPlaneOpen → ℝ) = fun _ ↦ 0 from funext hD_pt,
          ← partialV_eq]
        exact partialV_const 0 p
      have h8' := e8 p; rw [hvD, zero_add] at h8'
      exact (mul_eq_zero.mp h8').resolve_left
        (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hp))
    have hC_pt (p : halfPlaneOpen) : C₂ p = 0 := by rw [hC_zero]; rfl
    have hA_zero : A₂ = 0 := by
      ext p; have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
      have hvB : partialV B₂ p = 0 := by
        rw [partialV_eq, show (B₂ : halfPlaneOpen → ℝ) = fun _ ↦ 0 from funext hB_pt,
          ← partialV_eq]
        exact partialV_const 0 p
      have h4' := e4 p; rw [hvB, hC_pt p] at h4'
      exact (mul_eq_zero.mp (by linarith : (1 / p.1 0) * A₂ p = 0)).resolve_left
        (one_div_ne_zero hp)
    exact ⟨hA_zero, hB_zero, hC_zero, hD_zero⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have hc0 : halfPlaneSymmTensor c = 0 := evalForms_eq_of_eq_on_halfPlaneBasis fun b ↦ by
      rw [evalForms_halfPlaneSymmTensor_basis, evalForms_zero]
      ext p; simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
      have h4 : ∀ m : Fin 4, (![(0 : C^∞⟮I2, halfPlaneOpen; ℝ⟯), 0, 0, 0] m) p = 0 :=
        fun m ↦ by fin_cases m <;> rfl
      exact h4 _
    rw [hc0, ext_evalForms]; intro γ; ext p
    rw [evalForms_foulingObstruction, evalForms_zero]; simp

/-- Basis-free characterization of `R_{T₂} = 0` on `M'`: any symmetric `(3, 0)`-tensor with
`R_{T₂} = 0` vanishes (`ReebCosy.tex`, line 1562). -/
theorem foulingObstruction_three_eq_zero_iff {T₂ : 𝒯M' 3} (hT₂ : T₂.IsSymmetric) :
    foulingObstruction halfPlaneMetric T₂ = 0 ↔ T₂ = 0 := by
  obtain ⟨⟨A₂, B₂, C₂, D₂⟩, hT_eq, _⟩ := exists_unique_halfPlaneSymmTensor2 hT₂
  dsimp only at hT_eq
  rw [hT_eq, foulingObstruction_halfPlaneSymmTensor2_eq_zero_iff]
  refine ⟨fun ⟨hA, hB, hC, hD⟩ ↦ evalForms_eq_of_eq_on_halfPlaneBasis fun b ↦ ?_, fun h0 ↦ ?_⟩
  · rw [halfPlaneSymmTensor2_def, hA, hB, hC, hD, evalForms_halfPlaneSymmTensor_basis,
      evalForms_zero]
    ext p; simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
    have h4 : ∀ m : Fin 4, (![(0 : C^∞⟮I2, halfPlaneOpen; ℝ⟯), 0, 0, 0] m) p = 0 :=
      fun m ↦ by fin_cases m <;> rfl
    exact h4 _
  · have hz : halfPlaneSymmTensor2 A₂ B₂ C₂ D₂ = 0 := h0
    have hev (b : Fin 3 → Bool) (p : halfPlaneOpen) :
        evalForms (halfPlaneSymmTensor2 A₂ B₂ C₂ D₂)
          (fun j ↦ halfPlaneBasisForm (b j)) p = 0 := by rw [hz, evalForms_zero]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p
    · have h := hev ![false, false, false] p
      rw [halfPlaneSymmTensor2_def, evalForms_halfPlaneSymmTensor_basis, hct3_fin] at h
      simpa using h
    · have h := hev ![false, false, true] p
      rw [halfPlaneSymmTensor2_def, evalForms_halfPlaneSymmTensor_basis, hct3_fin] at h
      simpa using h
    · have h := hev ![false, true, true] p
      rw [halfPlaneSymmTensor2_def, evalForms_halfPlaneSymmTensor_basis, hct3_fin] at h
      simpa using h
    · have h := hev ![true, true, true] p
      rw [halfPlaneSymmTensor2_def, evalForms_halfPlaneSymmTensor_basis, hct3_fin] at h
      simpa using h

/-! #### Degree 1 explicit solution `T₁` (`R_{T₁} = i_{dV'} T₃` and `d(♭(i_{dV'} T₁)) = 0`) -/

/-- Component `A₁(u, v) = 12 a₃ u + (4 a₃ v² + a₁) / u` of `liouvilleT1 a₁ a₃`
(`ReebCosy.tex`, line 1565). -/
def liouvilleT1A (a₁ a₃ : ℝ) : C^∞⟮I2, halfPlaneOpen; ℝ⟯ :=
  (12 * a₃) • coordU + ((4 * a₃) • coordV ^ 2 + constHalfPlane a₁) * invCoordU

/-- Component `B₁(u, v) = 4 a₃ v` of `liouvilleT1 a₁ a₃` (`ReebCosy.tex`, line 1566). -/
def liouvilleT1B (a₃ : ℝ) : C^∞⟮I2, halfPlaneOpen; ℝ⟯ := (4 * a₃) • coordV

/-- Component `C₁(u, v) = 4 a₃ u + (4 a₃ v² + a₁) / u` of `liouvilleT1 a₁ a₃`
(`ReebCosy.tex`, line 1567). -/
def liouvilleT1C (a₁ a₃ : ℝ) : C^∞⟮I2, halfPlaneOpen; ℝ⟯ :=
  (4 * a₃) • coordU + ((4 * a₃) • coordV ^ 2 + constHalfPlane a₁) * invCoordU

@[simp] theorem liouvilleT1A_apply (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    liouvilleT1A a₁ a₃ p = 12 * a₃ * p.1 0 + (4 * a₃ * p.1 1 ^ 2 + a₁) / p.1 0 := by
  simp [liouvilleT1A, div_eq_mul_inv]

@[simp] theorem liouvilleT1B_apply (a₃ : ℝ) (p : halfPlaneOpen) :
    liouvilleT1B a₃ p = 4 * a₃ * p.1 1 := by
  simp [liouvilleT1B, mul_assoc]

@[simp] theorem liouvilleT1C_apply (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    liouvilleT1C a₁ a₃ p = 4 * a₃ * p.1 0 + (4 * a₃ * p.1 1 ^ 2 + a₁) / p.1 0 := by
  simp [liouvilleT1C, div_eq_mul_inv]

/-- Explicit symmetric `(2, 0)`-tensor solution `T₁` on `M'` (`ReebCosy.tex`, lines
1563–1569). -/
def liouvilleT1 (a₁ a₃ : ℝ) : 𝒯M' 2 :=
  halfPlaneSymmTensor1 (liouvilleT1A a₁ a₃) (liouvilleT1B a₃) (liouvilleT1C a₁ a₃)

theorem liouvilleT1_def (a₁ a₃ : ℝ) :
    liouvilleT1 a₁ a₃ =
      halfPlaneSymmTensor1 (liouvilleT1A a₁ a₃) (liouvilleT1B a₃) (liouvilleT1C a₁ a₃) := by
  rfl

theorem isSymmetric_liouvilleT1 (a₁ a₃ : ℝ) : (liouvilleT1 a₁ a₃).IsSymmetric :=
  isSymmetric_halfPlaneSymmTensor1 _ _ _

private theorem hct2_fin (b₀ b₁ : Bool) :
    halfPlaneCountTrue ![b₀, b₁] =
      ⟨(if b₀ then 1 else 0) + (if b₁ then 1 else 0), by cases b₀ <;> cases b₁ <;> decide⟩ :=
  Fin.ext (by
    rw [halfPlaneCountTrue_eq_card, Finset.card_filter, Fin.sum_univ_two]
    cases b₀ <;> cases b₁ <;> rfl)

@[simp] theorem evalForms_liouvilleT1_uu (a₁ a₃ : ℝ) :
    evalForms (liouvilleT1 a₁ a₃) ![coordFormU, coordFormU] = liouvilleT1A a₁ a₃ := by
  have heq := evalForms_symm_fin ![liouvilleT1A a₁ a₃, liouvilleT1B a₃, liouvilleT1C a₁ a₃]
    ![coordFormU, coordFormU] ![false, false] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT1_def, halfPlaneSymmTensor1_def, heq, hct2_fin]; rfl

@[simp] theorem evalForms_liouvilleT1_uv (a₁ a₃ : ℝ) :
    evalForms (liouvilleT1 a₁ a₃) ![coordFormU, coordFormV] = liouvilleT1B a₃ := by
  have heq := evalForms_symm_fin ![liouvilleT1A a₁ a₃, liouvilleT1B a₃, liouvilleT1C a₁ a₃]
    ![coordFormU, coordFormV] ![false, true] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT1_def, halfPlaneSymmTensor1_def, heq, hct2_fin]; rfl

@[simp] theorem evalForms_liouvilleT1_vu (a₁ a₃ : ℝ) :
    evalForms (liouvilleT1 a₁ a₃) ![coordFormV, coordFormU] = liouvilleT1B a₃ := by
  have heq := evalForms_symm_fin ![liouvilleT1A a₁ a₃, liouvilleT1B a₃, liouvilleT1C a₁ a₃]
    ![coordFormV, coordFormU] ![true, false] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT1_def, halfPlaneSymmTensor1_def, heq, hct2_fin]; rfl

@[simp] theorem evalForms_liouvilleT1_vv (a₁ a₃ : ℝ) :
    evalForms (liouvilleT1 a₁ a₃) ![coordFormV, coordFormV] = liouvilleT1C a₁ a₃ := by
  have heq := evalForms_symm_fin ![liouvilleT1A a₁ a₃, liouvilleT1B a₃, liouvilleT1C a₁ a₃]
    ![coordFormV, coordFormV] ![true, true] (funext fun j ↦ by fin_cases j <;> simp)
  rw [liouvilleT1_def, halfPlaneSymmTensor1_def, heq, hct2_fin]; rfl

private theorem partialU_liouvilleT1A (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    partialU (liouvilleT1A a₁ a₃) p = 12 * a₃ - (4 * a₃ * p.1 1 ^ 2 + a₁) / p.1 0 ^ 2 := by
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [liouvilleT1A, partialU_add_map, partialU_smul_map, partialU_coordU, partialU_mul_map,
    partialU_invCoordU, partialU_add_map, partialU_smul_map, partialU_pow_map coordV 1 p,
    partialU_coordV, partialU_constHalfPlane]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow,
    Pi.add_apply, Pi.smul_apply, Pi.pow_apply, coordV_apply, constHalfPlane_apply,
    invCoordU_apply, smul_eq_mul]
  field_simp [hp]; ring

private theorem partialV_liouvilleT1A (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    partialV (liouvilleT1A a₁ a₃) p = 8 * a₃ * p.1 1 / p.1 0 := by
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [liouvilleT1A, partialV_add_map, partialV_smul_map, partialV_coordU, partialV_mul_map,
    partialV_invCoordU, partialV_add_map, partialV_smul_map, partialV_pow_map coordV 1 p,
    partialV_coordV, partialV_constHalfPlane]
  simp only [invCoordU_apply, coordV_apply]; field_simp [hp]; ring

private theorem partialU_liouvilleT1B (a₃ : ℝ) (p : halfPlaneOpen) :
    partialU (liouvilleT1B a₃) p = 0 := by
  rw [liouvilleT1B, partialU_smul_map, partialU_coordV, mul_zero]

private theorem partialV_liouvilleT1B (a₃ : ℝ) (p : halfPlaneOpen) :
    partialV (liouvilleT1B a₃) p = 4 * a₃ := by
  rw [liouvilleT1B, partialV_smul_map, partialV_coordV, mul_one]

private theorem partialU_liouvilleT1C (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    partialU (liouvilleT1C a₁ a₃) p = 4 * a₃ - (4 * a₃ * p.1 1 ^ 2 + a₁) / p.1 0 ^ 2 := by
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [liouvilleT1C, partialU_add_map, partialU_smul_map, partialU_coordU, partialU_mul_map,
    partialU_invCoordU, partialU_add_map, partialU_smul_map, partialU_pow_map coordV 1 p,
    partialU_coordV, partialU_constHalfPlane]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow,
    Pi.add_apply, Pi.smul_apply, Pi.pow_apply, coordV_apply, constHalfPlane_apply,
    invCoordU_apply, smul_eq_mul]
  field_simp [hp]; ring

private theorem partialV_liouvilleT1C (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    partialV (liouvilleT1C a₁ a₃) p = 8 * a₃ * p.1 1 / p.1 0 := by
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [liouvilleT1C, partialV_add_map, partialV_smul_map, partialV_coordU, partialV_mul_map,
    partialV_invCoordU, partialV_add_map, partialV_smul_map, partialV_pow_map coordV 1 p,
    partialV_coordV, partialV_constHalfPlane]
  simp only [invCoordU_apply, coordV_apply]; field_simp [hp]; ring

/-- Coordinate identity `V' = 2 u² + v²` on `M'`. -/
theorem halfPlanePotential_eq : halfPlanePotential = (2 : ℝ) • coordU ^ 2 + coordV ^ 2 := by
  ext p; simp [halfPlanePotential_apply, coordU_apply, coordV_apply]

/-- Coordinate expansion `dV' = 4 u du + 2 v dv` on `M'` (`ReebCosy.tex`, line 1549). -/
theorem mextDeriv_halfPlanePotential :
    mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential) =
      ((4 : ℝ) • coordU) • coordFormU + ((2 : ℝ) • coordV) • coordFormV := by
  rw [oneForm_eq_halfPlaneCoord (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))]
  have hU : evalVectorField (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
      coordVecU = (4 : ℝ) • coordU := by
    ext p; rw [evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction, ← partialU_eq,
      halfPlanePotential_eq, partialU_add_map, partialU_smul_map, partialU_pow_map coordU 1 p,
      partialU_pow_map coordV 1 p, partialU_coordU, partialU_coordV]
    simp; ring
  have hV : evalVectorField (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
      coordVecV = (2 : ℝ) • coordV := by
    ext p; rw [evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction, ← partialV_eq,
      halfPlanePotential_eq, partialV_add_map, partialV_smul_map, partialV_pow_map coordU 1 p,
      partialV_pow_map coordV 1 p, partialV_coordU, partialV_coordV]
    simp
  rw [hU, hV]

/-- Verification of the degree-1 obstruction equation `R_{T₁} = i_{dV'} T₃` on `M'`
(`ReebCosy.tex`, lines 1562–1569). -/
theorem foulingObstruction_liouvilleT1_eq_contractFirst (a₁ a₃ : ℝ) :
    foulingObstruction halfPlaneMetric (liouvilleT1 a₁ a₃) =
      contractFirst (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
        (liouvilleT3 a₃) := by
  refine evalForms_eq_of_eq_on_halfPlaneBasis fun b ↦ ?_; ext p
  have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
  rw [liouvilleT1_def, halfPlaneSymmTensor1_def, evalForms_R_symm,
    mextDeriv_halfPlanePotential, contractFirst_add_left, contractFirst_smul_contMDiffMap_left,
    contractFirst_smul_contMDiffMap_left, evalForms_add, evalForms_smul_contMDiffMap,
    evalForms_smul_contMDiffMap, evalForms_contractFirst, evalForms_contractFirst]
  have hb : b = ![b 0, b 1, b 2] := funext fun j ↦ by fin_cases j <;> rfl
  have hf0 : Fin.cons coordFormU (fun j ↦ halfPlaneBasisForm (b j)) =
      fun j : Fin 4 ↦ halfPlaneBasisForm (Fin.cons (α := fun _ ↦ Bool) false b j) := by
    ext j; cases j using Fin.cases with | zero => simp | succ i => simp
  have hf1 : Fin.cons coordFormV (fun j ↦ halfPlaneBasisForm (b j)) =
      fun j : Fin 4 ↦ halfPlaneBasisForm (Fin.cons (α := fun _ ↦ Bool) true b j) := by
    ext j; cases j using Fin.cases with | zero => simp | succ i => simp
  have hct_cons_f (b₀ b₁ b₂ : Bool) :
      Fin.cons (α := fun _ ↦ Bool) false ![b₀, b₁, b₂] = ![false, b₀, b₁, b₂] :=
    funext fun j ↦ by fin_cases j <;> rfl
  have hct_cons_t (b₀ b₁ b₂ : Bool) :
      Fin.cons (α := fun _ ↦ Bool) true ![b₀, b₁, b₂] = ![true, b₀, b₁, b₂] :=
    funext fun j ↦ by fin_cases j <;> rfl
  have htail_eq (b₀ b₁ b₂ : Bool) : Fin.tail ![b₀, b₁, b₂] = ![b₁, b₂] :=
    funext fun j ↦ by fin_cases j <;> rfl
  have hupd0 (b₀ b₁ b₂ : Bool) : Function.update ![b₁, b₂] 0 b₀ = ![b₀, b₂] :=
    funext fun j ↦ by fin_cases j <;> rfl
  have hupd1 (b₀ b₁ b₂ : Bool) : Function.update ![b₁, b₂] 1 b₀ = ![b₁, b₀] :=
    funext fun j ↦ by fin_cases j <;> rfl
  rw [hf0, hf1, liouvilleT3_def, halfPlaneSymmTensor3_def,
    evalForms_halfPlaneSymmTensor_basis, evalForms_halfPlaneSymmTensor_basis, hb]
  rcases b 0 <;> rcases b 1 <;> rcases b 2
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialU_liouvilleT1A]; field_simp [hp]; ring
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialU_liouvilleT1B, partialV_liouvilleT1A]
    field_simp [hp]; ring
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialU_liouvilleT1B, partialV_liouvilleT1A]
    field_simp [hp]; ring
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialU_liouvilleT1C, partialV_liouvilleT1B]
    field_simp [hp]; ring
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialU_liouvilleT1B, partialV_liouvilleT1A]
    field_simp [hp]; ring
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialU_liouvilleT1C, partialV_liouvilleT1B]
    field_simp [hp]; ring
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialU_liouvilleT1C, partialV_liouvilleT1B]
    field_simp [hp]; ring
  · rw [Fin.sum_univ_two, hct_cons_f, hct_cons_t, htail_eq, hupd0, hupd1,
      hct4_fin, hct4_fin, hct2_fin, hct2_fin, hct2_fin]
    simp [partialV_liouvilleT1C]; field_simp [hp]; ring

private def liouvilleF (a₁ a₃ : ℝ) : C^∞⟮I2, halfPlaneOpen; ℝ⟯ :=
  (6 * a₃) • coordU ^ 4 + (6 * a₃) • (coordU ^ 2 * coordV ^ 2) + a₃ • coordV ^ 4 +
    a₁ • coordU ^ 2 + (a₁ / 2) • coordV ^ 2

private theorem partialU_liouvilleF (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    partialU (liouvilleF a₁ a₃) p =
      24 * a₃ * p.1 0 ^ 3 + 12 * a₃ * p.1 0 * p.1 1 ^ 2 + 2 * a₁ * p.1 0 := by
  rw [liouvilleF, partialU_add_map, partialU_add_map, partialU_add_map, partialU_add_map,
    partialU_smul_map, partialU_smul_map, partialU_smul_map, partialU_smul_map,
    partialU_smul_map, partialU_mul_map (coordU ^ 2) (coordV ^ 2),
    partialU_pow_map coordU 3 p, partialU_pow_map coordU 1 p,
    partialU_pow_map coordV 3 p, partialU_pow_map coordV 1 p,
    partialU_coordU, partialU_coordV]
  simp only [ContMDiffMap.coe_pow, Pi.pow_apply, coordU_apply, coordV_apply]
  ring

private theorem partialV_liouvilleF (a₁ a₃ : ℝ) (p : halfPlaneOpen) :
    partialV (liouvilleF a₁ a₃) p =
      12 * a₃ * p.1 0 ^ 2 * p.1 1 + 4 * a₃ * p.1 1 ^ 3 + a₁ * p.1 1 := by
  rw [liouvilleF, partialV_add_map, partialV_add_map, partialV_add_map, partialV_add_map,
    partialV_smul_map, partialV_smul_map, partialV_smul_map, partialV_smul_map,
    partialV_smul_map, partialV_mul_map (coordU ^ 2) (coordV ^ 2),
    partialV_pow_map coordU 3 p, partialV_pow_map coordU 1 p,
    partialV_pow_map coordV 3 p, partialV_pow_map coordV 1 p,
    partialV_coordU, partialV_coordV]
  simp only [ContMDiffMap.coe_pow, Pi.pow_apply, coordU_apply, coordV_apply]
  ring

private theorem evalForms_contractFirst_liouvilleT1_smul (S : 𝒯M' 1)
    (p : halfPlaneOpen) (f : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (α : Ω¹M') :
    S p ![degreeOneEquiv (f • α) p] = f p * evalForms S ![α] p := by
  rw [show ![degreeOneEquiv (f • α) p] = Function.update ![degreeOneEquiv α p] 0
      (f p • degreeOneEquiv α p) from funext fun i ↦ by fin_cases i; simp,
    ContinuousMultilinearMap.map_update_smul, smul_eq_mul, evalForms_apply]
  congr 2; ext i; fin_cases i; simp

/-- Verification that `♭(i_{dV'} T₁)` is exact and closed on `M'` (`ReebCosy.tex`, line 1562),
with primitive `6 a₃ u⁴ + 6 a₃ u² v² + a₃ v⁴ + a₁ u² + (a₁ / 2) v²`. -/
theorem isClosed_flat_contractFirst_liouvilleT1 (a₁ a₃ : ℝ) :
    (flatTensorOne halfPlaneMetric
      (contractFirst (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
        (liouvilleT1 a₁ a₃))).IsClosed := by
  suffices hflat : flatTensorOne halfPlaneMetric
      (contractFirst (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
        (liouvilleT1 a₁ a₃)) = mextDerivₗ I2 0 (SmoothForm.ofFunction (liouvilleF a₁ a₃)) by
    rw [hflat]; exact isClosed_mextDerivₗ _
  have hconsUU : Fin.cons coordFormU ![coordFormU] = ![coordFormU, coordFormU] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hconsVU : Fin.cons coordFormV ![coordFormU] = ![coordFormV, coordFormU] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hconsUV : Fin.cons coordFormU ![coordFormV] = ![coordFormU, coordFormV] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hconsVV : Fin.cons coordFormV ![coordFormV] = ![coordFormV, coordFormV] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hev_U (p : halfPlaneOpen) :
      evalVectorField (flatTensorOne halfPlaneMetric
          (contractFirst (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
            (liouvilleT1 a₁ a₃))) coordVecU p =
        partialU (liouvilleF a₁ a₃) p := by
    have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
    rw [evalVectorField_apply, degreeOneEquiv_apply_apply_vec, flatTensorOne_apply,
      show halfPlaneMetric p (coordVecU p) =
          degreeOneEquiv (flatVectorField halfPlaneMetric coordVecU) p
        from (degreeOneEquiv_flatVectorField halfPlaneMetric coordVecU p).symm,
      flatVectorField_coordVecU, evalForms_contractFirst_liouvilleT1_smul,
      mextDeriv_halfPlanePotential, contractFirst_add_left, contractFirst_smul_contMDiffMap_left,
      contractFirst_smul_contMDiffMap_left, evalForms_add, evalForms_smul_contMDiffMap,
      evalForms_smul_contMDiffMap, evalForms_contractFirst, evalForms_contractFirst,
      hconsUU, hconsVU, evalForms_liouvilleT1_uu, evalForms_liouvilleT1_vu]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, coordU_apply, coordV_apply, liouvilleT1A_apply,
      liouvilleT1B_apply, smul_eq_mul]
    rw [partialU_liouvilleF]; field_simp [hp]; ring
  have hev_V (p : halfPlaneOpen) :
      evalVectorField (flatTensorOne halfPlaneMetric
          (contractFirst (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
            (liouvilleT1 a₁ a₃))) coordVecV p =
        partialV (liouvilleF a₁ a₃) p := by
    have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
    rw [evalVectorField_apply, degreeOneEquiv_apply_apply_vec, flatTensorOne_apply,
      show halfPlaneMetric p (coordVecV p) =
          degreeOneEquiv (flatVectorField halfPlaneMetric coordVecV) p
        from (degreeOneEquiv_flatVectorField halfPlaneMetric coordVecV p).symm,
      flatVectorField_coordVecV, evalForms_contractFirst_liouvilleT1_smul,
      mextDeriv_halfPlanePotential, contractFirst_add_left, contractFirst_smul_contMDiffMap_left,
      contractFirst_smul_contMDiffMap_left, evalForms_add, evalForms_smul_contMDiffMap,
      evalForms_smul_contMDiffMap, evalForms_contractFirst, evalForms_contractFirst,
      hconsUV, hconsVV, evalForms_liouvilleT1_uv, evalForms_liouvilleT1_vv]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_smul, Pi.smul_apply, coordU_apply, coordV_apply, liouvilleT1B_apply,
      liouvilleT1C_apply, smul_eq_mul]
    rw [partialV_liouvilleF]; field_simp [hp]; ring
  apply degreeOneEquiv.injective; ext p v
  have hv : v = v.ofLp 0 • coordVecU p + v.ofLp 1 • coordVecV p :=
    tangentSpace_eq_coordVec p v
  have hL : degreeOneEquiv (flatTensorOne halfPlaneMetric
      (contractFirst (mextDerivₗ I2 0 (SmoothForm.ofFunction halfPlanePotential))
        (liouvilleT1 a₁ a₃))) p v =
      v.ofLp 0 * partialU (liouvilleF a₁ a₃) p + v.ofLp 1 * partialV (liouvilleF a₁ a₃) p := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← evalVectorField_apply, ← evalVectorField_apply, hev_U, hev_V]
  rw [hL, degreeOneEquiv_mextDeriv_ofFunction, mextDeriv_ofFunction_halfPlane]

/-! #### Degree 0 (`R_{T₀} = 0` for `A₀ ∂_u + B₀ ∂_v` and `♯(A₀ du + B₀ dv)`) -/

/-- Closedness of a smooth `1`-form `f du + g dv` on `M'`: closed iff `∂_u g - ∂_v f = 0`. -/
theorem isClosed_halfPlane_oneForm_iff (f g : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    (f • coordFormU + g • coordFormV).IsClosed ↔ partialU g - partialV f = 0 := by
  let θ : Ω¹M' := f • coordFormU + g • coordFormV
  have hθ_u (y : halfPlaneOpen) : θ.1 y ![coordVecU y] = f y := by
    rw [← degreeOneEquiv_apply_apply_vec, ← evalVectorField_apply,
      SmoothForm.evalVectorField_add_left, SmoothForm.evalVectorField_smul_contMDiffMap_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      evalVectorField_coordFormU_coordVecU, evalVectorField_coordFormV_coordVecU,
      mul_one, mul_zero, add_zero]
  have hθ_v (y : halfPlaneOpen) : θ.1 y ![coordVecV y] = g y := by
    rw [← degreeOneEquiv_apply_apply_vec, ← evalVectorField_apply,
      SmoothForm.evalVectorField_add_left, SmoothForm.evalVectorField_smul_contMDiffMap_left,
      SmoothForm.evalVectorField_smul_contMDiffMap_left]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      evalVectorField_coordFormU_coordVecV, evalVectorField_coordFormV_coordVecV,
      mul_one, mul_zero, zero_add]
  have hd_uv (p : halfPlaneOpen) :
      (mextDerivₗ I2 1 θ).1 p ![coordVecU p, coordVecV p] = partialU g p - partialV f p := by
    rw [mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one
        (coordVecU.contMDiff.mdifferentiableAt (by simp))
        (coordVecV.contMDiff.mdifferentiableAt (by simp)),
      show (fun y : halfPlaneOpen ↦ θ.1 y ![coordVecV y]) = g from funext hθ_v,
      show (fun y : halfPlaneOpen ↦ θ.1 y ![coordVecU y]) = f from funext hθ_u,
      mlieBracket_coordVecU_coordVecV, ← partialU_eq, ← partialV_eq]
    have hz : θ.1 p ![0] = 0 := (θ.1 p).map_coord_zero 0 rfl
    change partialU g p - partialV f p - θ.1 p ![0] = _
    rw [hz, sub_zero]
  rw [isClosed_iff_mextDerivₗ_eq_zero]
  refine ⟨fun hcl ↦ funext fun p ↦ ?_, fun h0 ↦ ?_⟩
  · have hp0 : (mextDerivₗ I2 1 θ).1 p ![coordVecU p, coordVecV p] = 0 := by rw [hcl]; rfl
    rw [hd_uv] at hp0; exact hp0
  · refine Subtype.ext (funext fun p ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    let α₂ := (mextDerivₗ I2 1 θ).1 p
    let U := coordVecU p; let V := coordVecV p
    have hUV : α₂ ![U, V] = 0 := by
      change (mextDerivₗ I2 1 θ).1 p ![coordVecU p, coordVecV p] = 0
      rw [hd_uv]; exact congrFun h0 p
    have hVU : α₂ ![V, U] = 0 := by
      have hsw := α₂.toAlternatingMap.map_swap ![U, V] (by decide : (0 : Fin 2) ≠ 1)
      rw [show (![U, V] ∘ Equiv.swap (0 : Fin 2) 1) = ![V, U] from
        funext fun i ↦ by fin_cases i <;> rfl] at hsw
      change α₂ ![V, U] = -α₂ ![U, V] at hsw
      rw [hsw, hUV, neg_zero]
    have hUU : α₂ ![U, U] = 0 :=
      α₂.map_eq_zero_of_eq ![U, U] (i := 0) (j := 1) rfl (by decide)
    have hVV : α₂ ![V, V] = 0 :=
      α₂.map_eq_zero_of_eq ![V, V] (i := 0) (j := 1) rfl (by decide)
    have hadd0 (a b c : TangentSpace I2 p) : α₂ ![a + b, c] = α₂ ![a, c] + α₂ ![b, c] := by
      have h := α₂.map_update_add ![0, c] 0 a b
      rwa [show Function.update ![0, c] 0 (a + b) = ![a + b, c] from
        funext fun i ↦ by fin_cases i <;> rfl,
        show Function.update ![0, c] 0 a = ![a, c] from
          funext fun i ↦ by fin_cases i <;> rfl,
        show Function.update ![0, c] 0 b = ![b, c] from
          funext fun i ↦ by fin_cases i <;> rfl] at h
    have hadd1 (a b c : TangentSpace I2 p) : α₂ ![a, b + c] = α₂ ![a, b] + α₂ ![a, c] := by
      have h := α₂.map_update_add ![a, 0] 1 b c
      rwa [show Function.update ![a, 0] 1 (b + c) = ![a, b + c] from
        funext fun i ↦ by fin_cases i <;> rfl,
        show Function.update ![a, 0] 1 b = ![a, b] from
          funext fun i ↦ by fin_cases i <;> rfl,
        show Function.update ![a, 0] 1 c = ![a, c] from
          funext fun i ↦ by fin_cases i <;> rfl] at h
    have hsm0 (r : ℝ) (a b : TangentSpace I2 p) : α₂ ![r • a, b] = r * α₂ ![a, b] := by
      have h := α₂.map_update_smul ![0, b] 0 r a
      rwa [show Function.update ![0, b] 0 (r • a) = ![r • a, b] from
        funext fun i ↦ by fin_cases i <;> rfl,
        show Function.update ![0, b] 0 a = ![a, b] from
          funext fun i ↦ by fin_cases i <;> rfl, smul_eq_mul] at h
    have hsm1 (r : ℝ) (a b : TangentSpace I2 p) : α₂ ![a, r • b] = r * α₂ ![a, b] := by
      have h := α₂.map_update_smul ![a, 0] 1 r b
      rwa [show Function.update ![a, 0] 1 (r • b) = ![a, r • b] from
        funext fun i ↦ by fin_cases i <;> rfl,
        show Function.update ![a, 0] 1 b = ![a, b] from
          funext fun i ↦ by fin_cases i <;> rfl, smul_eq_mul] at h
    rw [show v = ![v 0, v 1] from funext fun i ↦ by fin_cases i <;> rfl]
    change α₂ ![v 0, v 1] = 0
    have hdecomp (w : TangentSpace I2 p) : ∃ c₁ c₂ : ℝ, w = c₁ • U + c₂ • V :=
      ⟨w.ofLp 0, w.ofLp 1, tangentSpace_eq_coordVec p w⟩
    obtain ⟨a₀, b₀, hw₀⟩ := hdecomp (v 0)
    obtain ⟨a₁, b₁, hw₁⟩ := hdecomp (v 1)
    rw [hw₀, hw₁]
    simp_rw [hadd0, hadd1, hsm0, hsm1, hUU, hUV, hVU, hVV]
    ring

/-- Coordinate lowering `♭(A₀ ∂_u + B₀ ∂_v) = ((u / 2) A₀) du + ((u / 2) B₀) dv` on `(M', g_M')`. -/
theorem flatVectorField_halfPlane (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    flatVectorField halfPlaneMetric (A₀ • coordVecU + B₀ • coordVecV) =
      (((2⁻¹ : ℝ) • coordU) * A₀) • coordFormU +
        (((2⁻¹ : ℝ) • coordU) * B₀) • coordFormV := by
  rw [flatVectorField_add, flatVectorField_smul_contMDiffMap, flatVectorField_smul_contMDiffMap,
    flatVectorField_coordVecU, flatVectorField_coordVecV, smul_smul, smul_smul, mul_comm A₀,
    mul_comm B₀]

/-- Degree-0 obstruction condition (`ReebCosy.tex`, lines 1571–1574): for
`T₀ = A₀ ∂_u + B₀ ∂_v`, `R_{T₀} = 0` iff `∂_u((u / 2) B₀) - ∂_v((u / 2) A₀) = 0`. -/
theorem foulingObstruction_halfPlaneVec_eq_zero_iff (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    foulingObstruction halfPlaneMetric (ofVectorField (A₀ • coordVecU + B₀ • coordVecV)) = 0 ↔
      partialU ((((2⁻¹ : ℝ) • coordU) * B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)) -
        partialV ((((2⁻¹ : ℝ) • coordU) * A₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)) = 0 := by
  rw [foulingObstruction_ofVectorField, neg_eq_zero,
    vectorObstruction_eq_zero_iff_isClosed_flat, flatVectorField_halfPlane,
    isClosed_halfPlane_oneForm_iff]

/-- Degree-0 fouling characterization on `M'` for `T₀ = A₀ ∂_u + B₀ ∂_v`. -/
theorem isFoulingMap_vectorField_halfPlane_iff
    (V A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian halfPlaneMetric V)
        (bundleMapOfTensor halfPlaneMetric (ofVectorField (A₀ • coordVecU + B₀ • coordVecV))) ↔
      partialU ((((2⁻¹ : ℝ) • coordU) * B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)) -
        partialV ((((2⁻¹ : ℝ) • coordU) * A₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)) = 0 :=
  (isFoulingMap_ofVectorField_iff_isClosed_flat halfPlaneMetric _ V).trans <| by
    rw [flatVectorField_halfPlane, isClosed_halfPlane_oneForm_iff]

/-- Degree-0 obstruction condition for `T₀ = ♯(A₀ du + B₀ dv)`: `R_{T₀} = 0` iff
`∂_u B₀ - ∂_v A₀ = 0`. -/
theorem foulingObstruction_sharpOneForm_halfPlane_eq_zero_iff
    (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    foulingObstruction halfPlaneMetric
        (ofVectorField (sharpOneForm halfPlaneMetric (A₀ • coordFormU + B₀ • coordFormV))) = 0 ↔
      partialU B₀ - partialV A₀ = 0 := by
  rw [foulingObstruction_ofVectorField, neg_eq_zero,
    vectorObstruction_eq_zero_iff_isClosed_flat, flatVectorField_sharpOneForm,
    isClosed_halfPlane_oneForm_iff]

/-- Degree-0 fouling characterization on `M'` for `T₀ = ♯(A₀ du + B₀ dv)`:
`Ψ_{T₀}` is a fouling map iff `∂_u B₀ - ∂_v A₀ = 0`. -/
theorem isFoulingMap_sharpOneForm_halfPlane_iff
    (V A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian halfPlaneMetric V)
        (bundleMapOfTensor halfPlaneMetric
          (ofVectorField (sharpOneForm halfPlaneMetric (A₀ • coordFormU + B₀ • coordFormV)))) ↔
      partialU B₀ - partialV A₀ = 0 :=
  (isFoulingMap_ofVectorField_iff_isClosed_flat halfPlaneMetric _ V).trans <| by
    rw [flatVectorField_sharpOneForm, isClosed_halfPlane_oneForm_iff]

/-- Fiber map of `Ψ_{T₀}` for `T₀ = ♯(A₀ du + B₀ dv)` equals `A₀ du + B₀ dv`. -/
theorem sharpOneForm_halfPlane_fiberMap (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (α : CotangentBundle I2 halfPlaneOpen) :
    (bundleMapOfTensor halfPlaneMetric
      (ofVectorField (sharpOneForm halfPlaneMetric (A₀ • coordFormU + B₀ • coordFormV)))).fiberMap
        α =
      A₀ α.proj • degreeOneEquiv coordFormU α.proj +
        B₀ α.proj • degreeOneEquiv coordFormV α.proj := by
  rw [bundleMapOfTensor_ofVectorField]
  have h := congrArg (fun θ : Ω¹M' ↦ degreeOneEquiv θ α.proj)
    (flatVectorField_sharpOneForm halfPlaneMetric (A₀ • coordFormU + B₀ • coordFormV))
  rw [degreeOneEquiv_flatVectorField, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply, ContMDiffSection.smul_apply] at h
  exact h

end ObstructionEquationsAndSolutions

end Papers.arxiv_2607_17407
