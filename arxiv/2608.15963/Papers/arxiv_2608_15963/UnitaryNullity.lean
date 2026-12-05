module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yan, "Classical Verification of Quantum
   Advantage via Clifford Obfuscation", arXiv:2608.15963, https://arxiv.org/abs/2608.15963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15963.Defs
public import Papers.arxiv_2608_15963.Gates

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Stabilizer Nullity, T-Count Lower Bound, Brickwork Circuits, Fidelity, and Entropy

This module formalizes the mathematical results from Sections 2, 3, 4, and Appendix B of
Bin Yan, *"Classical Verification of Quantum Advantage via Clifford Obfuscation"*
(`arXiv:2608.15963`), all unconditionally under
standard Lean axioms:

## Main results

- **Appendix B (`\label{app:unitary_stabilizer_nullity}`, `main.tex:431-460`)**:
  - `unitaryStabilizerNullity_eq_zero_iff` / `unitaryStabilizerNullity_pos_iff`:
    `ν(U) = 0 ↔ IsClifford U` (`main.tex:449`).
  - `unitaryStabilizerNullity_mul_le`: subadditivity `ν(U V) ≤ ν(U) + ν(V)`.
  - `unitaryStabilizerNullity_clifford_mul`, `unitaryStabilizerNullity_mul_clifford`:
    Clifford invariance `ν(C₁ U C₂) = ν(U)`.
  - `unitaryStabilizerNullity_phaseTGate`: `ν(T_q) = 1`.
  - `tCount_lower_bound`, `tCount_hierarchy` (`\label{eq:app_t_count_lower_bound}`, eq. (5)):
    for every Clifford+`T` circuit `C`
    implementing `U` up to global phase, `ν(U) ≤ T_opt(U) ≤ T_circ(C)`.
- **Section 3 (`\label{sec:simulation}`, `main.tex:122-137`)**:
  - `isClifford_eulerGate_of_cliffordAngles`, `isClifford_brickworkCircuit_of_cliffordAngles`:
    brickwork circuits with Euler angles in `(π/2)ℤ` are Clifford (`main.tex:124-127`).
- **Sections 2, 3, 4.1, 4.2 (`main.tex:102, 135, 154, 179-181`)**:
  - `matrixUnitaryFidelity_nonneg`, `matrixUnitaryFidelity_le_one`,
    `matrixUnitaryFidelity_eq_one_iff`: `0 ≤ F(U, V) ≤ 1` and `F(U, V) = 1 ↔ V = c • U`
    (`‖c‖ = 1`).
  - `hilbertSchmidtLoss_nonneg`, `hilbertSchmidtLoss_le_one`, `hilbertSchmidtLoss_eq_zero_iff`,
    `isClifford_of_hilbertSchmidtLoss_eq_zero`: exact patch updates (`ℒ = 0`) preserve Cliffordness.
  - `fidelity_zero_clifford_not`: `U_obf = U_C * X_q` has `F(U_C, U_obf) = 0` while remaining
    Clifford with `ν(U_obf) = 0` (`main.tex:181`).
  - `normalizedEntropy_nonneg`, `normalizedEntropy_le_one`, `normalizedEntropy_uniform`,
    `normalizedEntropy_pure` (`main.tex:154`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15963

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Unitary stabilizer nullity and subadditivity (Appendix B) -/

section Nullity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The quotient Pauli space `𝒫̄_n ≅ (ι → ZMod 2 × ZMod 2)` has `𝔽₂`-dimension `2n`
(`main.tex:436`). -/
theorem finrank_symplecticSpace :
    Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_prod, Module.finrank_self]
  omega

/-- The `𝔽₂`-dimension of `𝒫_U` is at most `2n`. -/
theorem finrank_unitaryStabilizerGroup_le (U : QubitUnitary ι) :
    Module.finrank (ZMod 2) (unitaryStabilizerGroup U) ≤ 2 * Fintype.card ι := by
  calc Module.finrank (ZMod 2) (unitaryStabilizerGroup U)
      ≤ Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) := Submodule.finrank_le _
    _ = 2 * Fintype.card ι := finrank_symplecticSpace

/-- The unitary stabilizer nullity is bounded above by `2n`. -/
theorem unitaryStabilizerNullity_le (U : QubitUnitary ι) :
    unitaryStabilizerNullity U ≤ 2 * Fintype.card ι := by
  rw [unitaryStabilizerNullity_eq]
  exact Nat.sub_le _ _

/-- **Characterization of vanishing nullity** (`main.tex:449`): `ν(U) = 0` if and only if `U` is a
Clifford unitary. -/
theorem unitaryStabilizerNullity_eq_zero_iff (U : QubitUnitary ι) :
    unitaryStabilizerNullity U = 0 ↔ IsClifford U := by
  have hle := finrank_unitaryStabilizerGroup_le U
  rw [unitaryStabilizerNullity_eq, Nat.sub_eq_zero_iff_le]
  constructor
  · intro hge
    have heq : Module.finrank (ZMod 2) (unitaryStabilizerGroup U) =
        Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) := by
      rw [finrank_symplecticSpace]; omega
    have htop : unitaryStabilizerGroup U = ⊤ :=
      Submodule.eq_top_of_finrank_eq heq
    rw [isClifford_iff]
    intro v
    have hv : v ∈ unitaryStabilizerGroup U := htop.symm ▸ Submodule.mem_top
    exact mem_unitaryStabilizerGroup_iff.mp hv
  · intro hC
    have htop : unitaryStabilizerGroup U = ⊤ := by
      ext v
      simp only [mem_unitaryStabilizerGroup_iff, Submodule.mem_top, iff_true]
      exact (isClifford_iff U).mp hC v
    rw [htop, finrank_top, finrank_symplecticSpace]

/-- **Non-Cliffordness certificate** (`main.tex:449`): `ν(U) > 0` if and only if `U` is not
Clifford. -/
theorem unitaryStabilizerNullity_pos_iff (U : QubitUnitary ι) :
    0 < unitaryStabilizerNullity U ↔ ¬ IsClifford U := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, unitaryStabilizerNullity_eq_zero_iff]

/-- Scaling `U` by a unit global phase preserves `𝒫_U` and `ν(U)`. -/
theorem unitaryStabilizerGroup_smulUnit (c : ℂ) (hc : ‖c‖ = 1) (U : QubitUnitary ι) :
    unitaryStabilizerGroup (smulUnitUnitary c hc U) = unitaryStabilizerGroup U := by
  ext v
  simp only [mem_unitaryStabilizerGroup_iff, mapsToPauli_iff, pauliConjugate_smulUnit]

/-- Global phase invariance of unitary stabilizer nullity: `ν(c U) = ν(U)` for `‖c‖ = 1`. -/
theorem unitaryStabilizerNullity_smulUnit (c : ℂ) (hc : ‖c‖ = 1) (U : QubitUnitary ι) :
    unitaryStabilizerNullity (smulUnitUnitary c hc U) = unitaryStabilizerNullity U := by
  rw [unitaryStabilizerNullity_eq, unitaryStabilizerNullity_eq, unitaryStabilizerGroup_smulUnit]

private lemma mem_unitaryStabilizerGroup_exists (U : QubitUnitary ι)
    (v : unitaryStabilizerGroup U) :
    ∃ (c : ℂ) (w : ι → ZMod 2 × ZMod 2),
      c ≠ 0 ∧ pauliConjugate U (pauliOfSymplectic v.1) = c • (pauliOfSymplectic w).toMatrix :=
  (mapsToPauli_iff U v.1).mp (mem_unitaryStabilizerGroup_iff.mp v.2)

/-- The induced `𝔽₂`-linear map `φ_U : 𝒫_U → 𝒫̄_n` sending `v ∈ 𝒫_U` to the unique symplectic
vector `w` with `U P_v U† = c P_w`. -/
def unitaryStabilizerAdjointMap (U : QubitUnitary ι) :
    unitaryStabilizerGroup U →ₗ[ZMod 2] (ι → ZMod 2 × ZMod 2) := by
  classical
  let img (v : unitaryStabilizerGroup U) : ι → ZMod 2 × ZMod 2 :=
    (mem_unitaryStabilizerGroup_exists U v).choose_spec.choose
  have hspec (v : unitaryStabilizerGroup U) :
      ∃ c : ℂ, c ≠ 0 ∧
        pauliConjugate U (pauliOfSymplectic v.1) = c • (pauliOfSymplectic (img v)).toMatrix := by
    refine ⟨(mem_unitaryStabilizerGroup_exists U v).choose, ?_⟩
    exact (mem_unitaryStabilizerGroup_exists U v).choose_spec.choose_spec
  refine
    { toFun := img
      map_add' := fun u v ↦ ?_
      map_smul' := fun a v ↦ ?_ }
  · obtain ⟨c₁, hc₁, h1⟩ := hspec u
    obtain ⟨c₂, hc₂, h2⟩ := hspec v
    obtain ⟨c₃, hc₃, h3⟩ := hspec (u + v)
    obtain ⟨α, hα⟩ := pauliOfSymplectic_mul_eq_phase u.1 v.1
    obtain ⟨β, hβ⟩ := pauliOfSymplectic_mul_eq_phase (img u) (img v)
    have hIα : (Complex.I : ℂ) ^ α.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hmul : (Complex.I ^ α.val * c₃) • (pauliOfSymplectic (img (u + v))).toMatrix =
        (c₁ * c₂ * Complex.I ^ β.val) • (pauliOfSymplectic (img u + img v)).toMatrix := by
      calc (Complex.I ^ α.val * c₃) • (pauliOfSymplectic (img (u + v))).toMatrix
          = (Complex.I ^ α.val) • pauliConjugate U (pauliOfSymplectic (u.1 + v.1)) := by
              rw [← smul_smul, ← h3]; rfl
        _ = pauliConjugate U (pauliOfSymplectic u.1 * pauliOfSymplectic v.1) := by
              simp only [pauliConjugate_eq, hα, mul_smul_comm, smul_mul_assoc]
        _ = pauliConjugate U (pauliOfSymplectic u.1) *
              pauliConjugate U (pauliOfSymplectic v.1) := pauliConjugate_mul_right U _ _
        _ = (c₁ * c₂ * Complex.I ^ β.val) • (pauliOfSymplectic (img u + img v)).toMatrix := by
              rw [h1, h2, smul_mul_smul_comm, ← PauliOp.toMatrix_mul, hβ, smul_smul]
    exact eq_of_smul_pauliOfSymplectic_eq (mul_ne_zero hIα hc₃) hmul
  · rcases zmod2_cases a with rfl | rfl
    · simp only [zero_smul, RingHom.id_apply]
      obtain ⟨c₀, _, h0⟩ := hspec 0
      have h1 : (1 : ℂ) • (pauliOfSymplectic (0 : ι → ZMod 2 × ZMod 2)).toMatrix =
          c₀ • (pauliOfSymplectic (img 0)).toMatrix := by
        rw [← h0, one_smul]
        change (pauliOfSymplectic 0).toMatrix = pauliConjugate U (pauliOfSymplectic 0)
        rw [pauliOfSymplectic_zero, pauliConjugate_one_right, PauliOp.toMatrix_one]
      exact (eq_of_smul_pauliOfSymplectic_eq one_ne_zero h1).symm
    · simp only [one_smul, RingHom.id_apply]

theorem unitaryStabilizerAdjointMap_spec (U : QubitUnitary ι) (v : unitaryStabilizerGroup U) :
    ∃ c : ℂ, c ≠ 0 ∧
      pauliConjugate U (pauliOfSymplectic v.1) =
        c • (pauliOfSymplectic (unitaryStabilizerAdjointMap U v)).toMatrix := by
  classical
  refine ⟨(mem_unitaryStabilizerGroup_exists U v).choose, ?_⟩
  exact (mem_unitaryStabilizerGroup_exists U v).choose_spec.choose_spec

theorem unitaryStabilizerAdjointMap_injective (U : QubitUnitary ι) :
    Function.Injective (unitaryStabilizerAdjointMap U) := by
  intro u v huv
  obtain ⟨c₁, hc₁, h1⟩ := unitaryStabilizerAdjointMap_spec U u
  obtain ⟨c₂, hc₂, h2⟩ := unitaryStabilizerAdjointMap_spec U v
  rw [huv] at h1
  have hU' := unitary_conjTranspose_mul U
  have hcancel : ∀ M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ,
      (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * M * (U : Matrix _ _ ℂ)ᴴ) *
        (U : Matrix _ _ ℂ) = M := fun M ↦ by
    calc (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * M * (U : Matrix _ _ ℂ)ᴴ) *
          (U : Matrix _ _ ℂ)
        = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * M *
            ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hU', Matrix.one_mul, Matrix.mul_one]
  have hconj1 : (pauliOfSymplectic u.1).toMatrix =
      c₁ • ((U : Matrix _ _ ℂ)ᴴ *
        (pauliOfSymplectic (unitaryStabilizerAdjointMap U v)).toMatrix * (U : Matrix _ _ ℂ)) := by
    have := congrArg (fun M ↦ (U : Matrix _ _ ℂ)ᴴ * M * (U : Matrix _ _ ℂ)) h1
    simp only [pauliConjugate_eq, mul_smul_comm, smul_mul_assoc] at this
    rwa [hcancel] at this
  have hconj2 : (pauliOfSymplectic v.1).toMatrix =
      c₂ • ((U : Matrix _ _ ℂ)ᴴ *
        (pauliOfSymplectic (unitaryStabilizerAdjointMap U v)).toMatrix * (U : Matrix _ _ ℂ)) := by
    have := congrArg (fun M ↦ (U : Matrix _ _ ℂ)ᴴ * M * (U : Matrix _ _ ℂ)) h2
    simp only [pauliConjugate_eq, mul_smul_comm, smul_mul_assoc] at this
    rwa [hcancel] at this
  have hrel : c₂ • (pauliOfSymplectic u.1).toMatrix = c₁ • (pauliOfSymplectic v.1).toMatrix := by
    rw [hconj1, hconj2, smul_smul, smul_smul, mul_comm c₂ c₁]
  exact Subtype.ext (eq_of_smul_pauliOfSymplectic_eq hc₂ hrel)

/-- **Subadditivity of unitary stabilizer nullity**: `ν(U * V) ≤ ν(U) + ν(V)`. -/
theorem unitaryStabilizerNullity_mul_le (U V : QubitUnitary ι) :
    unitaryStabilizerNullity (U * V) ≤
      unitaryStabilizerNullity U + unitaryStabilizerNullity V := by
  let φ := unitaryStabilizerAdjointMap V
  have hφ_inj : Function.Injective φ := unitaryStabilizerAdjointMap_injective V
  let W : Submodule (ZMod 2) (unitaryStabilizerGroup V) :=
    (unitaryStabilizerGroup U).comap φ
  have hW_sub : W.map (unitaryStabilizerGroup V).subtype ≤ unitaryStabilizerGroup (U * V) := by
    rintro _ ⟨⟨v, hv⟩, hmem, rfl⟩
    rw [mem_unitaryStabilizerGroup_iff, mapsToPauli_iff]
    obtain ⟨c₁, hc₁, h1⟩ := unitaryStabilizerAdjointMap_spec V ⟨v, hv⟩
    have hφv : φ ⟨v, hv⟩ ∈ unitaryStabilizerGroup U := hmem
    obtain ⟨c₂, w, hc₂, h2⟩ := (mapsToPauli_iff U (φ ⟨v, hv⟩)).mp
      (mem_unitaryStabilizerGroup_iff.mp hφv)
    refine ⟨c₁ * c₂, w, mul_ne_zero hc₁ hc₂, ?_⟩
    change pauliConjugate (U * V) (pauliOfSymplectic v) = _
    rw [pauliConjugate_mul_left, h1, mul_smul_comm, smul_mul_assoc, ← pauliConjugate_eq, h2,
      smul_smul]
  have hfin_W : Module.finrank (ZMod 2) (W.map (unitaryStabilizerGroup V).subtype) =
      Module.finrank (ZMod 2) (LinearMap.range φ ⊓ unitaryStabilizerGroup U : Submodule _ _) := by
    have h1 : Module.finrank (ZMod 2) (W.map (unitaryStabilizerGroup V).subtype) =
        Module.finrank (ZMod 2) W := by
      have hrange_eq : LinearMap.range ((unitaryStabilizerGroup V).subtype.comp W.subtype) =
          W.map (unitaryStabilizerGroup V).subtype := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      rw [← hrange_eq, LinearMap.finrank_range_of_inj
        (Subtype.val_injective.comp Subtype.val_injective)]
    have h2 : W.map φ = LinearMap.range φ ⊓ unitaryStabilizerGroup U := by
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_range, W]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, rfl⟩, hy⟩
      · rintro ⟨⟨y, rfl⟩, hy⟩; exact ⟨y, hy, rfl⟩
    have h3 : Module.finrank (ZMod 2) (W.map φ) = Module.finrank (ZMod 2) W := by
      have hrange_eq : LinearMap.range (φ.comp W.subtype) = W.map φ := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      have hcomp_inj : Function.Injective (φ.comp W.subtype) :=
        hφ_inj.comp Subtype.val_injective
      rw [← hrange_eq, LinearMap.finrank_range_of_inj hcomp_inj]
    rw [h1, ← h3, h2]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φ)
    (unitaryStabilizerGroup U)
  have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) =
      Module.finrank (ZMod 2) (unitaryStabilizerGroup V) :=
    LinearMap.finrank_range_of_inj hφ_inj
  have hsup_le : Module.finrank (ZMod 2) ((LinearMap.range φ ⊔ unitaryStabilizerGroup U :
      Submodule _ _)) ≤ 2 * Fintype.card ι := by
    calc Module.finrank (ZMod 2) ((LinearMap.range φ ⊔ unitaryStabilizerGroup U : Submodule _ _))
        ≤ Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) := Submodule.finrank_le _
      _ = 2 * Fintype.card ι := finrank_symplecticSpace
  have hmono : Module.finrank (ZMod 2) (W.map (unitaryStabilizerGroup V).subtype) ≤
      Module.finrank (ZMod 2) (unitaryStabilizerGroup (U * V)) :=
    Submodule.finrank_mono hW_sub
  have hU_le := finrank_unitaryStabilizerGroup_le U
  have hV_le := finrank_unitaryStabilizerGroup_le V
  have hUV_le := finrank_unitaryStabilizerGroup_le (U * V)
  rw [unitaryStabilizerNullity_eq, unitaryStabilizerNullity_eq, unitaryStabilizerNullity_eq]
  omega

/-- Left Clifford invariance of unitary stabilizer nullity: `ν(C * U) = ν(U)`. -/
theorem unitaryStabilizerNullity_clifford_mul {C : QubitUnitary ι} (hC : IsClifford C)
    (U : QubitUnitary ι) :
    unitaryStabilizerNullity (C * U) = unitaryStabilizerNullity U := by
  have hC0 : unitaryStabilizerNullity C = 0 :=
    (unitaryStabilizerNullity_eq_zero_iff C).mpr hC
  have hCinv0 : unitaryStabilizerNullity C⁻¹ = 0 :=
    (unitaryStabilizerNullity_eq_zero_iff C⁻¹).mpr (isClifford_inv hC)
  have h1 : unitaryStabilizerNullity (C * U) ≤ unitaryStabilizerNullity U := by
    have := unitaryStabilizerNullity_mul_le C U
    omega
  have h2 : unitaryStabilizerNullity U ≤ unitaryStabilizerNullity (C * U) := by
    have := unitaryStabilizerNullity_mul_le C⁻¹ (C * U)
    rw [inv_mul_cancel_left] at this
    omega
  exact le_antisymm h1 h2

/-- Right Clifford invariance of unitary stabilizer nullity: `ν(U * C) = ν(U)`. -/
theorem unitaryStabilizerNullity_mul_clifford (U : QubitUnitary ι) {C : QubitUnitary ι}
    (hC : IsClifford C) :
    unitaryStabilizerNullity (U * C) = unitaryStabilizerNullity U := by
  have hC0 : unitaryStabilizerNullity C = 0 :=
    (unitaryStabilizerNullity_eq_zero_iff C).mpr hC
  have hCinv0 : unitaryStabilizerNullity C⁻¹ = 0 :=
    (unitaryStabilizerNullity_eq_zero_iff C⁻¹).mpr (isClifford_inv hC)
  have h1 : unitaryStabilizerNullity (U * C) ≤ unitaryStabilizerNullity U := by
    have := unitaryStabilizerNullity_mul_le U C
    omega
  have h2 : unitaryStabilizerNullity U ≤ unitaryStabilizerNullity (U * C) := by
    have := unitaryStabilizerNullity_mul_le (U * C) C⁻¹
    rw [mul_inv_cancel_right] at this
    omega
  exact le_antisymm h1 h2

private lemma conj_exp_pi_div_four_mul :
    Complex.exp (Complex.I * (Real.pi / 4)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.pi / 4))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * ((Real.pi : ℂ) / 4) +
      (starRingEnd ℂ) (Complex.I * ((Real.pi : ℂ) / 4)) = 0 := by
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [h0, Complex.exp_zero]

private lemma exp_pi_div_four_sq_eq_I :
    Complex.exp (Complex.I * (Real.pi / 4)) * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.I := by
  rw [← Complex.exp_add]
  have h : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Exact characterization of the unitary stabilizer group of a single-qubit `T` gate `T_q`:
a Pauli string `v` remains Pauli under conjugation by `T_q` iff its `X`-component at `q` is `0`. -/
theorem mem_unitaryStabilizerGroup_phaseTGate_iff (q : ι) (v : ι → ZMod 2 × ZMod 2) :
    v ∈ unitaryStabilizerGroup (phaseTGate q) ↔ (v q).1 = 0 := by
  rw [mem_unitaryStabilizerGroup_iff, mapsToPauli_iff]
  have hdiag (u x : ι → ZMod 2) :
      pauliConjugate (phaseTGate q) (pauliOfSymplectic v) u x =
        (if u q = 0 then 1 else Complex.exp (Complex.I * (Real.pi / 4))) *
          (pauliOfSymplectic v).toMatrix u x *
          (if x q = 0 then 1 else (starRingEnd ℂ) (Complex.exp (Complex.I * (Real.pi / 4)))) := by
    simp only [pauliConjugate_eq, Matrix.mul_apply, phaseTGate_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Ne.symm hy])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single u (fun y _ hy ↦ by simp [Ne.symm hy])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
    by_cases hxq : x q = 0 <;> simp [hxq]
  constructor
  · rintro ⟨c, w, _, hcw⟩
    rcases zmod2_cases (v q).1 with h0 | h1
    · exact h0
    · exfalso
      let x₀ : ι → ZMod 2 := 0
      let u₀ : ι → ZMod 2 := (pauliOfSymplectic v).xVec
      let x₁ : ι → ZMod 2 := Pi.single q 1
      let u₁ : ι → ZMod 2 := x₁ + (pauliOfSymplectic v).xVec
      have hu₀q : u₀ q = 1 := by simp [u₀, pauliOfSymplectic_xVec, h1]
      have hx₀q : x₀ q = 0 := rfl
      have hx₁q : x₁ q = 1 := by simp [x₁]
      have hu₁q : u₁ q = 0 := by
        simp [u₁, x₁, pauliOfSymplectic_xVec, h1, zmod2_one_add_one]
      have he0 := congrFun₂ hcw u₀ x₀
      rw [hdiag u₀ x₀] at he0
      simp only [hu₀q, hx₀q, one_ne_zero, ↓reduceIte, mul_one, PauliOp.toMatrix_apply,
        Matrix.smul_apply, smul_eq_mul, x₀, zero_add, Pi.zero_apply, mul_zero, ZMod.val_zero,
        pow_zero, prod_const_one] at he0
      have hu₀_eq : u₀ = (pauliOfSymplectic v).xVec := rfl
      simp only [hu₀_eq, ↓reduceIte] at he0
      have hI_ne : (Complex.I : ℂ) ^ (pauliOfSymplectic v).phase.val ≠ 0 :=
        pow_ne_zero _ Complex.I_ne_zero
      have hexp_ne : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) ≠ 0 := Complex.exp_ne_zero _
      have hxw : (pauliOfSymplectic w).xVec = (pauliOfSymplectic v).xVec := by
        by_contra hne
        have hneq : (pauliOfSymplectic v).xVec ≠ (pauliOfSymplectic w).xVec := Ne.symm hne
        simp only [hneq, ↓reduceIte, mul_zero] at he0
        exact mul_ne_zero hexp_ne hI_ne he0
      have he0' : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
          Complex.I ^ (pauliOfSymplectic v).phase.val =
          c * Complex.I ^ (pauliOfSymplectic w).phase.val := by
        simpa [hxw] using he0
      have he1 := congrFun₂ hcw u₁ x₁
      rw [hdiag u₁ x₁] at he1
      simp only [hu₁q, hx₁q, one_ne_zero, ↓reduceIte, one_mul, PauliOp.toMatrix_apply,
        Matrix.smul_apply, smul_eq_mul, hxw] at he1
      have hprod_single : ∀ z : ι → ZMod 2,
          (∏ j : ι, (-1 : ℂ) ^ (z j * x₁ j).val) = (-1 : ℂ) ^ (z q).val := fun z ↦ by
        rw [Finset.prod_eq_single q]
        · simp [x₁]
        · intro j _ hj; simp [x₁, Pi.single_eq_of_ne hj]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp only [u₁, ↓reduceIte, hprod_single] at he1
      have hmul := congrArg (fun t ↦ Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) * t) he1
      have hphase_eq : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
          (Complex.I ^ (pauliOfSymplectic v).phase.val *
            (-1 : ℂ) ^ ((pauliOfSymplectic v).zVec q).val *
            (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)))) =
          Complex.I ^ (pauliOfSymplectic v).phase.val *
            (-1 : ℂ) ^ ((pauliOfSymplectic v).zVec q).val := by
        calc _ = (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)))) *
              (Complex.I ^ (pauliOfSymplectic v).phase.val *
                (-1 : ℂ) ^ ((pauliOfSymplectic v).zVec q).val) := by ring
          _ = _ := by rw [conj_exp_pi_div_four_mul, one_mul]
      have hrhs_eq : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
          (c * (Complex.I ^ (pauliOfSymplectic w).phase.val *
            (-1 : ℂ) ^ ((pauliOfSymplectic w).zVec q).val)) =
          Complex.I * (Complex.I ^ (pauliOfSymplectic v).phase.val *
            (-1 : ℂ) ^ ((pauliOfSymplectic w).zVec q).val) := by
        calc _ = Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
              (c * Complex.I ^ (pauliOfSymplectic w).phase.val) *
              (-1 : ℂ) ^ ((pauliOfSymplectic w).zVec q).val := by ring
          _ = (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
                Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) *
              (Complex.I ^ (pauliOfSymplectic v).phase.val *
                (-1 : ℂ) ^ ((pauliOfSymplectic w).zVec q).val) := by rw [← he0']; ring
          _ = _ := by rw [exp_pi_div_four_sq_eq_I]
      rw [hphase_eq, hrhs_eq] at hmul
      have hsign : (-1 : ℂ) ^ ((pauliOfSymplectic v).zVec q).val =
          Complex.I * (-1 : ℂ) ^ ((pauliOfSymplectic w).zVec q).val := by
        apply mul_left_cancel₀ hI_ne
        linear_combination hmul
      have him := congrArg Complex.im hsign
      rcases zmod2_cases ((pauliOfSymplectic v).zVec q) with hv | hv <;>
        rcases zmod2_cases ((pauliOfSymplectic w).zVec q) with hw | hw <;>
        simp [hv, hw, zmod2_val_one] at him
  · intro hv0
    refine ⟨1, v, one_ne_zero, ?_⟩
    rw [one_smul]
    ext u x
    rw [hdiag u x]
    by_cases hux : u = x + (pauliOfSymplectic v).xVec
    · subst hux
      have hqeq : (x + (pauliOfSymplectic v).xVec) q = x q := by
        simp [pauliOfSymplectic_xVec, hv0]
      rw [hqeq]
      by_cases hxq : x q = 0
      · simp [hxq]
      · simp only [hxq, ↓reduceIte]
        calc Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
              (pauliOfSymplectic v).toMatrix (x + (pauliOfSymplectic v).xVec) x *
              (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)))
            = (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
                (starRingEnd ℂ) (Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)))) *
                (pauliOfSymplectic v).toMatrix (x + (pauliOfSymplectic v).xVec) x := by ring
          _ = _ := by rw [conj_exp_pi_div_four_mul, one_mul]
    · simp [PauliOp.toMatrix_apply, hux]

/-- The unitary stabilizer nullity of a single-qubit `T` gate `T_q` is exactly `1`. -/
theorem unitaryStabilizerNullity_phaseTGate (q : ι) :
    unitaryStabilizerNullity (phaseTGate q) = 1 := by
  let evalXq : (ι → ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ (v q).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker evalXq = unitaryStabilizerGroup (phaseTGate q) := by
    ext v
    rw [LinearMap.mem_ker, mem_unitaryStabilizerGroup_phaseTGate_iff]
    rfl
  have hsurj : LinearMap.range evalXq = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro a
    refine ⟨Pi.single q (a, 0), ?_⟩
    simp [evalXq]
  have hrn := LinearMap.finrank_range_add_finrank_ker evalXq
  rw [hsurj, hker, finrank_top, Module.finrank_self, finrank_symplecticSpace] at hrn
  rw [unitaryStabilizerNullity_eq]
  omega

/-- Single-qubit `T` gate is non-Clifford. -/
theorem not_isClifford_phaseTGate (q : ι) : ¬ IsClifford (phaseTGate q) := by
  rw [← unitaryStabilizerNullity_pos_iff, unitaryStabilizerNullity_phaseTGate]
  exact Nat.one_pos

end Nullity

/-! ### 2. Clifford+T circuits and the Jiang–Wang T-count lower bound (Eq. 5, Appendix B) -/

section TCount

/-- An elementary step in a Clifford+`T` circuit on `|ι|` qubits: either an arbitrary Clifford
unitary or a single-qubit `T` gate on some qubit `q : ι`. -/
inductive CliffordTStep (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- A Clifford unitary gate/subcircuit. -/
  | clifford (C : QubitUnitary ι) (hC : IsClifford C)
  /-- A single-qubit `T` gate applied to qubit `q`. -/
  | tGate (q : ι)

/-- A Clifford+`T` circuit represented as a list of Clifford and `T` steps. -/
abbrev CliffordTCircuit (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  List (CliffordTStep ι)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unitary matrix implemented by a single `CliffordTStep`. -/
def CliffordTStep.toUnitary : CliffordTStep ι → QubitUnitary ι
  | .clifford C _ => C
  | .tGate q => phaseTGate q

@[simp]
theorem CliffordTStep.toUnitary_clifford (C : QubitUnitary ι) (hC : IsClifford C) :
    (CliffordTStep.clifford C hC).toUnitary = C := by rfl

@[simp]
theorem CliffordTStep.toUnitary_tGate (q : ι) :
    (CliffordTStep.tGate q).toUnitary = phaseTGate q := by rfl

/-- Total unitary implemented by a Clifford+`T` circuit `C`:
`[s₁, ..., sₘ]` evaluates to `sₘ ⋯ s₁`. -/
def cliffordTCircuitEval : CliffordTCircuit ι → QubitUnitary ι
  | [] => 1
  | s :: rest => cliffordTCircuitEval rest * s.toUnitary

/-- The explicit `T`-gate count `T_circ(C)` of a Clifford+`T` circuit (`main.tex:184, 455`). -/
def cliffordTCircuitTCount : CliffordTCircuit ι → ℕ
  | [] => 0
  | .clifford _ _ :: rest => cliffordTCircuitTCount rest
  | .tGate _ :: rest => cliffordTCircuitTCount rest + 1

@[simp]
theorem cliffordTCircuitEval_nil : cliffordTCircuitEval ([] : CliffordTCircuit ι) = 1 := by rfl

@[simp]
theorem cliffordTCircuitEval_cons (s : CliffordTStep ι) (rest : CliffordTCircuit ι) :
    cliffordTCircuitEval (s :: rest) = cliffordTCircuitEval rest * s.toUnitary := by rfl

@[simp]
theorem cliffordTCircuitTCount_nil :
    cliffordTCircuitTCount ([] : CliffordTCircuit ι) = 0 := by rfl

@[simp]
theorem cliffordTCircuitTCount_cons_clifford (C : QubitUnitary ι) (hC : IsClifford C)
    (rest : CliffordTCircuit ι) :
    cliffordTCircuitTCount (CliffordTStep.clifford C hC :: rest) =
      cliffordTCircuitTCount rest := by rfl

@[simp]
theorem cliffordTCircuitTCount_cons_tGate (q : ι) (rest : CliffordTCircuit ι) :
    cliffordTCircuitTCount (CliffordTStep.tGate q :: rest) =
      cliffordTCircuitTCount rest + 1 := by rfl

/-- Predicate asserting that a Clifford+`T` circuit `C` implements unitary `U` up to a unit global
phase (`main.tex:451`). -/
def ImplementsUpToPhase (C : CliffordTCircuit ι) (U : QubitUnitary ι) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧
    (cliffordTCircuitEval C : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      c • (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)

theorem implementsUpToPhase_iff (C : CliffordTCircuit ι) (U : QubitUnitary ι) :
    ImplementsUpToPhase C U ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧
        (cliffordTCircuitEval C : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
          c • (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  rfl

/-- Optimal (minimum) `T`-gate count `T_opt(U)` over all Clifford+`T` circuit representations of `U`
up to global phase (`main.tex:184, 451`). -/
def optimalTCount (U : QubitUnitary ι) : ℕ :=
  sInf { k : ℕ | ∃ C : CliffordTCircuit ι,
    ImplementsUpToPhase C U ∧ cliffordTCircuitTCount C = k }

/-- Nullity bound for any Clifford+`T` circuit: `ν(eval C) ≤ T_circ(C)`. -/
theorem unitaryStabilizerNullity_eval_le_tCount (C : CliffordTCircuit ι) :
    unitaryStabilizerNullity (cliffordTCircuitEval C) ≤ cliffordTCircuitTCount C := by
  induction C with
  | nil =>
    rw [cliffordTCircuitEval_nil, cliffordTCircuitTCount_nil]
    have h0 : unitaryStabilizerNullity (1 : QubitUnitary ι) = 0 :=
      (unitaryStabilizerNullity_eq_zero_iff 1).mpr isClifford_one
    omega
  | cons s rest ih =>
    cases s with
    | clifford G hG =>
      rw [cliffordTCircuitEval_cons, cliffordTCircuitTCount_cons_clifford]
      change unitaryStabilizerNullity (cliffordTCircuitEval rest * G) ≤
        cliffordTCircuitTCount rest
      rw [unitaryStabilizerNullity_mul_clifford (cliffordTCircuitEval rest) hG]
      exact ih
    | tGate q =>
      rw [cliffordTCircuitEval_cons, cliffordTCircuitTCount_cons_tGate]
      change unitaryStabilizerNullity (cliffordTCircuitEval rest * phaseTGate q) ≤
        cliffordTCircuitTCount rest + 1
      calc unitaryStabilizerNullity (cliffordTCircuitEval rest * phaseTGate q)
          ≤ unitaryStabilizerNullity (cliffordTCircuitEval rest) +
              unitaryStabilizerNullity (phaseTGate q) := unitaryStabilizerNullity_mul_le _ _
        _ = unitaryStabilizerNullity (cliffordTCircuitEval rest) + 1 := by
              rw [unitaryStabilizerNullity_phaseTGate]
        _ ≤ cliffordTCircuitTCount rest + 1 := Nat.add_le_add_right ih 1

/-- Any Clifford+`T` circuit implementing `U` up to global phase uses at least `ν(U)` `T` gates. -/
theorem unitaryStabilizerNullity_le_tCount {C : CliffordTCircuit ι} {U : QubitUnitary ι}
    (hC : ImplementsUpToPhase C U) :
    unitaryStabilizerNullity U ≤ cliffordTCircuitTCount C := by
  rcases hC with ⟨c, hc, hmat⟩
  have heq : cliffordTCircuitEval C = smulUnitUnitary c hc U :=
    Subtype.ext (by rw [coe_smulUnitUnitary]; exact hmat)
  have hnu : unitaryStabilizerNullity (cliffordTCircuitEval C) = unitaryStabilizerNullity U := by
    rw [heq, unitaryStabilizerNullity_smulUnit]
  rw [← hnu]
  exact unitaryStabilizerNullity_eval_le_tCount C

/-- **Unitary Stabilizer Nullity Lower Bound on Optimal T Count** (Jiang–Wang 2023;
`main.tex:452`): for every unitary `U` admitting a
Clifford+`T` implementation, `T_opt(U) ≥ ν(U)`. -/
theorem tCount_lower_bound {U : QubitUnitary ι}
    (himpl : ∃ C : CliffordTCircuit ι, ImplementsUpToPhase C U) :
    unitaryStabilizerNullity U ≤ optimalTCount U := by
  obtain ⟨C₀, hC₀⟩ := himpl
  have hne : { k : ℕ | ∃ C : CliffordTCircuit ι,
      ImplementsUpToPhase C U ∧ cliffordTCircuitTCount C = k }.Nonempty :=
    ⟨cliffordTCircuitTCount C₀, C₀, hC₀, rfl⟩
  rw [optimalTCount]
  refine le_csInf hne ?_
  rintro k ⟨C, hC, rfl⟩
  exact unitaryStabilizerNullity_le_tCount hC

/-- **T-Gate Count Hierarchy** (`main.tex:186, 456`):
for any Clifford+`T` circuit `C` implementing `U` up to global phase,
`ν(U) ≤ T_opt(U) ≤ T_circ(C)`. -/
theorem tCount_hierarchy {C : CliffordTCircuit ι} {U : QubitUnitary ι}
    (hC : ImplementsUpToPhase C U) :
    unitaryStabilizerNullity U ≤ optimalTCount U ∧
      optimalTCount U ≤ cliffordTCircuitTCount C := by
  refine ⟨tCount_lower_bound ⟨C, hC⟩, ?_⟩
  exact Nat.sInf_le ⟨C, hC, rfl⟩

end TCount

/-! ### 3. Brickwork circuit architecture and Clifford Euler angles (Section 3, Eq. 1) -/

section Brickwork

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every `R_x(k · π/2)` (`k ∈ ℤ`) is a Clifford unitary (`main.tex:127`). -/
theorem isClifford_rxGate_int_mul_pi_div_two (q : ι) (k : ℤ) :
    IsClifford (rxGate q ((k : ℝ) * (Real.pi / 2))) := by
  have hpow : rxGate q ((k : ℝ) * (Real.pi / 2)) = (rxGate q (Real.pi / 2)) ^ k := by
    induction k using Int.induction_on with
    | zero => simp [rxGate_zero]
    | succ n ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, rxGate_add, ih, _root_.zpow_add_one]
    | pred n ih =>
      push_cast at ih ⊢
      rw [sub_mul, one_mul, sub_eq_add_neg, rxGate_add, rxGate_neg, ih, _root_.zpow_sub_one]
  rw [hpow, ← mem_cliffordSubgroup_iff]
  exact (cliffordSubgroup ι).zpow_mem
    (mem_cliffordSubgroup_iff.mpr (isClifford_rxGate_pi_div_two q)) k

/-- Every `R_z(k · π/2)` (`k ∈ ℤ`) is a Clifford unitary (`main.tex:127`). -/
theorem isClifford_rzGate_int_mul_pi_div_two (q : ι) (k : ℤ) :
    IsClifford (rzGate q ((k : ℝ) * (Real.pi / 2))) := by
  have hpow : rzGate q ((k : ℝ) * (Real.pi / 2)) = (rzGate q (Real.pi / 2)) ^ k := by
    induction k using Int.induction_on with
    | zero => simp [rzGate_zero]
    | succ n ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, rzGate_add, ih, _root_.zpow_add_one]
    | pred n ih =>
      push_cast at ih ⊢
      rw [sub_mul, one_mul, sub_eq_add_neg, rzGate_add, rzGate_neg, ih, _root_.zpow_sub_one]
  rw [hpow, ← mem_cliffordSubgroup_iff]
  exact (cliffordSubgroup ι).zpow_mem
    (mem_cliffordSubgroup_iff.mpr (isClifford_rzGate_pi_div_two q)) k

/-- Single-qubit Euler rotation `R_q = R_x(γ) R_z(β) R_x(α)` is Clifford whenever `α, β, γ` are
integer multiples of `π / 2` (`main.tex:126-127`). -/
theorem isClifford_eulerGate_of_cliffordAngles (q : ι) (kα kβ kγ : ℤ) :
    IsClifford (eulerGate q ((kα : ℝ) * (Real.pi / 2))
      ((kβ : ℝ) * (Real.pi / 2)) ((kγ : ℝ) * (Real.pi / 2))) := by
  rw [eulerGate_eq]
  exact isClifford_mul
    (isClifford_mul (isClifford_rxGate_int_mul_pi_div_two q kγ)
      (isClifford_rzGate_int_mul_pi_div_two q kβ))
    (isClifford_rxGate_int_mul_pi_div_two q kα)

private lemma fin_ne_succ {n : ℕ} (q : Fin n) (h : q.1 + 1 < n) :
    q ≠ ⟨q.1 + 1, h⟩ := by
  intro heq
  have hv : q.1 = q.1 + 1 := congrArg Fin.val heq
  omega

/-- Even-bond entangling sublayer `CZ_even` on `n` qubits: product of `CZ_{2j, 2j+1}` over all
`j` with `2j + 1 < n` (`main.tex:124`). -/
def czSublayerEven (n : ℕ) : QubitUnitary (Fin n) :=
  (List.finRange n).foldr
    (fun q acc ↦
      if h : Even q.1 ∧ q.1 + 1 < n then
        czGate (fin_ne_succ q h.2) * acc
      else acc) 1

/-- Odd-bond entangling sublayer `CZ_odd` on `n` qubits: product of `CZ_{2j+1, 2j+2}` over all
`j` with `2j + 2 < n` (`main.tex:124`). -/
def czSublayerOdd (n : ℕ) : QubitUnitary (Fin n) :=
  (List.finRange n).foldr
    (fun q acc ↦
      if h : Odd q.1 ∧ q.1 + 1 < n then
        czGate (fin_ne_succ q h.2) * acc
      else acc) 1

/-- Single-qubit Euler rotation sublayer `⨂_{q=1}^n R_q^{(l)}` on `n` qubits (`main.tex:124`). -/
def eulerRotationSublayer (n : ℕ) (α β γ : Fin n → ℝ) : QubitUnitary (Fin n) :=
  (List.finRange n).foldr (fun q acc ↦ eulerGate q (α q) (β q) (γ q) * acc) 1

/-- One layer `U_l = CZ_odd CZ_even ⨂_{q=1}^n R_q^{(l)}` of the brickwork architecture
(`main.tex:124`). -/
def brickworkLayer (n : ℕ) (α β γ : Fin n → ℝ) : QubitUnitary (Fin n) :=
  czSublayerOdd n * czSublayerEven n * eulerRotationSublayer n α β γ

/-- Full depth-`d` brickwork circuit `U = U_d ⋯ U_1` on `n` qubits (`main.tex:124-127`). -/
def brickworkCircuit (n d : ℕ) (α β γ : Fin d → Fin n → ℝ) : QubitUnitary (Fin n) :=
  (List.finRange d).foldl (fun acc l ↦ brickworkLayer n (α l) (β l) (γ l) * acc) 1

private lemma isClifford_foldr_mul {α : Type*} (l : List α) (f : α → QubitUnitary ι)
    (hf : ∀ a ∈ l, IsClifford (f a)) :
    IsClifford (l.foldr (fun a acc ↦ f a * acc) 1) := by
  induction l with
  | nil => exact isClifford_one
  | cons a rest ih =>
    simp only [List.foldr_cons]
    exact isClifford_mul (hf a List.mem_cons_self)
      (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private lemma isClifford_foldl_mul {α : Type*} (l : List α) (f : α → QubitUnitary ι)
    (init : QubitUnitary ι) (hinit : IsClifford init) (hf : ∀ a ∈ l, IsClifford (f a)) :
    IsClifford (l.foldl (fun acc a ↦ f a * acc) init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (f a * init) (isClifford_mul (hf a List.mem_cons_self) hinit)
      (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

theorem isClifford_czSublayerEven (n : ℕ) : IsClifford (czSublayerEven n) := by
  rw [czSublayerEven]
  have hfold : ∀ (l : List (Fin n)),
      l.foldr (fun q acc ↦ if h : Even q.1 ∧ q.1 + 1 < n then
        czGate (fin_ne_succ q h.2) * acc else acc) 1 =
      l.foldr (fun q acc ↦ (if h : Even q.1 ∧ q.1 + 1 < n then
        czGate (fin_ne_succ q h.2) else 1) * acc) 1 := by
    intro l; induction l with
    | nil => rfl
    | cons q rest ih =>
      simp only [List.foldr_cons, ih]
      split_ifs <;> simp
  rw [hfold]
  refine isClifford_foldr_mul (List.finRange n) _ fun q _ ↦ ?_
  split_ifs with h
  · exact isClifford_czGate (fin_ne_succ q h.2)
  · exact isClifford_one

theorem isClifford_czSublayerOdd (n : ℕ) : IsClifford (czSublayerOdd n) := by
  rw [czSublayerOdd]
  have hfold : ∀ (l : List (Fin n)),
      l.foldr (fun q acc ↦ if h : Odd q.1 ∧ q.1 + 1 < n then
        czGate (fin_ne_succ q h.2) * acc else acc) 1 =
      l.foldr (fun q acc ↦ (if h : Odd q.1 ∧ q.1 + 1 < n then
        czGate (fin_ne_succ q h.2) else 1) * acc) 1 := by
    intro l; induction l with
    | nil => rfl
    | cons q rest ih =>
      simp only [List.foldr_cons, ih]
      split_ifs <;> simp
  rw [hfold]
  refine isClifford_foldr_mul (List.finRange n) _ fun q _ ↦ ?_
  split_ifs with h
  · exact isClifford_czGate (fin_ne_succ q h.2)
  · exact isClifford_one

/-- **Brickwork Clifford Initialization** (`main.tex:124-127`): restricting all Euler rotation
angles to integer multiples of `π / 2` makes every single-qubit rotation, every brickwork layer,
and the full depth-`d` brickwork circuit `U = U_d ⋯ U_1` Clifford (with nullity `ν(U) = 0`). -/
theorem isClifford_brickworkCircuit_of_cliffordAngles (n d : ℕ)
    (kα kβ kγ : Fin d → Fin n → ℤ) :
    IsClifford (brickworkCircuit n d
      (fun l q ↦ (kα l q : ℝ) * (Real.pi / 2))
      (fun l q ↦ (kβ l q : ℝ) * (Real.pi / 2))
      (fun l q ↦ (kγ l q : ℝ) * (Real.pi / 2))) := by
  rw [brickworkCircuit]
  refine isClifford_foldl_mul (List.finRange d) _ 1 isClifford_one fun l _ ↦ ?_
  rw [brickworkLayer]
  refine isClifford_mul (isClifford_mul (isClifford_czSublayerOdd n)
    (isClifford_czSublayerEven n)) ?_
  rw [eulerRotationSublayer]
  exact isClifford_foldr_mul (List.finRange n) _ fun q _ ↦
    isClifford_eulerGate_of_cliffordAngles q (kα l q) (kβ l q) (kγ l q)

end Brickwork

/-! ### 4. Unitary fidelity, Hilbert–Schmidt loss, and normalized entropy (Sections 2–4) -/

section FidelityEntropyResults

/-- Nonnegativity of unitary fidelity `0 ≤ F(U, V)`. -/
theorem matrixUnitaryFidelity_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Matrix.unitaryGroup α ℂ) :
    0 ≤ matrixUnitaryFidelity U V := by
  rw [matrixUnitaryFidelity_eq]
  positivity

/-- Self-fidelity equals `1` on any nonempty finite Hilbert space. -/
theorem matrixUnitaryFidelity_self {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (U : Matrix.unitaryGroup α ℂ) :
    matrixUnitaryFidelity U U = 1 := by
  rw [matrixUnitaryFidelity_eq]
  have hU : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [hU, Matrix.trace_one]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hd]

/-- Symmetry of unitary fidelity: `F(U, V) = F(V, U)`. -/
theorem matrixUnitaryFidelity_symm {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Matrix.unitaryGroup α ℂ) :
    matrixUnitaryFidelity U V = matrixUnitaryFidelity V U := by
  rw [matrixUnitaryFidelity_eq, matrixUnitaryFidelity_eq]
  have htr : ((V : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)).trace =
      star (((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [htr, norm_star]

/-- Left unitary invariance of fidelity: `F(W * U, W * V) = F(U, V)`. -/
theorem matrixUnitaryFidelity_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (W U V : Matrix.unitaryGroup α ℂ) :
    matrixUnitaryFidelity (W * U) (W * V) = matrixUnitaryFidelity U V := by
  rw [matrixUnitaryFidelity_eq, matrixUnitaryFidelity_eq]
  have hW : (W : Matrix α α ℂ)ᴴ * (W : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.2
  have hmul : ((W * U : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ)ᴴ *
      ((W * V : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) =
      (U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ) := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc (U : Matrix α α ℂ)ᴴ * (W : Matrix α α ℂ)ᴴ * ((W : Matrix α α ℂ) * (V : Matrix α α ℂ))
        = (U : Matrix α α ℂ)ᴴ * ((W : Matrix α α ℂ)ᴴ * (W : Matrix α α ℂ)) *
            (V : Matrix α α ℂ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ) := by rw [hW, Matrix.mul_one]
  rw [hmul]

/-- Right unitary invariance of fidelity: `F(U * W, V * W) = F(U, V)`. -/
theorem matrixUnitaryFidelity_mul_right {α : Type*} [Fintype α] [DecidableEq α]
    (U V W : Matrix.unitaryGroup α ℂ) :
    matrixUnitaryFidelity (U * W) (V * W) = matrixUnitaryFidelity U V := by
  rw [matrixUnitaryFidelity_eq, matrixUnitaryFidelity_eq]
  have hW : (W : Matrix α α ℂ) * (W : Matrix α α ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp W.2
  have htr : (((U * W : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ)ᴴ *
      ((V * W : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ)).trace =
      ((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace := by
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    calc ((W : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)ᴴ *
            ((V : Matrix α α ℂ) * (W : Matrix α α ℂ))).trace
        = ((((W : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)ᴴ) * (V : Matrix α α ℂ)) *
            (W : Matrix α α ℂ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((W : Matrix α α ℂ) *
            (((W : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)ᴴ) * (V : Matrix α α ℂ))).trace :=
            Matrix.trace_mul_comm _ _
      _ = (((W : Matrix α α ℂ) * (W : Matrix α α ℂ)ᴴ) *
            ((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace := by rw [hW, Matrix.one_mul]
  rw [htr]

private lemma unitary_col_norm_sq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix.unitaryGroup α ℂ) (x : α) :
    ∑ y : α, ‖(W : Matrix α α ℂ) y x‖ ^ 2 = 1 := by
  have hW : (W : Matrix α α ℂ)ᴴ * (W : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp W.2
  have hxx := congrFun₂ hW x x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hxx
  have hre := congrArg Complex.re hxx
  simp only [Complex.one_re, Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma unitary_diag_norm_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix.unitaryGroup α ℂ) (x : α) :
    ‖(W : Matrix α α ℂ) x x‖ ≤ 1 := by
  have hsq : ‖(W : Matrix α α ℂ) x x‖ ^ 2 ≤ 1 := by
    calc ‖(W : Matrix α α ℂ) x x‖ ^ 2
        ≤ ∑ y : α, ‖(W : Matrix α α ℂ) y x‖ ^ 2 :=
          Finset.single_le_sum (f := fun y : α ↦ ‖(W : Matrix α α ℂ) y x‖ ^ 2)
            (fun y _ ↦ sq_nonneg _) (Finset.mem_univ x)
      _ = 1 := unitary_col_norm_sq_sum W x
  nlinarith [norm_nonneg ((W : Matrix α α ℂ) x x)]

/-- Upper bound `F(U, V) ≤ 1` for unitary fidelity (`main.tex:135, 179`). -/
theorem matrixUnitaryFidelity_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Matrix.unitaryGroup α ℂ) :
    matrixUnitaryFidelity U V ≤ 1 := by
  rw [matrixUnitaryFidelity_eq]
  by_cases hcard : Fintype.card α = 0
  · simp [hcard]
  · have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    let W : Matrix.unitaryGroup α ℂ := U⁻¹ * V
    have hW_coe : (W : Matrix α α ℂ) = (U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ) := by
      simp only [W, Submonoid.coe_mul, Matrix.UnitaryGroup.inv_apply]
      rfl
    have htr_le : ‖((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace‖ ≤ Fintype.card α := by
      rw [← hW_coe, Matrix.trace]
      calc ‖∑ x : α, (W : Matrix α α ℂ) x x‖
          ≤ ∑ x : α, ‖(W : Matrix α α ℂ) x x‖ := norm_sum_le _ _
        _ ≤ ∑ _x : α, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ unitary_diag_norm_le_one W x
        _ = Fintype.card α := by simp
    rw [div_le_one (sq_pos_of_pos hd_pos)]
    exact sq_le_sq' (by linarith [norm_nonneg ((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace])
      htr_le

/-- **Characterization of unit fidelity** (`main.tex:135, 179`): `F(U, V) = 1` iff `V = c • U`
for a unit complex phase `‖c‖ = 1`. -/
theorem matrixUnitaryFidelity_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (U V : Matrix.unitaryGroup α ℂ) :
    matrixUnitaryFidelity U V = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ (V : Matrix α α ℂ) = c • (U : Matrix α α ℂ) := by
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hd_pos
  constructor
  · intro hF
    rw [matrixUnitaryFidelity_eq, div_eq_one_iff_eq (ne_of_gt (sq_pos_of_pos hd_pos))] at hF
    let W : Matrix.unitaryGroup α ℂ := U⁻¹ * V
    have hW_coe : (W : Matrix α α ℂ) = (U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ) := by
      simp only [W, Submonoid.coe_mul, Matrix.UnitaryGroup.inv_apply]
      rfl
    have htr_norm : ‖(W : Matrix α α ℂ).trace‖ = Fintype.card α := by
      rw [hW_coe]
      nlinarith [norm_nonneg ((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace]
    let c : ℂ := (W : Matrix α α ℂ).trace / (Fintype.card α : ℂ)
    have hc : ‖c‖ = 1 := by
      simp only [c, norm_div, htr_norm, Complex.norm_natCast, div_self hd_ne]
    have hdiag_norm : ∀ x : α, ‖(W : Matrix α α ℂ) x x‖ = 1 := by
      have hsum_eq : ∑ x : α, ‖(W : Matrix α α ℂ) x x‖ = ∑ _x : α, (1 : ℝ) := by
        have hle1 : ∑ x : α, ‖(W : Matrix α α ℂ) x x‖ ≤ ∑ _x : α, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ unitary_diag_norm_le_one W x
        have hge1 : (Fintype.card α : ℝ) ≤ ∑ x : α, ‖(W : Matrix α α ℂ) x x‖ := by
          rw [← htr_norm, Matrix.trace]
          exact norm_sum_le _ _
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle1 ⊢
        linarith
      intro x
      by_contra hne
      have hlt : ‖(W : Matrix α α ℂ) x x‖ < 1 :=
        lt_of_le_of_ne (unitary_diag_norm_le_one W x) hne
      have hstrict : ∑ y : α, ‖(W : Matrix α α ℂ) y y‖ < ∑ _y : α, (1 : ℝ) :=
        Finset.sum_lt_sum (fun y _ ↦ unitary_diag_norm_le_one W y) ⟨x, Finset.mem_univ x, hlt⟩
      linarith
    have hdiag_eq : ∀ x : α, (W : Matrix α α ℂ) x x = c := by
      have hsum_diff : ∑ x : α, ‖(W : Matrix α α ℂ) x x - c‖ ^ 2 = 0 := by
        have hterm (x : α) :
            ‖(W : Matrix α α ℂ) x x - c‖ ^ 2 =
              2 - 2 * Complex.re ((starRingEnd ℂ) c * (W : Matrix α α ℂ) x x) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, hdiag_norm x, hc]
          have hre_eq : Complex.re ((W : Matrix α α ℂ) x x * (starRingEnd ℂ) c) =
              Complex.re ((starRingEnd ℂ) c * (W : Matrix α α ℂ) x x) := by
            rw [mul_comm]
          rw [hre_eq]
          ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
        have hsumW : ∑ x : α, (W : Matrix α α ℂ) x x = (Fintype.card α : ℂ) * c := by
          have hd_c : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          simp only [c, mul_div_cancel₀ _ hd_c]
          rfl
        rw [hsumW]
        have hcc : (starRingEnd ℂ) c * ((Fintype.card α : ℂ) * c) = (Fintype.card α : ℂ) := by
          calc (starRingEnd ℂ) c * ((Fintype.card α : ℂ) * c)
              = (Fintype.card α : ℂ) * (c * (starRingEnd ℂ) c) := by ring
            _ = (Fintype.card α : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one,
                  mul_one]
        rw [hcc, Complex.natCast_re]
        ring
      intro x
      have hx0 : ‖(W : Matrix α α ℂ) x x - c‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ sq_nonneg _)).mp hsum_diff x
          (Finset.mem_univ x)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx0))
    have hoff_zero : ∀ y x : α, y ≠ x → (W : Matrix α α ℂ) y x = 0 := by
      intro y x hyx
      have hcol := unitary_col_norm_sq_sum W x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hdiag_norm x, one_pow] at hcol
      have hrest : ∑ z ∈ Finset.univ.erase x, ‖(W : Matrix α α ℂ) z x‖ ^ 2 = 0 := by linarith
      have hy0 : ‖(W : Matrix α α ℂ) y x‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ sq_nonneg _)).mp hrest y
          (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
    have hW_eq : (W : Matrix α α ℂ) = c • (1 : Matrix α α ℂ) := by
      ext y x
      by_cases hyx : y = x
      · subst hyx; simp [hdiag_eq]
      · simp [hoff_zero y x hyx, hyx]
    refine ⟨c, hc, ?_⟩
    have hU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    calc (V : Matrix α α ℂ)
        = ((U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ) * (V : Matrix α α ℂ) := by
            rw [hU, Matrix.one_mul]
      _ = (U : Matrix α α ℂ) * (W : Matrix α α ℂ) := by rw [hW_coe, Matrix.mul_assoc]
      _ = c • (U : Matrix α α ℂ) := by rw [hW_eq, mul_smul_comm, Matrix.mul_one]
  · rintro ⟨c, hc, hV⟩
    rw [matrixUnitaryFidelity_eq, hV, mul_smul_comm]
    have hU : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hU, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, norm_mul, hc, one_mul,
      Complex.norm_natCast, div_self (ne_of_gt (sq_pos_of_pos hd_pos))]

/-- `0 ≤ ℒ(V, U)` for the normalized Hilbert–Schmidt loss (`main.tex:135`). -/
theorem hilbertSchmidtLoss_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : QubitUnitary ι) :
    0 ≤ hilbertSchmidtLoss V U := by
  rw [hilbertSchmidtLoss_eq, unitaryFidelity_eq]
  linarith [matrixUnitaryFidelity_le_one V U]

/-- `ℒ(V, U) ≤ 1` for the normalized Hilbert–Schmidt loss (`main.tex:135`). -/
theorem hilbertSchmidtLoss_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : QubitUnitary ι) :
    hilbertSchmidtLoss V U ≤ 1 := by
  rw [hilbertSchmidtLoss_eq, unitaryFidelity_eq]
  linarith [matrixUnitaryFidelity_nonneg V U]

/-- Vanishing Hilbert–Schmidt loss characterizes equality up to global phase (`main.tex:135`). -/
theorem hilbertSchmidtLoss_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : QubitUnitary ι) :
    hilbertSchmidtLoss V U = 0 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧
        (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
          c • (V : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  rw [hilbertSchmidtLoss_eq, unitaryFidelity_eq, sub_eq_zero, eq_comm]
  exact matrixUnitaryFidelity_eq_one_iff V U

/-- **Exact Patch Updating Preserves Cliffordness** (Section 2 Remark (ii), `main.tex:102`):
if `V` is Clifford and `ℒ(V, U) = 0`, then `U` remains Clifford with `ν(U) = 0`. -/
theorem isClifford_of_hilbertSchmidtLoss_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V U : QubitUnitary ι} (hV : IsClifford V) (hloss : hilbertSchmidtLoss V U = 0) :
    IsClifford U ∧ unitaryStabilizerNullity U = 0 := by
  obtain ⟨c, hc, hU⟩ := (hilbertSchmidtLoss_eq_zero_iff V U).mp hloss
  have hUeq : U = smulUnitUnitary c hc V := Subtype.ext (by rw [coe_smulUnitUnitary]; exact hU)
  have hC : IsClifford U := hUeq ▸ isClifford_smulUnit c hc hV
  exact ⟨hC, (unitaryStabilizerNullity_eq_zero_iff U).mpr hC⟩

/-- **Fidelity Does Not Detect Non-Cliffordness** (Section 4.2, `main.tex:181`):
for any Clifford unitary `U_C` and any qubit `q : ι`, the obfuscated unitary `U_obf = U_C * X_q`
has zero fidelity `F(U_C, U_obf) = 0`, yet remains Clifford with `ν(U_obf) = 0`. -/
theorem fidelity_zero_clifford_not {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U_C : QubitUnitary ι) (hC : IsClifford U_C) (q : ι) :
    let U_obf : QubitUnitary ι := U_C * pauliXGate q
    unitaryFidelity U_C U_obf = 0 ∧ IsClifford U_obf ∧ unitaryStabilizerNullity U_obf = 0 := by
  intro U_obf
  have hX_cliff : IsClifford (pauliXGate q) := isClifford_pauliXGate q
  have hObf_cliff : IsClifford U_obf := isClifford_mul hC hX_cliff
  have htr : ((U_C : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ *
      (U_obf : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)).trace = 0 := by
    have hUC := unitary_conjTranspose_mul U_C
    have hprod : (U_C : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ *
        (U_obf : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
        (PauliOp.pauliX (Pi.single q 1)).toMatrix := by
      simp only [U_obf, Submonoid.coe_mul, ← Matrix.mul_assoc, hUC, Matrix.one_mul,
        pauliXGate_eq, coe_pauliToUnitary]
    rw [hprod, PauliOp.trace_toMatrix]
    simp
  refine ⟨?_, hObf_cliff, (unitaryStabilizerNullity_eq_zero_iff U_obf).mpr hObf_cliff⟩
  rw [unitaryFidelity_eq, matrixUnitaryFidelity_eq, htr]
  simp

/-- Nonnegativity of normalized Shannon entropy (`main.tex:154`) for `|α| ≥ 2` bins. -/
theorem normalizedEntropy_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) (p : PMF α) :
    0 ≤ normalizedEntropy p := by
  rw [normalizedEntropy_eq_ratio_cslibEntropy]
  have hlog : 0 < Real.log (Fintype.card α) := Real.log_pos (by exact_mod_cast hcard)
  have hunif_pos :
      0 < Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype α) := by
    rw [Cslib.Probability.PMF.entropy_uniform, Real.logb]
    exact div_pos hlog (Real.log_pos (by norm_num))
  exact div_nonneg (Cslib.Probability.PMF.entropy_nonneg p) (le_of_lt hunif_pos)

/-- Upper bound `E(p) ≤ 1` for normalized Shannon entropy (`main.tex:154`) on `|α| ≥ 2` bins. -/
theorem normalizedEntropy_le_one {α : Type*} [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) (p : PMF α) :
    normalizedEntropy p ≤ 1 := by
  rw [normalizedEntropy_eq_ratio_cslibEntropy]
  have hlog : 0 < Real.log (Fintype.card α) := Real.log_pos (by exact_mod_cast hcard)
  have hunif_pos :
      0 < Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype α) := by
    rw [Cslib.Probability.PMF.entropy_uniform, Real.logb]
    exact div_pos hlog (Real.log_pos (by norm_num))
  rw [div_le_one hunif_pos, Cslib.Probability.PMF.entropy_uniform]
  exact Cslib.Probability.PMF.entropy_le_log_card p

/-- Normalized Shannon entropy of the uniform distribution on `|α| ≥ 2` bins equals `1`
(`main.tex:154-156`). -/
theorem normalizedEntropy_uniform {α : Type*} [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) :
    normalizedEntropy (Cslib.Probability.PMF.uniformOfFintype α) = 1 := by
  rw [normalizedEntropy_eq_ratio_cslibEntropy]
  have hlog : 0 < Real.log (Fintype.card α) := Real.log_pos (by exact_mod_cast hcard)
  have hunif_ne :
      Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype α) ≠ 0 := by
    rw [Cslib.Probability.PMF.entropy_uniform, Real.logb]
    exact ne_of_gt (div_pos hlog (Real.log_pos (by norm_num)))
  exact div_self hunif_ne

/-- Normalized Shannon entropy of a point-mass (degenerate) distribution equals `0`
(`main.tex:154`). -/
theorem normalizedEntropy_pure {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    normalizedEntropy (PMF.pure a) = 0 := by
  rw [normalizedEntropy_eq_ratio_cslibEntropy, Cslib.Probability.PMF.entropy_pure, zero_div]

end FidelityEntropyResults

end Papers.arxiv_2608_15963
