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
public import Papers.arxiv_2604_03884.Intertwining

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bell-Basis State Extraction and Robust CHSH Rigidity (`arXiv:2604.03884`)

This module formalizes the Bell-basis decomposition, normalized junk state construction, state and
operator extraction theorems, unified Theorem 3.1 (`thm:robust-chsh-rigidity`), and concrete
two-qubit non-vacuity witnesses (`main.tex`, Sections 3.3, 4, and 5, `arXiv:2604.03884`).

## Main definitions

* `Papers.arxiv_2604_03884.bellComponent`: Bell-basis components `w_i ∈ W` of any vector in
  `(Qubit ⊗ Qubit) ⊗ W`.
* `Papers.arxiv_2604_03884.extractedJunk`: normalized junk state `|Φ_junk⟩ ∈ H_A ⊗ H_B` with
  `‖extractedJunk S‖ = 1` unconditionally.
* `Papers.arxiv_2604_03884.perturbedCHSHStrategy`: concrete suboptimal quantum-violating
  two-qubit strategy attaining bias `1 + √2 ∈ (2, 2√2)`.

## Main results

* `Papers.arxiv_2604_03884.state_extraction_explicit`, `state_extraction_sharp`: state
  extraction bounds `√(δ(ε)/√2)` (Section 4) and `5 √ε` (Theorem 3.1).
* `Papers.arxiv_2604_03884.alice_operator_extraction`, `bob_operator_extraction`: Section 5
  Alice- and Bob-side operator extraction theorems with explicit constants.
* `Papers.arxiv_2604_03884.robust_chsh_rigidity_explicit`: unified Theorem 3.1 with the
  explicit Section 4–5 bounds `√(δ(ε)/√2)` and `√(c ε) + √(δ(ε)/√2)`.
* `Papers.arxiv_2604_03884.robust_chsh_rigidity`: Theorem 3.1 (`thm:robust-chsh-rigidity`)
  with uniform `O(√ε)` bounds (`5 √ε` and `9 √ε`) for all five extraction inequalities using a
  single `(V_A, V_B, |Φ_junk⟩)` with `‖|Φ_junk⟩‖ = 1`.
-/

public section

namespace Papers.arxiv_2604_03884

open scoped TensorProduct InnerProductSpace

/-! ### Bell-basis decomposition and normalized junk state -/

section BellDecomposition

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The `i`-th Bell-basis component `w_i ∈ W` of a vector `Ψ ∈ (Qubit ⊗ Qubit) ⊗ W`,
defined on pure tensors by `q ⊗ w ↦ ⟨bellBasis i, q⟩ • w`. -/
noncomputable def bellComponent (i : Fin 4) :
    ((Qubit ⊗[ℂ] Qubit) ⊗[ℂ] W) →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap.comp
    (TensorProduct.map (innerₛₗ ℂ (bellBasis i)) (LinearMap.id : W →ₗ[ℂ] W))

@[simp] theorem bellComponent_tmul (i : Fin 4) (q : Qubit ⊗[ℂ] Qubit) (w : W) :
    bellComponent i (q ⊗ₜ[ℂ] w) = ⟪bellBasis i, q⟫_ℂ • w := by
  simp [bellComponent]

/-- Every vector `Ψ ∈ (Qubit ⊗ Qubit) ⊗ W` decomposes over the Bell basis as
`Ψ = ∑ i, bellBasis i ⊗ₜ bellComponent i Ψ`. -/
theorem bell_decomp (Ψ : (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] W) :
    Ψ = ∑ i : Fin 4, bellBasis i ⊗ₜ[ℂ] bellComponent i Ψ := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul q w =>
    simp only [bellComponent_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← TensorProduct.sum_tmul, bellBasis.sum_repr' q]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← hx, ← hy]

/-- Inner product of `Ψ` with `bellBasis i ⊗ₜ w` equals `⟨bellComponent i Ψ, w⟩`. -/
theorem inner_bellBasis_tmul (i : Fin 4) (Ψ : (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] W) (w : W) :
    ⟪Ψ, bellBasis i ⊗ₜ[ℂ] w⟫_ℂ = ⟪bellComponent i Ψ, w⟫_ℂ := by
  induction Ψ using TensorProduct.inductionOn with
  | tmul q u =>
    simp only [TensorProduct.inner_tmul, bellComponent_tmul, inner_smul_left]
    rw [← inner_conj_symm q (bellBasis i)]
  | add x y hx hy =>
    simp only [inner_add_left, map_add, hx, hy]

/-- Parseval identity for the Bell-basis decomposition: `‖Ψ‖² = ∑ i, ‖bellComponent i Ψ‖²`. -/
theorem norm_sq_bell_decomp (Ψ : (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] W) :
    ‖Ψ‖ ^ 2 = ∑ i : Fin 4, ‖bellComponent i Ψ‖ ^ 2 := by
  have hinner : ⟪Ψ, Ψ⟫_ℂ = ∑ i : Fin 4, ⟪bellComponent i Ψ, bellComponent i Ψ⟫_ℂ := by
    conv_rhs =>
      arg 2; ext i
      rw [← inner_bellBasis_tmul i Ψ (bellComponent i Ψ)]
    rw [← inner_sum, ← bell_decomp Ψ]
  have hre := congrArg Complex.re hinner
  rw [Complex.re_sum] at hre
  simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
  exact hre

/-- Bell-basis spectral formula for `Re⟨Ψ | (K ⊗ I) | Ψ⟩`:
`Re⟨Ψ | (K ⊗ I) | Ψ⟩ = 2√2 ‖w₀‖² - 2√2 ‖w₃‖²`. -/
theorem re_inner_canonicalK_rTensor (Ψ : (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] W) :
    Complex.re ⟪Ψ, TensorProduct.map canonicalK (LinearMap.id : W →ₗ[ℂ] W) Ψ⟫_ℂ =
      2 * Real.sqrt 2 * ‖bellComponent 0 Ψ‖ ^ 2 -
        2 * Real.sqrt 2 * ‖bellComponent 3 Ψ‖ ^ 2 := by
  have hK : TensorProduct.map canonicalK (LinearMap.id : W →ₗ[ℂ] W) Ψ =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) • (bellBasis 0 ⊗ₜ[ℂ] bellComponent 0 Ψ) -
        ((2 * Real.sqrt 2 : ℝ) : ℂ) • (bellBasis 3 ⊗ₜ[ℂ] bellComponent 3 Ψ) := by
    conv_lhs => rw [bell_decomp Ψ]
    rw [Fin.sum_univ_four]
    simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, bellBasis_zero,
      bellBasis_one, bellBasis_two, bellBasis_three, canonicalK_bellPhiPlus,
      canonicalK_bellPhiMinus, canonicalK_bellPsiPlus, canonicalK_bellPsiMinus,
      TensorProduct.zero_tmul, add_zero, neg_smul, TensorProduct.neg_tmul,
      ← TensorProduct.smul_tmul', sub_eq_add_neg]
  rw [hK, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_bellBasis_tmul, inner_bellBasis_tmul]
  simp only [Complex.sub_re, Complex.re_ofReal_mul]
  have h0 : Complex.re ⟪bellComponent 0 Ψ, bellComponent 0 Ψ⟫_ℂ = ‖bellComponent 0 Ψ‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (bellComponent 0 Ψ)
  have h3 : Complex.re ⟪bellComponent 3 Ψ, bellComponent 3 Ψ⟫_ℂ = ‖bellComponent 3 Ψ‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (bellComponent 3 Ψ)
  rw [h0, h3]

/-- Stabilizer norm identity for `Z ⊗ Z`:
`‖Ψ - ((Z ⊗ Z) ⊗ I) Ψ‖² = 4 (‖w₂‖² + ‖w₃‖²)`. -/
theorem norm_sq_sub_pauliZ_pauliZ (Ψ : (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] W) :
    ‖Ψ - TensorProduct.map (TensorProduct.map pauliZ pauliZ)
          (LinearMap.id : W →ₗ[ℂ] W) Ψ‖ ^ 2 =
      4 * (‖bellComponent 2 Ψ‖ ^ 2 + ‖bellComponent 3 Ψ‖ ^ 2) := by
  have hdiff : Ψ - TensorProduct.map (TensorProduct.map pauliZ pauliZ)
      (LinearMap.id : W →ₗ[ℂ] W) Ψ =
      bellBasis 2 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 2 Ψ) +
        bellBasis 3 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 3 Ψ) := by
    conv_lhs => rw [bell_decomp Ψ]
    rw [Fin.sum_univ_four]
    simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, bellBasis_zero,
      bellBasis_one, bellBasis_two, bellBasis_three, pauliZ_tensor_pauliZ_bellPhiPlus,
      pauliZ_tensor_pauliZ_bellPhiMinus, pauliZ_tensor_pauliZ_bellPsiPlus,
      pauliZ_tensor_pauliZ_bellPsiMinus, TensorProduct.neg_tmul, TensorProduct.tmul_smul]
    module
  rw [hdiff]
  have horth : ⟪bellBasis 2 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 2 Ψ),
      bellBasis 3 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 3 Ψ)⟫_ℂ = 0 := by
    rw [TensorProduct.inner_tmul, inner_bellBasis]
    simp
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  simp only [TensorProduct.norm_tmul, bellBasis_two, bellBasis_three, norm_bellPsiPlus,
    norm_bellPsiMinus, one_mul, norm_smul, Complex.norm_ofNat]
  ring

/-- Stabilizer norm identity for `X ⊗ X`:
`‖Ψ - ((X ⊗ X) ⊗ I) Ψ‖² = 4 (‖w₁‖² + ‖w₃‖²)`. -/
theorem norm_sq_sub_pauliX_pauliX (Ψ : (Qubit ⊗[ℂ] Qubit) ⊗[ℂ] W) :
    ‖Ψ - TensorProduct.map (TensorProduct.map pauliX pauliX)
          (LinearMap.id : W →ₗ[ℂ] W) Ψ‖ ^ 2 =
      4 * (‖bellComponent 1 Ψ‖ ^ 2 + ‖bellComponent 3 Ψ‖ ^ 2) := by
  have hdiff : Ψ - TensorProduct.map (TensorProduct.map pauliX pauliX)
      (LinearMap.id : W →ₗ[ℂ] W) Ψ =
      bellBasis 1 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 1 Ψ) +
        bellBasis 3 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 3 Ψ) := by
    conv_lhs => rw [bell_decomp Ψ]
    rw [Fin.sum_univ_four]
    simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply, bellBasis_zero,
      bellBasis_one, bellBasis_two, bellBasis_three, pauliX_tensor_pauliX_bellPhiPlus,
      pauliX_tensor_pauliX_bellPhiMinus, pauliX_tensor_pauliX_bellPsiPlus,
      pauliX_tensor_pauliX_bellPsiMinus, TensorProduct.neg_tmul, TensorProduct.tmul_smul]
    module
  rw [hdiff]
  have horth : ⟪bellBasis 1 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 1 Ψ),
      bellBasis 3 ⊗ₜ[ℂ] ((2 : ℂ) • bellComponent 3 Ψ)⟫_ℂ = 0 := by
    rw [TensorProduct.inner_tmul, inner_bellBasis]
    simp
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  simp only [TensorProduct.norm_tmul, bellBasis_one, bellBasis_three, norm_bellPhiMinus,
    norm_bellPsiMinus, one_mul, norm_smul, Complex.norm_ofNat]
  ring

end BellDecomposition

/-! ### State extraction, operator extraction, and Theorem 3.1 (Robust CHSH Rigidity) -/

section MainTheorems

variable {H_A H_B : Type*} [NormedAddCommGroup H_A] [NormedAddCommGroup H_B]
  [InnerProductSpace ℂ H_A] [InnerProductSpace ℂ H_B]

private theorem norm_tensorMap_VA_right (S : CHSHStrategy H_A H_B)
    (T : H_B →ₗ[ℂ] Qubit ⊗[ℂ] H_B) :
    ‖TensorProduct.map (VA S.A0 S.A1) T S.psi‖ =
      ‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) T S.psi‖ := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have hcomp : TensorProduct.map (VA S.A0 S.A1) T S.psi =
      TensorProduct.map (VA S.A0 S.A1) (LinearMap.id : (Qubit ⊗[ℂ] H_B) →ₗ[ℂ] _)
        (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) T S.psi) := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [hcomp]
  exact norm_tensorMap_of_isometry (isometry_VA S.A0 S.A1) isometry_id _

private theorem norm_tensorMap_left_VB (S : CHSHStrategy H_A H_B)
    (T : H_A →ₗ[ℂ] Qubit ⊗[ℂ] H_A) :
    ‖TensorProduct.map T (VB S.B0 S.B1) S.psi‖ =
      ‖TensorProduct.map T (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi‖ := by
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hcomp : TensorProduct.map T (VB S.B0 S.B1) S.psi =
      TensorProduct.map (LinearMap.id : (Qubit ⊗[ℂ] H_A) →ₗ[ℂ] _) (VB S.B0 S.B1)
        (TensorProduct.map T (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi) := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
  rw [hcomp]
  exact norm_tensorMap_of_isometry isometry_id (isometry_VB S.B0 S.B1) _

/-- The normalized junk state `|Φ_junk⟩ ∈ H_A ⊗ H_B`: the normalized `|Φ⁺⟩`-component of
`extractedState S` when nonzero, and `S.psi` otherwise (ensuring `‖extractedJunk S‖ = 1`
unconditionally without any small-`ε` assumption). -/
noncomputable def extractedJunk (S : CHSHStrategy H_A H_B) : H_A ⊗[ℂ] H_B := by
  classical
  let w0 := bellComponent 0 (extractedState S)
  exact if w0 = 0 then S.psi else ((‖w0‖⁻¹ : ℝ) : ℂ) • w0

/-- `extractedJunk S` is always a unit vector (`‖|Φ_junk⟩‖ = 1`). -/
theorem norm_extractedJunk (S : CHSHStrategy H_A H_B) : ‖extractedJunk S‖ = 1 := by
  classical
  unfold extractedJunk
  dsimp only
  split_ifs with h0
  · exact S.psi_norm
  · have hpos : 0 < ‖bellComponent 0 (extractedState S)‖ := norm_pos_iff.mpr h0
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

/-- Universal distance bound for the normalized junk state:
`‖|Ψ⟩ - |Φ⁺⟩ ⊗ |Φ_junk⟩‖² ≤ 2 (1 - ‖w₀‖²)`. -/
theorem norm_sq_extractedState_sub_junk_le (S : CHSHStrategy H_A H_B) :
    ‖extractedState S - bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ ^ 2 ≤
      2 * (1 - ‖bellComponent 0 (extractedState S)‖ ^ 2) := by
  classical
  set Ψ := extractedState S
  set w0 := bellComponent 0 Ψ
  have hΨ : ‖Ψ‖ = 1 := norm_extractedState S
  have hjunk : ‖bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ = 1 := by
    rw [TensorProduct.norm_tmul, norm_bellPhiPlus, norm_extractedJunk, one_mul]
  have hw0_le : ‖w0‖ ≤ 1 := by
    have hparseval := norm_sq_bell_decomp Ψ
    rw [hΨ, one_pow, Fin.sum_univ_four] at hparseval
    have hsq : ‖w0‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖bellComponent 1 Ψ‖, sq_nonneg ‖bellComponent 2 Ψ‖,
        sq_nonneg ‖bellComponent 3 Ψ‖]
    nlinarith [norm_nonneg w0]
  have hinner : Complex.re ⟪Ψ, bellPhiPlus ⊗ₜ[ℂ] extractedJunk S⟫_ℂ = ‖w0‖ := by
    rw [← bellBasis_zero, inner_bellBasis_tmul]
    unfold extractedJunk
    dsimp only
    split_ifs with h0
    · simp [show w0 = 0 from h0, show bellComponent 0 Ψ = 0 from h0]
    · have hpos : 0 < ‖w0‖ := norm_pos_iff.mpr h0
      rw [inner_smul_right, Complex.re_ofReal_mul]
      have hself : Complex.re ⟪w0, w0⟫_ℂ = ‖w0‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) w0
      rw [hself, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [norm_sub_sq (𝕜 := ℂ), hΨ, hjunk, RCLike.re_to_complex, hinner]
  nlinarith [norm_nonneg w0, hw0_le]

/-- Section 4 explicit state extraction bound (`main.tex`, Section 4):
`‖|Ψ⟩ - |Φ⁺⟩ ⊗ |Φ_junk⟩‖ ≤ √(δ(ε) / √2)`. -/
theorem state_extraction_explicit {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖extractedState S - bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ ≤
      Real.sqrt (delta ε / Real.sqrt 2) := by
  have hK := chsh_to_K_expectation hBias
  dsimp only at hK
  rw [← extractedState_eq S] at hK
  have hspec := re_inner_canonicalK_rTensor (extractedState S)
  have hcomp : 1 - ‖bellComponent 0 (extractedState S)‖ ^ 2 ≤ delta ε / (2 * Real.sqrt 2) := by
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    rw [le_div_iff₀ hpos]
    have h3 : 0 ≤ 2 * Real.sqrt 2 * ‖bellComponent 3 (extractedState S)‖ ^ 2 := by positivity
    linarith
  have hsq : ‖extractedState S - bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ ^ 2 ≤
      delta ε / Real.sqrt 2 := by
    calc
      ‖extractedState S - bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ ^ 2
        ≤ 2 * (1 - ‖bellComponent 0 (extractedState S)‖ ^ 2) :=
          norm_sq_extractedState_sub_junk_le S
      _ ≤ 2 * (delta ε / (2 * Real.sqrt 2)) := by linarith
      _ = delta ε / Real.sqrt 2 := by field_simp
  exact Real.le_sqrt_of_sq_le hsq

/-- Sharp `Z ⊗ Z` stabilizer bound:
`‖|Ψ⟩ - ((Z ⊗ Z) ⊗ I) |Ψ⟩‖ ≤ (2 + 1/√2) √(√2 ε)`. -/
theorem norm_extractedState_sub_pauliZ_pauliZ_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖extractedState S -
        TensorProduct.map (TensorProduct.map pauliZ pauliZ)
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (extractedState S)‖ ≤
      (2 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have : IsBinaryObservable pauliZ := isBinaryObservable_pauliZ
  have hZI_bin : IsBinaryObservable
      (TensorProduct.map (TensorProduct.map pauliZ (LinearMap.id : Qubit →ₗ[ℂ] Qubit))
        (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B))) :=
    have : IsBinaryObservable (TensorProduct.map pauliZ (LinearMap.id : Qubit →ₗ[ℂ] Qubit)) :=
      IsBinaryObservable.rTensor pauliZ
    IsBinaryObservable.rTensor _
  set Ψ := extractedState S
  set V_A := VA S.A0 S.A1
  set V_B := VB S.B0 S.B1
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  -- Apply the isometry `(Z ⊗ I) ⊗ I` to transform `Ψ - ((Z ⊗ Z) ⊗ I) Ψ` into
  -- `((Z ⊗ I) ⊗ I) Ψ - ((I ⊗ Z) ⊗ I) Ψ`.
  have hisom : ‖Ψ - TensorProduct.map (TensorProduct.map pauliZ pauliZ) LinearMap.id Ψ‖ =
      ‖TensorProduct.map (TensorProduct.map pauliZ LinearMap.id) LinearMap.id Ψ -
        TensorProduct.map (TensorProduct.map LinearMap.id pauliZ) LinearMap.id Ψ‖ := by
    rw [← IsBinaryObservable.norm_map
      (TensorProduct.map (TensorProduct.map pauliZ LinearMap.id)
        (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)))]
    congr 1
    rw [map_sub, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
      ← TensorProduct.map_comp, isBinaryObservable_pauliZ.sq_one, LinearMap.id_comp]
  rw [hisom]
  have hLeft : TensorProduct.map (TensorProduct.map pauliZ LinearMap.id) LinearMap.id Ψ =
      regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) := by
    rw [show Ψ = regSwap (TensorProduct.map V_A V_B S.psi) from extractedState_eq S,
      tensorMap_regSwap]
    congr 1
    rw [applyAlice_eq, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, pauliZ_intertwine_VA, TensorProduct.map_id,
      LinearMap.id_comp, LinearMap.comp_id]
  have hH_exact : TensorProduct.map (TensorProduct.map LinearMap.id hadamard) LinearMap.id Ψ =
      regSwap (TensorProduct.map V_A V_B (applyBob S.B0 S.psi)) := by
    rw [show Ψ = regSwap (TensorProduct.map V_A V_B S.psi) from extractedState_eq S,
      tensorMap_regSwap]
    congr 1
    rw [applyBob_eq, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hadamard_intertwine_VB, TensorProduct.map_id,
      LinearMap.id_comp, LinearMap.comp_id]
  have hRight_diff :
      TensorProduct.map (TensorProduct.map LinearMap.id pauliZ) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi + applyBob S.B1 S.psi))) =
      c • regSwap (TensorProduct.map V_A
        (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi) := by
    have hZ : TensorProduct.map (TensorProduct.map LinearMap.id pauliZ) LinearMap.id Ψ =
        c • (TensorProduct.map (TensorProduct.map LinearMap.id hadamard) LinearMap.id Ψ +
          TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id Ψ) := by
      rw [← pauliZ_eq_hadamard_add]
      simp only [tensorMap_smul_right, tensorMap_smul_left,
        TensorProduct.map_add_right, TensorProduct.map_add_left,
        LinearMap.smul_apply, LinearMap.add_apply, c]
    rw [hZ, hH_exact]
    have hHp : TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) =
        regSwap (TensorProduct.map V_A
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi) := by
      rw [show Ψ = regSwap (TensorProduct.map V_A V_B S.psi) from extractedState_eq S,
        tensorMap_regSwap, ← map_sub]
      congr 1
      rw [tensorMap_sub_right, LinearMap.sub_apply]
      congr 1
      · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, TensorProduct.map_id,
          LinearMap.id_comp]
      · rw [applyBob_eq, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [map_smul, map_smul, map_add, map_add, ← smul_sub]
    congr 1
    rw [← hHp]
    abel
  have hnorm_e0 :
      ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
        regSwap (TensorProduct.map V_A V_B
          (c • (applyBob S.B0 S.psi + applyBob S.B1 S.psi)))‖ ≤
      Real.sqrt (Real.sqrt 2 * ε) := by
    rw [← map_sub, norm_regSwap, ← map_sub,
      norm_tensorMap_of_isometry (isometry_VA S.A0 S.A1) (isometry_VB S.B0 S.B1)]
    have hsos := chsh_sos_alice hBias
    exact Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg ‖applyAlice S.A1 S.psi -
        c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi)‖])
  have hnorm_b1 :
      ‖c • regSwap (TensorProduct.map V_A
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi)‖ ≤
        (1 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by
    rw [norm_smul, norm_regSwap]
    have hc : ‖c‖ = (Real.sqrt 2)⁻¹ := by
      rw [show c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hc, norm_tensorMap_VA_right]
    have hb := norm_hadamardPrime_intertwine_VB_sharp hBias
    have hcoeff : (Real.sqrt 2)⁻¹ * (1 + Real.sqrt 2) = 1 + (Real.sqrt 2)⁻¹ := by
      rw [mul_add, mul_one, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), add_comm]
    calc
      (Real.sqrt 2)⁻¹ * ‖TensorProduct.map LinearMap.id
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi‖
        ≤ (Real.sqrt 2)⁻¹ * ((1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by
          rw [← mul_assoc, hcoeff]
  rw [hLeft]
  have heq : regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
      TensorProduct.map (TensorProduct.map LinearMap.id pauliZ) LinearMap.id Ψ =
      (regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
        regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi + applyBob S.B1 S.psi)))) -
      (TensorProduct.map (TensorProduct.map LinearMap.id pauliZ) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi + applyBob S.B1 S.psi)))) := by
    abel
  rw [heq, hRight_diff]
  have htri := norm_sub_le
    (regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
      regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi + applyBob S.B1 S.psi))))
    (c • regSwap (TensorProduct.map V_A
      (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi))
  linarith

/-- Sharp `X ⊗ X` stabilizer bound:
`‖|Ψ⟩ - ((X ⊗ X) ⊗ I) |Ψ⟩‖ ≤ (3 + 3 / √2) √(√2 ε)`. -/
theorem norm_extractedState_sub_pauliX_pauliX_le {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖extractedState S -
        TensorProduct.map (TensorProduct.map pauliX pauliX)
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (extractedState S)‖ ≤
      (3 + 3 * (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have : IsBinaryObservable pauliX := isBinaryObservable_pauliX
  have hXI_bin : IsBinaryObservable
      (TensorProduct.map (TensorProduct.map pauliX (LinearMap.id : Qubit →ₗ[ℂ] Qubit))
        (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B))) :=
    have : IsBinaryObservable (TensorProduct.map pauliX (LinearMap.id : Qubit →ₗ[ℂ] Qubit)) :=
      IsBinaryObservable.rTensor pauliX
    IsBinaryObservable.rTensor _
  set Ψ := extractedState S
  set V_A := VA S.A0 S.A1
  set V_B := VB S.B0 S.B1
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hisom : ‖Ψ - TensorProduct.map (TensorProduct.map pauliX pauliX) LinearMap.id Ψ‖ =
      ‖TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id Ψ -
        TensorProduct.map (TensorProduct.map LinearMap.id pauliX) LinearMap.id Ψ‖ := by
    rw [← IsBinaryObservable.norm_map
      (TensorProduct.map (TensorProduct.map pauliX LinearMap.id)
        (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)))]
    congr 1
    rw [map_sub, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
      ← TensorProduct.map_comp, isBinaryObservable_pauliX.sq_one, LinearMap.id_comp]
  rw [hisom]
  have hLeft_diff :
      TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) =
      regSwap (TensorProduct.map
        (TensorProduct.map pauliX LinearMap.id ∘ₗ V_A - V_A ∘ₗ S.A1) V_B S.psi) := by
    rw [show Ψ = regSwap (TensorProduct.map V_A V_B S.psi) from extractedState_eq S,
      tensorMap_regSwap, ← map_sub]
    congr 1
    rw [tensorMap_sub_left, LinearMap.sub_apply]
    congr 1
    · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, TensorProduct.map_id,
        LinearMap.id_comp]
    · rw [applyAlice_eq, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  have hH_exact : TensorProduct.map (TensorProduct.map LinearMap.id hadamard) LinearMap.id Ψ =
      regSwap (TensorProduct.map V_A V_B (applyBob S.B0 S.psi)) := by
    rw [show Ψ = regSwap (TensorProduct.map V_A V_B S.psi) from extractedState_eq S,
      tensorMap_regSwap]
    congr 1
    rw [applyBob_eq, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hadamard_intertwine_VB, TensorProduct.map_id,
      LinearMap.id_comp, LinearMap.comp_id]
  have hRight_diff :
      TensorProduct.map (TensorProduct.map LinearMap.id pauliX) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi))) =
      -(c • regSwap (TensorProduct.map V_A
        (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi)) := by
    have hX : TensorProduct.map (TensorProduct.map LinearMap.id pauliX) LinearMap.id Ψ =
        c • (TensorProduct.map (TensorProduct.map LinearMap.id hadamard) LinearMap.id Ψ -
          TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id Ψ) := by
      rw [← pauliX_eq_hadamard_sub]
      simp only [tensorMap_smul_right, tensorMap_smul_left,
        tensorMap_sub_right, tensorMap_sub_left,
        LinearMap.smul_apply, LinearMap.sub_apply, c]
    rw [hX, hH_exact]
    have hHp : TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) =
        regSwap (TensorProduct.map V_A
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi) := by
      rw [show Ψ = regSwap (TensorProduct.map V_A V_B S.psi) from extractedState_eq S,
        tensorMap_regSwap, ← map_sub]
      congr 1
      rw [tensorMap_sub_right, LinearMap.sub_apply]
      congr 1
      · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, TensorProduct.map_id,
          LinearMap.id_comp]
      · rw [applyBob_eq, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [map_smul, map_smul, map_sub, map_sub, ← smul_sub, ← smul_neg]
    congr 1
    rw [← hHp]
    abel
  have hnorm_a1 :
      ‖regSwap (TensorProduct.map
        (TensorProduct.map pauliX LinearMap.id ∘ₗ V_A - V_A ∘ₗ S.A1) V_B S.psi)‖ ≤
      (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) := by
    rw [norm_regSwap, norm_tensorMap_left_VB]
    exact norm_pauliX_intertwine_VA_sharp hBias
  have hnorm_e1 :
      ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
        regSwap (TensorProduct.map V_A V_B
          (c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi)))‖ ≤
      Real.sqrt (Real.sqrt 2 * ε) := by
    rw [← map_sub, norm_regSwap, ← map_sub,
      norm_tensorMap_of_isometry (isometry_VA S.A0 S.A1) (isometry_VB S.B0 S.B1)]
    have hsos := chsh_sos_alice hBias
    exact Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg ‖applyAlice S.A0 S.psi -
        c • (applyBob S.B0 S.psi + applyBob S.B1 S.psi)‖])
  have hnorm_b1 :
      ‖-(c • regSwap (TensorProduct.map V_A
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi))‖ ≤
        (1 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by
    rw [norm_neg, norm_smul, norm_regSwap]
    have hc : ‖c‖ = (Real.sqrt 2)⁻¹ := by
      rw [show c = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hc, norm_tensorMap_VA_right]
    have hb := norm_hadamardPrime_intertwine_VB_sharp hBias
    have hcoeff : (Real.sqrt 2)⁻¹ * (1 + Real.sqrt 2) = 1 + (Real.sqrt 2)⁻¹ := by
      rw [mul_add, mul_one, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), add_comm]
    calc
      (Real.sqrt 2)⁻¹ * ‖TensorProduct.map LinearMap.id
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi‖
        ≤ (Real.sqrt 2)⁻¹ * ((1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (1 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by
          rw [← mul_assoc, hcoeff]
  have heq :
      TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id Ψ -
        TensorProduct.map (TensorProduct.map LinearMap.id pauliX) LinearMap.id Ψ =
      (TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi))) +
      (regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
        regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi)))) -
      (TensorProduct.map (TensorProduct.map LinearMap.id pauliX) LinearMap.id Ψ -
        regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi)))) := by
    abel
  rw [heq, hLeft_diff, hRight_diff]
  have htri1 := norm_sub_le
    (regSwap (TensorProduct.map
        (TensorProduct.map pauliX LinearMap.id ∘ₗ V_A - V_A ∘ₗ S.A1) V_B S.psi) +
      (regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
        regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi)))))
    (-(c • regSwap (TensorProduct.map V_A
      (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi)))
  have htri2 := norm_add_le
    (regSwap (TensorProduct.map
      (TensorProduct.map pauliX LinearMap.id ∘ₗ V_A - V_A ∘ₗ S.A1) V_B S.psi))
    (regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
      regSwap (TensorProduct.map V_A V_B (c • (applyBob S.B0 S.psi - applyBob S.B1 S.psi))))
  have hsqrt : Real.sqrt 2 = 2 * (Real.sqrt 2)⁻¹ := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hcoeff : (1 + Real.sqrt 2) + 1 + (1 + (Real.sqrt 2)⁻¹) = 3 + 3 * (Real.sqrt 2)⁻¹ := by
    linarith
  have hsum : (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) +
      Real.sqrt (Real.sqrt 2 * ε) +
      (1 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) =
      (3 + 3 * (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by
    calc
      (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) +
          Real.sqrt (Real.sqrt 2 * ε) +
          (1 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε)
        = ((1 + Real.sqrt 2) + 1 + (1 + (Real.sqrt 2)⁻¹)) * Real.sqrt (Real.sqrt 2 * ε) := by
          ring
      _ = (3 + 3 * (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε) := by rw [hcoeff]
  linarith

/-- Sharp `O(√ε)` state extraction bound (`main.tex`, Theorem 3.1):
`‖|Ψ⟩ - |Φ⁺⟩ ⊗ |Φ_junk⟩‖ ≤ 5 √ε`. -/
theorem state_extraction_sharp {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ‖extractedState S - bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ ≤ 5 * Real.sqrt ε := by
  have hε : 0 ≤ ε := nonneg_of_chshBias_ge hBias
  set Ψ := extractedState S
  have hZ := norm_extractedState_sub_pauliZ_pauliZ_le hBias
  have hX := norm_extractedState_sub_pauliX_pauliX_le hBias
  have hZsq : 4 * (‖bellComponent 2 Ψ‖ ^ 2 + ‖bellComponent 3 Ψ‖ ^ 2) ≤
      ((2 + (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε)) ^ 2 := by
    rw [← norm_sq_sub_pauliZ_pauliZ]
    nlinarith [norm_nonneg (Ψ - TensorProduct.map (TensorProduct.map pauliZ pauliZ) LinearMap.id Ψ),
      Real.sqrt_nonneg 2, inv_nonneg.mpr (Real.sqrt_nonneg 2),
      Real.sqrt_nonneg (Real.sqrt 2 * ε)]
  have hXsq : 4 * (‖bellComponent 1 Ψ‖ ^ 2 + ‖bellComponent 3 Ψ‖ ^ 2) ≤
      ((3 + 3 * (Real.sqrt 2)⁻¹) * Real.sqrt (Real.sqrt 2 * ε)) ^ 2 := by
    rw [← norm_sq_sub_pauliX_pauliX]
    nlinarith [norm_nonneg (Ψ - TensorProduct.map (TensorProduct.map pauliX pauliX) LinearMap.id Ψ),
      Real.sqrt_nonneg 2, inv_nonneg.mpr (Real.sqrt_nonneg 2),
      Real.sqrt_nonneg (Real.sqrt 2 * ε)]
  have hparseval : 1 - ‖bellComponent 0 Ψ‖ ^ 2 =
      ‖bellComponent 1 Ψ‖ ^ 2 + ‖bellComponent 2 Ψ‖ ^ 2 + ‖bellComponent 3 Ψ‖ ^ 2 := by
    have hp := norm_sq_bell_decomp Ψ
    rw [norm_extractedState, one_pow, Fin.sum_univ_four] at hp
    linarith
  have hconst : ((2 + (Real.sqrt 2)⁻¹) ^ 2 + (3 + 3 * (Real.sqrt 2)⁻¹) ^ 2) *
      (Real.sqrt 2 / 2) ≤ 25 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hinv2 : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 :=
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)
    have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, hsq2]
    have h1 : ((2 + (Real.sqrt 2)⁻¹) ^ 2 + (3 + 3 * (Real.sqrt 2)⁻¹) ^ 2) *
        (Real.sqrt 2 / 2) = 11 + 9 * Real.sqrt 2 := by
      have hmid : (2 + (Real.sqrt 2)⁻¹) ^ 2 + (3 + 3 * (Real.sqrt 2)⁻¹) ^ 2 =
          18 + 22 * (Real.sqrt 2)⁻¹ := by
        nlinarith [hinv_sq]
      rw [hmid]
      nlinarith [hinv2]
    rw [h1]
    have hbound : 9 * Real.sqrt 2 ≤ 14 := by
      nlinarith [Real.sqrt_nonneg 2, hsq2]
    linarith
  have hsq : ‖Ψ - bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ ^ 2 ≤ (5 * Real.sqrt ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hε]
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hZsq hXsq
    have h3 : 0 ≤ ‖bellComponent 3 Ψ‖ ^ 2 := sq_nonneg _
    have hstep : 2 * (1 - ‖bellComponent 0 Ψ‖ ^ 2) ≤
        ((2 + (Real.sqrt 2)⁻¹) ^ 2 + (3 + 3 * (Real.sqrt 2)⁻¹) ^ 2) *
          (Real.sqrt 2 / 2) * ε := by
      linarith
    have hle25 : ((2 + (Real.sqrt 2)⁻¹) ^ 2 + (3 + 3 * (Real.sqrt 2)⁻¹) ^ 2) *
        (Real.sqrt 2 / 2) * ε ≤ 25 * ε :=
      mul_le_mul_of_nonneg_right hconst hε
    linarith [norm_sq_extractedState_sub_junk_le S]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem operator_extraction_aux {S : CHSHStrategy H_A H_B}
    {errState errA1 errB1 : ℝ}
    (hState : ‖extractedState S - bellPhiPlus ⊗ₜ[ℂ] extractedJunk S‖ ≤ errState)
    (hA1 : ‖TensorProduct.map
        (TensorProduct.map pauliX (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ VA S.A0 S.A1 -
          VA S.A0 S.A1 ∘ₗ S.A1)
        (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi‖ ≤ errA1)
    (hB1 : ‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
        (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ VB S.B0 S.B1 -
          VB S.B0 S.B1 ∘ₗ S.B1) S.psi‖ ≤ errB1) :
    let V_A := VA S.A0 S.A1
    let V_B := VB S.B0 S.B1
    let junk := extractedJunk S
    ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
        (TensorProduct.map pauliZ LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤ errState ∧
    ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
        (TensorProduct.map pauliX LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤ errA1 + errState ∧
    ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B0 S.psi)) -
        (TensorProduct.map LinearMap.id hadamard bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤ errState ∧
    ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
        (TensorProduct.map LinearMap.id hadamardPrime bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
      errB1 + errState := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have : IsBinaryObservable pauliZ := isBinaryObservable_pauliZ
  have : IsBinaryObservable pauliX := isBinaryObservable_pauliX
  have : IsBinaryObservable hadamard := isBinaryObservable_hadamard
  have : IsBinaryObservable hadamardPrime := isBinaryObservable_hadamardPrime
  intro V_A V_B junk
  have hOpNorm : ∀ (O_A O_B : Qubit →ₗ[ℂ] Qubit)
      [IsBinaryObservable O_A] [IsBinaryObservable O_B],
      ‖TensorProduct.map (TensorProduct.map O_A O_B)
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (extractedState S) -
        (TensorProduct.map O_A O_B bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤ errState := by
    intro O_A O_B _ _
    have hbin1 : IsBinaryObservable (TensorProduct.map O_A O_B) :=
      IsBinaryObservable.tensorMap O_A O_B
    have hbin2 : IsBinaryObservable
        (TensorProduct.map (TensorProduct.map O_A O_B)
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B))) :=
      IsBinaryObservable.rTensor _
    have heq : TensorProduct.map (TensorProduct.map O_A O_B)
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (extractedState S) -
        (TensorProduct.map O_A O_B bellPhiPlus) ⊗ₜ[ℂ] junk =
        TensorProduct.map (TensorProduct.map O_A O_B)
          (LinearMap.id : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B))
          (extractedState S - bellPhiPlus ⊗ₜ[ℂ] junk) := by
      rw [map_sub, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [heq, IsBinaryObservable.norm_map]
    exact hState
  have hIdBin : IsBinaryObservable (LinearMap.id : Qubit →ₗ[ℂ] Qubit) := IsBinaryObservable.id
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Alice A₀ (exact intertwining)
    have hA0eq : regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) =
        TensorProduct.map (TensorProduct.map pauliZ LinearMap.id) LinearMap.id
          (extractedState S) := by
      rw [extractedState_eq, tensorMap_regSwap]
      congr 1
      rw [applyAlice_eq, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        ← TensorProduct.map_comp, pauliZ_intertwine_VA, TensorProduct.map_id,
        LinearMap.id_comp, LinearMap.comp_id]
    rw [hA0eq]
    exact hOpNorm pauliZ LinearMap.id
  · -- Alice A₁ (approximate intertwining + triangle inequality)
    have hdiff : regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
        TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id
          (extractedState S) =
        -(regSwap (TensorProduct.map
          (TensorProduct.map pauliX LinearMap.id ∘ₗ V_A - V_A ∘ₗ S.A1) V_B S.psi)) := by
      rw [extractedState_eq, tensorMap_regSwap, ← map_sub, ← map_neg]
      congr 1
      rw [tensorMap_sub_left, LinearMap.sub_apply, neg_sub]
      congr 1
      · rw [applyAlice_eq, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
      · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, TensorProduct.map_id,
          LinearMap.id_comp]
    have hn1 : ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
        TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id
          (extractedState S)‖ ≤ errA1 := by
      rw [hdiff, norm_neg, norm_regSwap, norm_tensorMap_left_VB]
      exact hA1
    have hn2 := hOpNorm pauliX LinearMap.id
    calc
      ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
          (TensorProduct.map pauliX LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖
        = ‖(regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
            TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id
              (extractedState S)) +
          (TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id
            (extractedState S) -
            (TensorProduct.map pauliX LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk)‖ := by
          congr 1; abel
      _ ≤ ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
            TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id
              (extractedState S)‖ +
          ‖TensorProduct.map (TensorProduct.map pauliX LinearMap.id) LinearMap.id
            (extractedState S) -
            (TensorProduct.map pauliX LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ :=
          norm_add_le _ _
      _ ≤ errA1 + errState := add_le_add hn1 hn2
  · -- Bob B₀ (exact intertwining)
    have hB0eq : regSwap (TensorProduct.map V_A V_B (applyBob S.B0 S.psi)) =
        TensorProduct.map (TensorProduct.map LinearMap.id hadamard) LinearMap.id
          (extractedState S) := by
      rw [extractedState_eq, tensorMap_regSwap]
      congr 1
      rw [applyBob_eq, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        ← TensorProduct.map_comp, hadamard_intertwine_VB, TensorProduct.map_id,
        LinearMap.id_comp, LinearMap.comp_id]
    rw [hB0eq]
    exact hOpNorm LinearMap.id hadamard
  · -- Bob B₁ (approximate intertwining + triangle inequality)
    have hdiff : regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
        TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id
          (extractedState S) =
        -(regSwap (TensorProduct.map V_A
          (TensorProduct.map hadamardPrime LinearMap.id ∘ₗ V_B - V_B ∘ₗ S.B1) S.psi)) := by
      rw [extractedState_eq, tensorMap_regSwap, ← map_sub, ← map_neg]
      congr 1
      rw [tensorMap_sub_right, LinearMap.sub_apply, neg_sub]
      congr 1
      · rw [applyBob_eq, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
      · rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, TensorProduct.map_id,
          LinearMap.id_comp]
    have hn1 : ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
        TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id
          (extractedState S)‖ ≤ errB1 := by
      rw [hdiff, norm_neg, norm_regSwap, norm_tensorMap_VA_right]
      exact hB1
    have hn2 := hOpNorm LinearMap.id hadamardPrime
    calc
      ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
          (TensorProduct.map LinearMap.id hadamardPrime bellPhiPlus) ⊗ₜ[ℂ] junk‖
        = ‖(regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
            TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id
              (extractedState S)) +
          (TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id
            (extractedState S) -
            (TensorProduct.map LinearMap.id hadamardPrime bellPhiPlus) ⊗ₜ[ℂ] junk)‖ := by
          congr 1; abel
      _ ≤ ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
            TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id
              (extractedState S)‖ +
          ‖TensorProduct.map (TensorProduct.map LinearMap.id hadamardPrime) LinearMap.id
            (extractedState S) -
            (TensorProduct.map LinearMap.id hadamardPrime bellPhiPlus) ⊗ₜ[ℂ] junk‖ :=
          norm_add_le _ _
      _ ≤ errB1 + errState := add_le_add hn1 hn2

/-- Unified robust CHSH rigidity with the explicit Section 4–5 bounds
`√(δ(ε) / √2)` and `√(c ε) + √(δ(ε) / √2)` (`main.tex`, Sections 4–5). -/
theorem robust_chsh_rigidity_explicit {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ∃ V_A : H_A →ₗ[ℂ] (Qubit ⊗[ℂ] H_A),
      ∃ V_B : H_B →ₗ[ℂ] (Qubit ⊗[ℂ] H_B),
      ∃ junk : H_A ⊗[ℂ] H_B,
        Isometry V_A ∧
        Isometry V_B ∧
        ‖junk‖ = 1 ∧
        ‖regSwap (TensorProduct.map V_A V_B S.psi) - bellPhiPlus ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (delta ε / Real.sqrt 2) ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
            (TensorProduct.map pauliZ LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (delta ε / Real.sqrt 2) ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
            (TensorProduct.map pauliX LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (cConst * ε) + Real.sqrt (delta ε / Real.sqrt 2) ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B0 S.psi)) -
            (TensorProduct.map LinearMap.id hadamard bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (delta ε / Real.sqrt 2) ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
            (TensorProduct.map LinearMap.id hadamardPrime bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (cConst * ε) + Real.sqrt (delta ε / Real.sqrt 2) := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hState := state_extraction_explicit hBias
  have hA1 := norm_pauliX_intertwine_VA_le hBias
  have hB1 := norm_hadamardPrime_intertwine_VB_le hBias
  obtain ⟨hOpA0, hOpA1, hOpB0, hOpB1⟩ := operator_extraction_aux hState hA1 hB1
  exact ⟨VA S.A0 S.A1, VB S.B0 S.B1, extractedJunk S,
    isometry_VA S.A0 S.A1, isometry_VB S.B0 S.B1, norm_extractedJunk S,
    by rwa [← extractedState_eq S], hOpA0, hOpA1, hOpB0, hOpB1⟩

/-- Packaged Alice-side operator extraction theorem (`main.tex`, Section 5,
`Alice_operator_extraction`). -/
theorem alice_operator_extraction {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ∃ V_A : H_A →ₗ[ℂ] (Qubit ⊗[ℂ] H_A),
      ∃ V_B : H_B →ₗ[ℂ] (Qubit ⊗[ℂ] H_B),
      ∃ junk : H_A ⊗[ℂ] H_B,
        Isometry V_A ∧
        Isometry V_B ∧
        ‖junk‖ = 1 ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
            (TensorProduct.map pauliZ LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (delta ε / Real.sqrt 2) ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
            (TensorProduct.map pauliX LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (cConst * ε) + Real.sqrt (delta ε / Real.sqrt 2) := by
  obtain ⟨V_A, V_B, junk, hVA, hVB, hj, _, hA0, hA1, _, _⟩ :=
    robust_chsh_rigidity_explicit hBias
  exact ⟨V_A, V_B, junk, hVA, hVB, hj, hA0, hA1⟩

/-- Packaged Bob-side operator extraction theorem (`main.tex`, Section 5,
`Bob_operator_extraction`). -/
theorem bob_operator_extraction {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ∃ V_A : H_A →ₗ[ℂ] (Qubit ⊗[ℂ] H_A),
      ∃ V_B : H_B →ₗ[ℂ] (Qubit ⊗[ℂ] H_B),
      ∃ junk : H_A ⊗[ℂ] H_B,
        Isometry V_A ∧
        Isometry V_B ∧
        ‖junk‖ = 1 ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B0 S.psi)) -
            (TensorProduct.map LinearMap.id hadamard bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (delta ε / Real.sqrt 2) ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
            (TensorProduct.map LinearMap.id hadamardPrime bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          Real.sqrt (cConst * ε) + Real.sqrt (delta ε / Real.sqrt 2) := by
  obtain ⟨V_A, V_B, junk, hVA, hVB, hj, _, _, _, hB0, hB1⟩ :=
    robust_chsh_rigidity_explicit hBias
  exact ⟨V_A, V_B, junk, hVA, hVB, hj, hB0, hB1⟩

private theorem intertwine_const_le_four {ε : ℝ} (hε : 0 ≤ ε) :
    (1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε) ≤ 4 * Real.sqrt ε := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq : ((1 + Real.sqrt 2) * Real.sqrt (Real.sqrt 2 * ε)) ^ 2 ≤ (4 * Real.sqrt ε) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hε]
    have hconst : (1 + Real.sqrt 2) ^ 2 * Real.sqrt 2 ≤ 16 := by
      have h1 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith
      rw [h1]
      have h2 : 3 * Real.sqrt 2 ≤ 12 := by nlinarith [Real.sqrt_nonneg 2, hsq2]
      nlinarith [hsq2]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Theorem 3.1 (Robust CHSH rigidity, `main.tex`, `thm:robust-chsh-rigidity`)**:
For any bipartite CHSH strategy `S = (|ψ⟩, A₀, A₁, B₀, B₁)` on arbitrary complex inner product
spaces `H_A, H_B` with bias `β(S) ≥ 2√2 - ε`, there exist local isometries
`V_A : H_A → ℂ² ⊗ H_A`, `V_B : H_B → ℂ² ⊗ H_B` and a normalized junk state
`|Φ_junk⟩ ∈ H_A ⊗ H_B` (`‖|Φ_junk⟩‖ = 1`) satisfying all five `O(√ε)` state- and
operator-extraction bounds simultaneously (with explicit uniform constants `5 √ε` and `9 √ε`,
valid for all `ε` without any small-`ε` restriction). -/
theorem robust_chsh_rigidity {S : CHSHStrategy H_A H_B} {ε : ℝ}
    (hBias : chshBias S ≥ 2 * Real.sqrt 2 - ε) :
    ∃ V_A : H_A →ₗ[ℂ] (Qubit ⊗[ℂ] H_A),
      ∃ V_B : H_B →ₗ[ℂ] (Qubit ⊗[ℂ] H_B),
      ∃ junk : H_A ⊗[ℂ] H_B,
        Isometry V_A ∧
        Isometry V_B ∧
        ‖junk‖ = 1 ∧
        ‖regSwap (TensorProduct.map V_A V_B S.psi) - bellPhiPlus ⊗ₜ[ℂ] junk‖ ≤
          5 * Real.sqrt ε ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A0 S.psi)) -
            (TensorProduct.map pauliZ LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          5 * Real.sqrt ε ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyAlice S.A1 S.psi)) -
            (TensorProduct.map pauliX LinearMap.id bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          9 * Real.sqrt ε ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B0 S.psi)) -
            (TensorProduct.map LinearMap.id hadamard bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          5 * Real.sqrt ε ∧
        ‖regSwap (TensorProduct.map V_A V_B (applyBob S.B1 S.psi)) -
            (TensorProduct.map LinearMap.id hadamardPrime bellPhiPlus) ⊗ₜ[ℂ] junk‖ ≤
          9 * Real.sqrt ε := by
  have : IsBinaryObservable S.A0 := S.A0_bin
  have : IsBinaryObservable S.A1 := S.A1_bin
  have : IsBinaryObservable S.B0 := S.B0_bin
  have : IsBinaryObservable S.B1 := S.B1_bin
  have hε : 0 ≤ ε := nonneg_of_chshBias_ge hBias
  have hState := state_extraction_sharp hBias
  have hA1 : ‖TensorProduct.map
      (TensorProduct.map pauliX (LinearMap.id : H_A →ₗ[ℂ] H_A) ∘ₗ VA S.A0 S.A1 -
        VA S.A0 S.A1 ∘ₗ S.A1)
      (LinearMap.id : H_B →ₗ[ℂ] H_B) S.psi‖ ≤ 4 * Real.sqrt ε :=
    (norm_pauliX_intertwine_VA_sharp hBias).trans (intertwine_const_le_four hε)
  have hB1 : ‖TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A)
      (TensorProduct.map hadamardPrime (LinearMap.id : H_B →ₗ[ℂ] H_B) ∘ₗ VB S.B0 S.B1 -
        VB S.B0 S.B1 ∘ₗ S.B1) S.psi‖ ≤ 4 * Real.sqrt ε :=
    (norm_hadamardPrime_intertwine_VB_sharp hBias).trans (intertwine_const_le_four hε)
  obtain ⟨hOpA0, hOpA1, hOpB0, hOpB1⟩ := operator_extraction_aux hState hA1 hB1
  refine ⟨VA S.A0 S.A1, VB S.B0 S.B1, extractedJunk S,
    isometry_VA S.A0 S.A1, isometry_VB S.B0 S.B1, norm_extractedJunk S,
    by rwa [← extractedState_eq S], hOpA0, ?_, hOpB0, ?_⟩
  · linarith
  · linarith

/-! ### Concrete non-degenerate non-vacuity witnesses -/

/-- Intended-domain non-vacuity witness at `ε = 0`: the canonical two-qubit EPR strategy
satisfies the hypotheses of `robust_chsh_rigidity` on `Qubit ⊗ Qubit` with `ε = 0` and exact
zero extraction error. -/
theorem robust_chsh_rigidity_nonvacuous :
    ∃ (S : CHSHStrategy Qubit Qubit),
      S.A0 ∘ₗ S.A1 ≠ S.A1 ∘ₗ S.A0 ∧
      chshBias S ≥ 2 * Real.sqrt 2 - 0 ∧
      ∃ V_A : Qubit →ₗ[ℂ] (Qubit ⊗[ℂ] Qubit),
        ∃ V_B : Qubit →ₗ[ℂ] (Qubit ⊗[ℂ] Qubit),
        ∃ junk : Qubit ⊗[ℂ] Qubit,
          Isometry V_A ∧ Isometry V_B ∧ ‖junk‖ = 1 ∧
          regSwap (TensorProduct.map V_A V_B S.psi) = bellPhiPlus ⊗ₜ[ℂ] junk := by
  have hbias : chshBias canonicalCHSHStrategy ≥ 2 * Real.sqrt 2 - 0 := by
    rw [chshBias_canonicalCHSHStrategy, sub_zero]
  have hnoncomm : canonicalCHSHStrategy.A0 ∘ₗ canonicalCHSHStrategy.A1 ≠
      canonicalCHSHStrategy.A1 ∘ₗ canonicalCHSHStrategy.A0 := by
    intro h
    have h0 := LinearMap.congr_fun h ket0
    simp only [canonicalCHSHStrategy_A0, canonicalCHSHStrategy_A1, LinearMap.comp_apply,
      pauliZ_ket0, pauliX_ket0, pauliZ_ket1] at h0
    have h2 : (2 : ℂ) • ket1 = 0 := by
      calc
        (2 : ℂ) • ket1 = ket1 - (-ket1) := by module
        _ = 0 := by rw [h0, sub_self]
    have hn := congrArg norm h2
    simp [norm_smul, norm_ket1] at hn
  obtain ⟨V_A, V_B, junk, hVA, hVB, hj, hState, _⟩ := robust_chsh_rigidity hbias
  rw [Real.sqrt_zero, mul_zero] at hState
  have heq : regSwap (TensorProduct.map V_A V_B canonicalCHSHStrategy.psi) =
      bellPhiPlus ⊗ₜ[ℂ] junk :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hState)
  exact ⟨canonicalCHSHStrategy, hnoncomm, hbias, V_A, V_B, junk, hVA, hVB, hj, heq⟩

/-- Suboptimal quantum-violating two-qubit strategy `(|Φ⁺⟩, Z, X, Z, H')` with bias `1 + √2`,
strictly between the classical bound `2` and Tsirelson's bound `2√2`. -/
noncomputable def perturbedCHSHStrategy : CHSHStrategy Qubit Qubit where
  psi := bellPhiPlus
  psi_norm := norm_bellPhiPlus
  A0 := pauliZ
  A1 := pauliX
  B0 := pauliZ
  B1 := hadamardPrime
  A0_bin := isBinaryObservable_pauliZ
  A1_bin := isBinaryObservable_pauliX
  B0_bin := isBinaryObservable_pauliZ
  B1_bin := isBinaryObservable_hadamardPrime

/-- The perturbed strategy attains bias `1 + √2 ∈ (2, 2√2)`, witnessing non-vacuity of
`robust_chsh_rigidity` at strictly positive `ε = √2 - 1 > 0`. -/
theorem chshBias_perturbedCHSHStrategy :
    chshBias perturbedCHSHStrategy = 1 + Real.sqrt 2 := by
  have hZZ : ⟪bellPhiPlus, TensorProduct.map pauliZ pauliZ bellPhiPlus⟫_ℂ = 1 := by
    rw [pauliZ_tensor_pauliZ_bellPhiPlus, inner_bellPhiPlus_self]
  have hXX : ⟪bellPhiPlus, TensorProduct.map pauliX pauliX bellPhiPlus⟫_ℂ = 1 := by
    rw [pauliX_tensor_pauliX_bellPhiPlus, inner_bellPhiPlus_self]
  have hZX_orth : ⟪bellPhiPlus, TensorProduct.map pauliZ pauliX bellPhiPlus⟫_ℂ = 0 := by
    have h1 : TensorProduct.map pauliZ pauliX bellPhiPlus = bellPsiMinus := by
      simp only [bellPhiPlus_eq, bellPsiMinus_eq, map_smul, map_add, TensorProduct.map_tmul,
        pauliZ_ket0, pauliZ_ket1, pauliX_ket0, pauliX_ket1, TensorProduct.neg_tmul]
      module
    rw [h1, ← bellBasis_zero, ← bellBasis_three, inner_bellBasis]
    simp
  have hXZ_orth : ⟪bellPhiPlus, TensorProduct.map pauliX pauliZ bellPhiPlus⟫_ℂ = 0 := by
    have h1 : TensorProduct.map pauliX pauliZ bellPhiPlus = -bellPsiMinus := by
      simp only [bellPhiPlus_eq, bellPsiMinus_eq, map_smul, map_add, TensorProduct.map_tmul,
        pauliX_ket0, pauliX_ket1, pauliZ_ket0, pauliZ_ket1, TensorProduct.tmul_neg]
      module
    rw [h1, inner_neg_right, ← bellBasis_zero, ← bellBasis_three, inner_bellBasis]
    simp
  have hZHp : ⟪bellPhiPlus, TensorProduct.map pauliZ hadamardPrime bellPhiPlus⟫_ℂ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [hadamardPrime_eq, tensorMap_smul_right, tensorMap_sub_right,
      LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right,
      hZZ, hZX_orth]
    ring
  have hXHp : ⟪bellPhiPlus, TensorProduct.map pauliX hadamardPrime bellPhiPlus⟫_ℂ =
      -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [hadamardPrime_eq, tensorMap_smul_right, tensorMap_sub_right,
      LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right,
      hXZ_orth, hXX]
    ring
  simp only [chshBias_eq, perturbedCHSHStrategy, chshOp_eq, LinearMap.sub_apply,
    LinearMap.add_apply, inner_sub_right, inner_add_right, hZZ, hXZ_orth, hZHp, hXHp]
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.zero_re,
    Complex.neg_re, Complex.ofReal_re]
  have h2 : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  linarith

/-- Intended-domain non-vacuity witness at strictly positive `ε = √2 - 1 > 0`:
`perturbedCHSHStrategy` violates the classical bound `2 < β(S) = 1 + √2 < 2√2` and satisfies
`robust_chsh_rigidity` with `ε = √2 - 1 > 0`. -/
theorem robust_chsh_rigidity_perturbed_nonvacuous :
    ∃ (S : CHSHStrategy Qubit Qubit) (ε : ℝ),
      0 < ε ∧ 2 < chshBias S ∧ chshBias S < 2 * Real.sqrt 2 ∧
      chshBias S ≥ 2 * Real.sqrt 2 - ε ∧
      ∃ V_A : Qubit →ₗ[ℂ] (Qubit ⊗[ℂ] Qubit),
        ∃ V_B : Qubit →ₗ[ℂ] (Qubit ⊗[ℂ] Qubit),
        ∃ junk : Qubit ⊗[ℂ] Qubit,
          Isometry V_A ∧ Isometry V_B ∧ ‖junk‖ = 1 ∧
          ‖regSwap (TensorProduct.map V_A V_B S.psi) - bellPhiPlus ⊗ₜ[ℂ] junk‖ ≤
            5 * Real.sqrt ε := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hgt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hbias_eq : chshBias perturbedCHSHStrategy = 1 + Real.sqrt 2 :=
    chshBias_perturbedCHSHStrategy
  have hbias : chshBias perturbedCHSHStrategy ≥ 2 * Real.sqrt 2 - (Real.sqrt 2 - 1) := by
    linarith
  obtain ⟨V_A, V_B, junk, hVA, hVB, hj, hState, _⟩ := robust_chsh_rigidity hbias
  exact ⟨perturbedCHSHStrategy, Real.sqrt 2 - 1, by linarith, by linarith, by linarith, hbias,
    V_A, V_B, junk, hVA, hVB, hj, hState⟩

end MainTheorems

end Papers.arxiv_2604_03884
