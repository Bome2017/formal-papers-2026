module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyoon Ragavan, "Efficient Unclonable
   Encryption from Pauli Eigenstates", arXiv:2607.21811, https://arxiv.org/abs/2607.21811.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract Commuting-Reflection Decomposition and Word/Resolvent Bounds (Sections 5.2 & 5.3)

Formalization of Sections 5.2 ("Game Decomposition") and 5.3 ("Word and Resolvent Bounds") of
*Efficient Unclonable Encryption from Pauli Eigenstates* (`arXiv:2607.21811`).

## Main definitions

* `Papers.arxiv_2607_21811.winProj` and `Papers.arxiv_2607_21811.winOp`: winning
  projectors `Π_θ = (1/4)(I + Q_θ B_θ)(I + Q_θ C_θ)` and winning operator
  `Ξ = (1/M) ∑_θ Π_θ` (Equation `eq:Xi-Pi`).
* `Papers.arxiv_2607_21811.opSB`, `Papers.arxiv_2607_21811.opSC`, and
  `Papers.arxiv_2607_21811.opD`: the operators `S_B, S_C, D` (Section 5.2).

## Main results

* `Papers.arxiv_2607_21811.winOp_posSemidef` and `Papers.arxiv_2607_21811.winOp_le_one`:
  Lemma 5.2 (`lem:winning-operator`, part 2), `0 ⪯ Ξ ⪯ I`.
* `Papers.arxiv_2607_21811.winOp_eq_decomposition`, `opD_posSemidef`, `opD_le_one`,
  `opD_ge_half_sub_BC`, and `opD_ge_half_sub_CB`: Lemma 5.3 (`lem:game-decomposition`).
* `Papers.arxiv_2607_21811.norm_opSB_mul_opSC_le`: Lemma 5.4 (`lem:arbitrary-word`),
  `‖S_B S_C‖ ≤ ‖Γ‖ / M`.
* `Papers.arxiv_2607_21811.norm_opSB_mul_pow_mul_opSC_le`: Corollary 5.5 (`cor:Z-moments`),
  `‖S_B (I - 2D)^ℓ S_C‖ ≤ ε`.
* `Papers.arxiv_2607_21811.norm_opSB_mul_resolvent_mul_opSC_le`: Corollary 5.6
  (`cor:cross-resolvent`), `‖S_B (D + δ I)⁻¹ S_C‖ ≤ ε / δ`.
-/

public section

namespace Papers.arxiv_2607_21811

open Matrix
open scoped ComplexOrder

/-! ### Helper lemmas for commuting Hermitian reflections and spectral norm -/

section ReflectionHelpers

/-- Real scalar multiple of a Hermitian complex matrix is Hermitian. -/
private theorem isHermitian_smul_real {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

/-- Finite sum of Hermitian matrices is Hermitian. -/
private theorem isHermitian_sum {α ι : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.isHermitian_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Finite sum of PSD matrices is PSD. -/
private theorem posSemidef_sum {α ι : Type*} [Finite ι] (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Nonnegative real scalar multiple of a complex PSD matrix is PSD. -/
private theorem posSemidef_smul_ofReal {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • A).PosSemidef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hs := hA.smul hr
  have heq : r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rwa [heq] at hs

/-- Sum of a PSD matrix and a positive-definite matrix is positive definite. -/
private theorem posDef_of_posSemidef_add_posDef {ι : Type*} [Finite ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  have _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hB ⊢
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA
  refine ⟨hA.1.add hB.1, fun x hx => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.2 x) (hB.2 hx)

/-- Product of two commuting Hermitian matrices is Hermitian. -/
private theorem isHermitian_mul_of_commute {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B) :
    (A * B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, hB.eq]
  exact hAB.symm.eq

private theorem mul_self_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : Commute A B) :
    (A * B) * (A * B) = 1 := by
  calc (A * B) * (A * B) = A * (B * A) * B := by simp only [Matrix.mul_assoc]
    _ = A * (A * B) * B := by rw [hAB.symm.eq]
    _ = (A * A) * (B * B) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA2, hB2, Matrix.mul_one]

/-- For a Hermitian reflection `R` (`Rᴴ = R`, `R^2 = 1`) and `s ∈ ℝ`,
`(1 + s R) / 2` is Hermitian. -/
private theorem half_one_add_smul_isHermitian {ι : Type*} [DecidableEq ι] {R : Matrix ι ι ℂ}
    (hR : R.IsHermitian) (s : ℝ) :
    ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • R)).IsHermitian := by
  have h1 : (1 + (s : ℂ) • R).IsHermitian := Matrix.isHermitian_one.add (isHermitian_smul_real hR s)
  simpa using isHermitian_smul_real h1 (2⁻¹ : ℝ)

private theorem half_one_add_smul_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR2 : R * R = 1) {s : ℝ} (hs : s * s = 1) :
    ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • R)) * ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • R)) =
      (2 : ℂ)⁻¹ • (1 + (s : ℂ) • R) := by
  have hsc : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hs
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, hsc, one_smul, hR2]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Every orthogonal projection `P` (`Pᴴ = P`, `P^2 = P`) is positive semidefinite. -/
private theorem posSemidef_of_orthProj {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hH : P.IsHermitian) (hP2 : P * P = P) : P.PosSemidef := by
  have hmul : Pᴴ * P = P := by rw [hH.eq, hP2]
  rw [← hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private theorem one_sub_posSemidef_of_orthProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP2 : P * P = P) : (1 - P).PosSemidef := by
  refine posSemidef_of_orthProj (Matrix.isHermitian_one.sub hH) ?_
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
  ext i j
  simp only [Matrix.sub_apply]
  ring

/-- Product of two commuting orthogonal projections is an orthogonal projection. -/
private theorem prod_orthProj_posSemidef {ι : Type*} [Fintype ι] {P Q : Matrix ι ι ℂ}
    (hPH : P.IsHermitian) (hP2 : P * P = P)
    (hQH : Q.IsHermitian) (hQ2 : Q * Q = Q) (hPQ : Commute P Q) :
    (P * Q).PosSemidef := by
  refine posSemidef_of_orthProj (isHermitian_mul_of_commute hPH hQH hPQ) ?_
  calc (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
    _ = P * (P * Q) * Q := by rw [hPQ.symm.eq]
    _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
    _ = P * Q := by rw [hP2, hQ2]

/-- Left multiplication by a unitary preserves the `L²` operator norm. -/
private theorem opNorm_mul_unitary_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A)‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  have hnorm : ∀ v : EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A) v‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ := by
    intro v
    rw [map_mul, mul_apply_eq_comp]
    exact (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU _
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [hnorm v]
    exact ContinuousLinearMap.le_opNorm _ v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [← hnorm v]
    exact ContinuousLinearMap.le_opNorm _ v

/-- Right multiplication by a unitary preserves the `L²` operator norm. -/
private theorem opNorm_mul_unitary_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A * U)‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  have hUinv : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hnormU : ∀ v : EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ = ‖v‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
  have hnormUh : ∀ v : EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ v‖ = ‖v‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Uᴴ).mp hUinv
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [map_mul, mul_apply_eq_comp]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) U v)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖ := by rw [hnormU]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have hUUh : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) A v =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (A * U) (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ v) := by
      rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_assoc, hUUh, Matrix.mul_one]
    rw [hv]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A * U) (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ v)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A * U)‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A * U)‖ * ‖v‖ := by rw [hnormUh]

private theorem opNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v]

end ReflectionHelpers

/-! ### Abstract Commuting-Reflection Operators `S_B, S_C, D` and Bounds (Sections 5.2 & 5.3) -/

section AbstractOperators

variable {Θ ι : Type*} [Fintype Θ] [Fintype ι] [DecidableEq ι]

/-- Winning projector `Π_θ = (1/4)(I + Q_θ B_θ)(I + Q_θ C_θ)` (Equation `eq:Xi-Pi`). -/
noncomputable def winProj (Q B C : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (4 : ℂ)⁻¹ • ((1 + Q * B) * (1 + Q * C))

/-- Winning operator `Ξ = (1/M) ∑_θ Π_θ` (Equation `eq:Xi-Pi`). -/
noncomputable def winOp (Q B C : Θ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, winProj (Q θ) (B θ) (C θ)

/-- Bob's average correctness reflection `S_B = (1/M) ∑_θ Q_θ B_θ` (Section 5.2). -/
noncomputable def opSB (Q B : Θ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, Q θ * B θ

/-- Charlie's average correctness reflection `S_C = (1/M) ∑_θ Q_θ C_θ` (Section 5.2). -/
noncomputable def opSC (Q C : Θ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, Q θ * C θ

/-- Disagreement operator `D = (1/M) ∑_θ (I - B_θ C_θ) / 2` (Section 5.2). -/
noncomputable def opD (B C : Θ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, (2 : ℂ)⁻¹ • (1 - B θ * C θ)

theorem four_smul_winProj (Q B C : Matrix ι ι ℂ) :
    (4 : ℂ) • winProj Q B C = (1 + Q * B) * (1 + Q * C) := by
  rw [winProj, smul_smul]
  norm_num

theorem trace_winOp_mul (Q B C : Θ → Matrix ι ι ℂ) (J : Matrix ι ι ℂ) :
    (winOp Q B C * J).trace =
      (Fintype.card Θ : ℂ)⁻¹ * ∑ θ : Θ, (winProj (Q θ) (B θ) (C θ) * J).trace := by
  rw [winOp, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]

private theorem winProj_eq_prod_half (Q B C : Matrix ι ι ℂ) :
    winProj Q B C =
      ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * B))) *
        ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * C))) := by
  rw [winProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, smul_eq_mul,
    Complex.ofReal_one, one_mul]
  norm_num

private theorem commute_half_one_add {A B : Matrix ι ι ℂ} (hAB : Commute A B) (s t : ℝ) :
    Commute ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • A)) ((2 : ℂ)⁻¹ • (1 + (t : ℂ) • B)) := by
  have h1 : Commute ((s : ℂ) • A) ((t : ℂ) • B) := (hAB.smul_left _).smul_right _
  have h2 : Commute (1 + (s : ℂ) • A) ((t : ℂ) • B) := (Commute.one_left _).add_left h1
  have h3 : Commute (1 + (s : ℂ) • A) (1 + (t : ℂ) • B) := (Commute.one_right _).add_right h2
  exact (h3.smul_left _).smul_right _

theorem winProj_isHermitian {Q B C : Matrix ι ι ℂ}
    (hQH : Q.IsHermitian) (hBH : B.IsHermitian) (hCH : C.IsHermitian)
    (hQB : Commute Q B) (hQC : Commute Q C) (hBC : Commute B C) :
    (winProj Q B C).IsHermitian := by
  rw [winProj_eq_prod_half]
  have hQBQC : Commute (Q * B) (Q * C) := by
    simp only [Commute, SemiconjBy]
    calc Q * B * (Q * C) = Q * (B * Q) * C := by simp only [Matrix.mul_assoc]
      _ = Q * (Q * B) * C := by rw [hQB.symm.eq]
      _ = Q * Q * (B * C) := by simp only [Matrix.mul_assoc]
      _ = Q * Q * (C * B) := by rw [hBC.eq]
      _ = Q * (Q * C) * B := by simp only [Matrix.mul_assoc]
      _ = Q * (C * Q) * B := by rw [hQC.eq]
      _ = Q * C * (Q * B) := by simp only [Matrix.mul_assoc]
  exact isHermitian_mul_of_commute
    (half_one_add_smul_isHermitian (isHermitian_mul_of_commute hQH hBH hQB) 1)
    (half_one_add_smul_isHermitian (isHermitian_mul_of_commute hQH hCH hQC) 1)
    (commute_half_one_add hQBQC 1 1)

theorem winProj_mul_self {Q B C : Matrix ι ι ℂ}
    (hQ2 : Q * Q = 1) (hB2 : B * B = 1) (hC2 : C * C = 1)
    (hQB : Commute Q B) (hQC : Commute Q C) (hBC : Commute B C) :
    winProj Q B C * winProj Q B C = winProj Q B C := by
  rw [winProj_eq_prod_half]
  have hQBQC : Commute (Q * B) (Q * C) := by
    simp only [Commute, SemiconjBy]
    calc Q * B * (Q * C) = Q * (B * Q) * C := by simp only [Matrix.mul_assoc]
      _ = Q * (Q * B) * C := by rw [hQB.symm.eq]
      _ = Q * Q * (B * C) := by simp only [Matrix.mul_assoc]
      _ = Q * Q * (C * B) := by rw [hBC.eq]
      _ = Q * (Q * C) * B := by simp only [Matrix.mul_assoc]
      _ = Q * (C * Q) * B := by rw [hQC.eq]
      _ = Q * C * (Q * B) := by simp only [Matrix.mul_assoc]
  have hcomm := commute_half_one_add hQBQC 1 1
  have hp1 := half_one_add_smul_mul_self (mul_self_of_commute hQ2 hB2 hQB) (mul_one (1 : ℝ))
  have hp2 := half_one_add_smul_mul_self (mul_self_of_commute hQ2 hC2 hQC) (mul_one (1 : ℝ))
  calc _ = ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * B))) *
          (((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * C))) *
            ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * B)))) *
          ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * C))) := by simp only [Matrix.mul_assoc]
    _ = ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * B))) *
          (((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * B))) *
            ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * C)))) *
          ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * C))) := by rw [hcomm.symm.eq]
    _ = (((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * B))) *
          ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * B)))) *
        (((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * C))) *
          ((2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (Q * C)))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hp1, hp2]

/-- **Lemma 5.2 (`lem:winning-operator`), part 2**: `0 ⪯ Ξ`. -/
theorem winOp_posSemidef {Q B C : Θ → Matrix ι ι ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ, Commute (Q θ) (B θ)) (hQC : ∀ θ, Commute (Q θ) (C θ))
    (hBC : ∀ θ, Commute (B θ) (C θ)) :
    (winOp Q B C).PosSemidef := by
  rw [winOp]
  have hsum : (∑ θ : Θ, winProj (Q θ) (B θ) (C θ)).PosSemidef :=
    posSemidef_sum Finset.univ _ fun θ _ =>
      posSemidef_of_orthProj
        (winProj_isHermitian (hQH θ) (hBH θ) (hCH θ) (hQB θ) (hQC θ) (hBC θ))
        (winProj_mul_self (hQ2 θ) (hB2 θ) (hC2 θ) (hQB θ) (hQC θ) (hBC θ))
  simpa using posSemidef_smul_ofReal hsum (show (0 : ℝ) ≤ (Fintype.card Θ : ℝ)⁻¹ by positivity)

/-- **Lemma 5.2 (`lem:winning-operator`), part 2**: `Ξ ⪯ I`. -/
theorem winOp_le_one [Nonempty Θ] {Q B C : Θ → Matrix ι ι ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ, Commute (Q θ) (B θ)) (hQC : ∀ θ, Commute (Q θ) (C θ))
    (hBC : ∀ θ, Commute (B θ) (C θ)) :
    (1 - winOp Q B C).PosSemidef := by
  have hcard : (Fintype.card Θ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (1 : Matrix ι ι ℂ) - winOp Q B C =
      ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, (1 - winProj (Q θ) (B θ) (C θ)) := by
    rw [winOp]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  rw [heq]
  have hsum : (∑ θ : Θ, (1 - winProj (Q θ) (B θ) (C θ))).PosSemidef :=
    posSemidef_sum Finset.univ _ fun θ _ =>
      one_sub_posSemidef_of_orthProj
        (winProj_isHermitian (hQH θ) (hBH θ) (hCH θ) (hQB θ) (hQC θ) (hBC θ))
        (winProj_mul_self (hQ2 θ) (hB2 θ) (hC2 θ) (hQB θ) (hQC θ) (hBC θ))
  simpa using posSemidef_smul_ofReal hsum (show (0 : ℝ) ≤ (Fintype.card Θ : ℝ)⁻¹ by positivity)

omit [DecidableEq ι] in
theorem opSB_isHermitian {Q B : Θ → Matrix ι ι ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hQB : ∀ θ, Commute (Q θ) (B θ)) : (opSB Q B).IsHermitian := by
  have hsum : (∑ θ : Θ, Q θ * B θ).IsHermitian :=
    isHermitian_sum Finset.univ _ fun θ _ =>
      isHermitian_mul_of_commute (hQH θ) (hBH θ) (hQB θ)
  simpa [opSB] using isHermitian_smul_real hsum (Fintype.card Θ : ℝ)⁻¹

omit [DecidableEq ι] in
theorem opSC_isHermitian {Q C : Θ → Matrix ι ι ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hCH : ∀ θ, (C θ).IsHermitian)
    (hQC : ∀ θ, Commute (Q θ) (C θ)) : (opSC Q C).IsHermitian :=
  opSB_isHermitian hQH hCH hQC

theorem opD_isHermitian {B C : Θ → Matrix ι ι ℂ}
    (hBH : ∀ θ, (B θ).IsHermitian) (hCH : ∀ θ, (C θ).IsHermitian)
    (hBC : ∀ θ, Commute (B θ) (C θ)) : (opD B C).IsHermitian := by
  have hsum : (∑ θ : Θ, (2 : ℂ)⁻¹ • (1 - B θ * C θ)).IsHermitian :=
    isHermitian_sum Finset.univ _ fun θ _ => by
      have hsub := Matrix.isHermitian_one.sub (isHermitian_mul_of_commute (hBH θ) (hCH θ) (hBC θ))
      simpa using isHermitian_smul_real hsub (2⁻¹ : ℝ)
  simpa [opD] using isHermitian_smul_real hsum (Fintype.card Θ : ℝ)⁻¹

/-- **Lemma 5.3 (`lem:game-decomposition`), Eq. `eq:Xi-YR`**:
`Ξ = (1/2) I + (1/4)(S_B + S_C) - (1/2) D`. -/
theorem winOp_eq_decomposition [Nonempty Θ] {Q B C : Θ → Matrix ι ι ℂ}
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hQB : ∀ θ, Commute (Q θ) (B θ)) :
    winOp Q B C =
      (2 : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) + (4 : ℂ)⁻¹ • (opSB Q B + opSC Q C) -
        (2 : ℂ)⁻¹ • opD B C := by
  have hcard : (Fintype.card Θ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ θ : Θ, winProj (Q θ) (B θ) (C θ) =
      (2 : ℂ)⁻¹ • 1 + (4 : ℂ)⁻¹ • (Q θ * B θ + Q θ * C θ) -
        (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (1 - B θ * C θ)) := by
    intro θ
    have hmul : (Q θ * B θ) * (Q θ * C θ) = B θ * C θ := by
      calc (Q θ * B θ) * (Q θ * C θ) = Q θ * (B θ * Q θ) * C θ := by simp only [Matrix.mul_assoc]
        _ = Q θ * (Q θ * B θ) * C θ := by rw [(hQB θ).symm.eq]
        _ = (Q θ * Q θ) * (B θ * C θ) := by simp only [Matrix.mul_assoc]
        _ = B θ * C θ := by rw [hQ2 θ, Matrix.one_mul]
    rw [winProj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hmul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [winOp, opSB, opSC, opD]
  ext i j
  simp_rw [hterm]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- **Lemma 5.3 (`lem:game-decomposition`)**: `0 ⪯ D`. -/
theorem opD_posSemidef {B C : Θ → Matrix ι ι ℂ}
    (hBH : ∀ θ, (B θ).IsHermitian) (hCH : ∀ θ, (C θ).IsHermitian)
    (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hBC : ∀ θ, Commute (B θ) (C θ)) :
    (opD B C).PosSemidef := by
  rw [opD]
  have hsum : (∑ θ : Θ, (2 : ℂ)⁻¹ • (1 - B θ * C θ)).PosSemidef :=
    posSemidef_sum Finset.univ _ fun θ _ => by
      have heq : (2 : ℂ)⁻¹ • (1 - B θ * C θ) =
          (2 : ℂ)⁻¹ • (1 + ((-1 : ℝ) : ℂ) • (B θ * C θ)) := by
        simp [sub_eq_add_neg]
      rw [heq]
      exact posSemidef_of_orthProj
        (half_one_add_smul_isHermitian (isHermitian_mul_of_commute (hBH θ) (hCH θ) (hBC θ)) (-1))
        (half_one_add_smul_mul_self (mul_self_of_commute (hB2 θ) (hC2 θ) (hBC θ)) (by norm_num))
  simpa using posSemidef_smul_ofReal hsum (show (0 : ℝ) ≤ (Fintype.card Θ : ℝ)⁻¹ by positivity)

/-- **Lemma 5.3 (`lem:game-decomposition`)**: `D ⪯ I`. -/
theorem opD_le_one [Nonempty Θ] {B C : Θ → Matrix ι ι ℂ}
    (hBH : ∀ θ, (B θ).IsHermitian) (hCH : ∀ θ, (C θ).IsHermitian)
    (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hBC : ∀ θ, Commute (B θ) (C θ)) :
    (1 - opD B C).PosSemidef := by
  have hcard : (Fintype.card Θ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (1 : Matrix ι ι ℂ) - opD B C =
      ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, (2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (B θ * C θ)) := by
    rw [opD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      smul_eq_mul, Complex.ofReal_one, one_mul]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
    ring
  rw [heq]
  have hsum : (∑ θ : Θ, (2 : ℂ)⁻¹ • (1 + ((1 : ℝ) : ℂ) • (B θ * C θ))).PosSemidef :=
    posSemidef_sum Finset.univ _ fun θ _ =>
      posSemidef_of_orthProj
        (half_one_add_smul_isHermitian (isHermitian_mul_of_commute (hBH θ) (hCH θ) (hBC θ)) 1)
        (half_one_add_smul_mul_self (mul_self_of_commute (hB2 θ) (hC2 θ) (hBC θ)) (by norm_num))
  simpa using posSemidef_smul_ofReal hsum (show (0 : ℝ) ≤ (Fintype.card Θ : ℝ)⁻¹ by positivity)

/-- Shared signed inequality for Lemma 5.3: `D + (s/2)(S_B - S_C) ⪰ 0` for `s ∈ {-1, 1}`. -/
private theorem opD_signed_bound {Q B C : Θ → Matrix ι ι ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ, Commute (Q θ) (B θ)) (hQC : ∀ θ, Commute (Q θ) (C θ))
    (hBC : ∀ θ, Commute (B θ) (C θ))
    {s : ℝ} (hs : s * s = 1) :
    (opD B C + ((s / 2 : ℝ) : ℂ) • (opSB Q B - opSC Q C)).PosSemidef := by
  have hsc : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hs
  have hterm : ∀ θ : Θ,
      ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • (Q θ * B θ))) *
        ((2 : ℂ)⁻¹ • (1 + ((-s : ℝ) : ℂ) • (Q θ * C θ))) =
      (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (1 - B θ * C θ) +
        ((s / 2 : ℝ) : ℂ) • (Q θ * B θ - Q θ * C θ)) := by
    intro θ
    have hmul : (Q θ * B θ) * (Q θ * C θ) = B θ * C θ := by
      calc (Q θ * B θ) * (Q θ * C θ) = Q θ * (B θ * Q θ) * C θ := by simp only [Matrix.mul_assoc]
        _ = Q θ * (Q θ * B θ) * C θ := by rw [(hQB θ).symm.eq]
        _ = (Q θ * Q θ) * (B θ * C θ) := by simp only [Matrix.mul_assoc]
        _ = B θ * C θ := by rw [hQ2 θ, Matrix.one_mul]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, hmul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination (-(4 : ℂ)⁻¹) * (B θ * C θ) i j * hsc
  have hterm_psd : ∀ θ : Θ,
      (((2 : ℂ)⁻¹ • (1 + (s : ℂ) • (Q θ * B θ))) *
        ((2 : ℂ)⁻¹ • (1 + ((-s : ℝ) : ℂ) • (Q θ * C θ)))).PosSemidef := by
    intro θ
    have hQBQC : Commute (Q θ * B θ) (Q θ * C θ) := by
      simp only [Commute, SemiconjBy]
      calc Q θ * B θ * (Q θ * C θ) = Q θ * (B θ * Q θ) * C θ := by simp only [Matrix.mul_assoc]
        _ = Q θ * (Q θ * B θ) * C θ := by rw [(hQB θ).symm.eq]
        _ = Q θ * Q θ * (B θ * C θ) := by simp only [Matrix.mul_assoc]
        _ = Q θ * Q θ * (C θ * B θ) := by rw [(hBC θ).eq]
        _ = Q θ * (Q θ * C θ) * B θ := by simp only [Matrix.mul_assoc]
        _ = Q θ * (C θ * Q θ) * B θ := by rw [(hQC θ).eq]
        _ = Q θ * C θ * (Q θ * B θ) := by simp only [Matrix.mul_assoc]
    exact prod_orthProj_posSemidef
      (half_one_add_smul_isHermitian (isHermitian_mul_of_commute (hQH θ) (hBH θ) (hQB θ)) s)
      (half_one_add_smul_mul_self (mul_self_of_commute (hQ2 θ) (hB2 θ) (hQB θ)) hs)
      (half_one_add_smul_isHermitian (isHermitian_mul_of_commute (hQH θ) (hCH θ) (hQC θ)) (-s))
      (half_one_add_smul_mul_self (mul_self_of_commute (hQ2 θ) (hC2 θ) (hQC θ)) (by linarith))
      (commute_half_one_add hQBQC s (-s))
  have hsum : (∑ θ : Θ,
      ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • (Q θ * B θ))) *
        ((2 : ℂ)⁻¹ • (1 + ((-s : ℝ) : ℂ) • (Q θ * C θ)))).PosSemidef :=
    posSemidef_sum Finset.univ _ fun θ _ => hterm_psd θ
  have hscaled := posSemidef_smul_ofReal hsum
    (show (0 : ℝ) ≤ 2 * (Fintype.card Θ : ℝ)⁻¹ by positivity)
  have heq : ((2 * (Fintype.card Θ : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ θ : Θ,
        ((2 : ℂ)⁻¹ • (1 + (s : ℂ) • (Q θ * B θ))) *
          ((2 : ℂ)⁻¹ • (1 + ((-s : ℝ) : ℂ) • (Q θ * C θ))) =
      opD B C + ((s / 2 : ℝ) : ℂ) • (opSB Q B - opSC Q C) := by
    simp_rw [hterm]
    rw [opD, opSB, opSC]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_ofNat,
      Complex.ofReal_div]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rwa [heq] at hscaled

/-- **Lemma 5.3 (`lem:game-decomposition`)**: `D ⪰ (S_B - S_C) / 2`. -/
theorem opD_ge_half_sub_BC {Q B C : Θ → Matrix ι ι ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ, Commute (Q θ) (B θ)) (hQC : ∀ θ, Commute (Q θ) (C θ))
    (hBC : ∀ θ, Commute (B θ) (C θ)) :
    (opD B C - (2 : ℂ)⁻¹ • (opSB Q B - opSC Q C)).PosSemidef := by
  have h := opD_signed_bound hQH hBH hCH hQ2 hB2 hC2 hQB hQC hBC (s := -1) (by norm_num)
  have heq : opD B C + (((-1 : ℝ) / 2 : ℝ) : ℂ) • (opSB Q B - opSC Q C) =
      opD B C - (2 : ℂ)⁻¹ • (opSB Q B - opSC Q C) := by
    ext i j; simp; ring
  rwa [heq] at h

/-- **Lemma 5.3 (`lem:game-decomposition`)**: `D ⪰ (S_C - S_B) / 2`. -/
theorem opD_ge_half_sub_CB {Q B C : Θ → Matrix ι ι ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ, Commute (Q θ) (B θ)) (hQC : ∀ θ, Commute (Q θ) (C θ))
    (hBC : ∀ θ, Commute (B θ) (C θ)) :
    (opD B C - (2 : ℂ)⁻¹ • (opSC Q C - opSB Q B)).PosSemidef := by
  have h := opD_signed_bound hQH hBH hCH hQ2 hB2 hC2 hQB hQC hBC (s := 1) (by norm_num)
  have heq : opD B C + (((1 : ℝ) / 2 : ℝ) : ℂ) • (opSB Q B - opSC Q C) =
      opD B C - (2 : ℂ)⁻¹ • (opSC Q C - opSB Q B) := by
    ext i j; simp; ring
  rwa [heq] at h

/-- **Lemma 5.4 (`lem:arbitrary-word`)**: `‖S_B S_C‖ ≤ ‖Γ‖ / M`. -/
theorem norm_opSB_mul_opSC_le [Nonempty Θ] [DecidableEq Θ]
    {Q B C : Θ → Matrix ι ι ℂ} {Γ : Matrix Θ Θ ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ φ, Commute (Q θ) (B φ)) (hQC : ∀ θ φ, Commute (Q θ) (C φ))
    (hBC : ∀ θ φ, Commute (B θ) (C φ))
    (hQcomm : ∀ θ φ, Q θ * Q φ = Γ φ θ • (Q φ * Q θ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ) := by
  -- First rewrite S_B S_C = (1 / M^2) ∑_{θ, φ} Γ_{φ, θ} (C_φ Q_φ)(Q_θ B_θ).
  have hexpand : opSB Q B * opSC Q C =
      (((Fintype.card Θ : ℂ) ^ 2)⁻¹) •
        ∑ φ : Θ, ∑ θ : Θ, Γ φ θ • ((C φ * Q φ) * (Q θ * B θ)) := by
    rw [opSB, opSC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, ← sq,
      Matrix.sum_mul]
    congr 1
    simp_rw [Matrix.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun θ _ => ?_
    calc (Q θ * B θ) * (Q φ * C φ)
        = Q θ * (B θ * Q φ) * C φ := by simp only [Matrix.mul_assoc]
      _ = Q θ * (Q φ * B θ) * C φ := by rw [(hQB φ θ).symm.eq]
      _ = (Q θ * Q φ) * (B θ * C φ) := by simp only [Matrix.mul_assoc]
      _ = (Q θ * Q φ) * (C φ * B θ) := by rw [(hBC θ φ).eq]
      _ = (Γ φ θ • (Q φ * Q θ)) * (C φ * B θ) := by rw [hQcomm θ φ]
      _ = Γ φ θ • ((Q φ * Q θ) * (C φ * B θ)) := Matrix.smul_mul _ _ _
      _ = Γ φ θ • (Q φ * (Q θ * C φ) * B θ) := by simp only [Matrix.mul_assoc]
      _ = Γ φ θ • (Q φ * (C φ * Q θ) * B θ) := by rw [(hQC θ φ).eq]
      _ = Γ φ θ • ((Q φ * C φ) * (Q θ * B θ)) := by simp only [Matrix.mul_assoc]
      _ = Γ φ θ • ((C φ * Q φ) * (Q θ * B θ)) := by rw [(hQC φ φ).eq]
  -- Bound |⟪u, S_B S_C v⟫| ≤ (‖Γ‖ / M) ‖u‖ ‖v‖ for all u, v ∈ EuclideanSpace ℂ ι.
  have hMpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinner_bound : ∀ u v : EuclideanSpace ℂ ι,
      ‖inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v)‖ ≤
        (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)) * ‖u‖ * ‖v‖ := by
    intro u v
    let x : ι → EuclideanSpace ℂ Θ := fun i =>
      WithLp.toLp 2 (fun φ => (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q φ * C φ) u).ofLp i)
    let y : ι → EuclideanSpace ℂ Θ := fun i =>
      WithLp.toLp 2 (fun θ => (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q θ * B θ) v).ofLp i)
    have hinner_eq : inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v) =
        (((Fintype.card Θ : ℂ) ^ 2)⁻¹) *
          ∑ i : ι, inner ℂ (x i) (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ (y i)) := by
      rw [hexpand, map_smul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
      congr 1
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum]
      have hterm_inner : ∀ φ : Θ,
          inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (∑ θ : Θ, Γ φ θ • ((C φ * Q φ) * (Q θ * B θ))) v) =
          ∑ θ : Θ, Γ φ θ * inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q φ * C φ) u)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (Q θ * B θ) v) := by
        intro φ
        rw [map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right, map_mul,
          mul_apply_eq_comp]
        congr 1
        have hadj : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (C φ * Q φ)) =
            Matrix.toEuclideanCLM (𝕜 := ℂ) (Q φ * C φ) := by
          change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (C φ * Q φ)) = _
          rw [← map_star, show star (C φ * Q φ) = Q φ * C φ by
            change (C φ * Q φ)ᴴ = Q φ * C φ
            rw [Matrix.conjTranspose_mul, (hQH φ).eq, (hCH φ).eq]]
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
      simp_rw [hterm_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Finset.mul_sum]
      have hswap : (∑ φ : Θ, ∑ θ : Θ, ∑ i : ι,
          Γ φ θ * (((Matrix.toEuclideanCLM (𝕜 := ℂ) (Q θ * B θ) v).ofLp i) *
            star ((Matrix.toEuclideanCLM (𝕜 := ℂ) (Q φ * C φ) u).ofLp i))) =
          ∑ i : ι, ∑ φ : Θ, ∑ θ : Θ,
            (Γ φ θ * (y i).ofLp θ) * star ((x i).ofLp φ) := by
        trans (∑ φ : Θ, ∑ i : ι, ∑ θ : Θ,
            (Γ φ θ * (y i).ofLp θ) * star ((x i).ofLp φ))
        · refine Finset.sum_congr rfl fun φ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun θ _ => ?_
          simp only [x, y]
          ring
        · rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Finset.sum_mul]
    rw [hinner_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hsum_x : ∑ i : ι, ‖x i‖ ^ 2 = (Fintype.card Θ : ℝ) * ‖u‖ ^ 2 := by
      have hxsq : ∀ i : ι, ‖x i‖ ^ 2 = ∑ φ : Θ, ‖(x i).ofLp φ‖ ^ 2 :=
        fun i => EuclideanSpace.norm_sq_eq (x i)
      simp_rw [hxsq]
      rw [Finset.sum_comm]
      have hunit : ∀ φ : Θ, ∑ i : ι, ‖(x i).ofLp φ‖ ^ 2 = ‖u‖ ^ 2 := by
        intro φ
        have hU : Q φ * C φ ∈ Matrix.unitaryGroup ι ℂ :=
          (isHermitian_mul_of_commute (hQH φ) (hCH φ) (hQC φ φ)).mem_unitaryGroup_of_mul_self
            (mul_self_of_commute (hQ2 φ) (hC2 φ) (hQC φ φ))
        have hEq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q φ * C φ) u‖ = ‖u‖ :=
          (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU u
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q φ * C φ) u‖ ^ 2 = ‖u‖ ^ 2 :=
          congrArg (· ^ 2) hEq
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [x] using hsq
      simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum_y : ∑ i : ι, ‖y i‖ ^ 2 = (Fintype.card Θ : ℝ) * ‖v‖ ^ 2 := by
      have hysq : ∀ i : ι, ‖y i‖ ^ 2 = ∑ θ : Θ, ‖(y i).ofLp θ‖ ^ 2 :=
        fun i => EuclideanSpace.norm_sq_eq (y i)
      simp_rw [hysq]
      rw [Finset.sum_comm]
      have hunit : ∀ θ : Θ, ∑ i : ι, ‖(y i).ofLp θ‖ ^ 2 = ‖v‖ ^ 2 := by
        intro θ
        have hU : Q θ * B θ ∈ Matrix.unitaryGroup ι ℂ :=
          (isHermitian_mul_of_commute (hQH θ) (hBH θ) (hQB θ θ)).mem_unitaryGroup_of_mul_self
            (mul_self_of_commute (hQ2 θ) (hB2 θ) (hQB θ θ))
        have hEq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q θ * B θ) v‖ = ‖v‖ :=
          (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU v
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q θ * B θ) v‖ ^ 2 = ‖v‖ ^ 2 :=
          congrArg (· ^ 2) hEq
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [y] using hsq
      simp_rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcs : ∑ i : ι, ‖x i‖ * ‖y i‖ ≤ (Fintype.card Θ : ℝ) * ‖u‖ * ‖v‖ := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
      rw [hsum_x, hsum_y, Real.sqrt_mul hMpos.le, Real.sqrt_mul hMpos.le,
        Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)] at h1
      have hsqM : Real.sqrt (Fintype.card Θ : ℝ) * Real.sqrt (Fintype.card Θ : ℝ) =
          (Fintype.card Θ : ℝ) := Real.mul_self_sqrt hMpos.le
      calc ∑ i : ι, ‖x i‖ * ‖y i‖
          ≤ Real.sqrt (Fintype.card Θ : ℝ) * ‖u‖ * (Real.sqrt (Fintype.card Θ : ℝ) * ‖v‖) := h1
        _ = (Real.sqrt (Fintype.card Θ : ℝ) * Real.sqrt (Fintype.card Θ : ℝ)) * ‖u‖ * ‖v‖ := by
            ring
        _ = (Fintype.card Θ : ℝ) * ‖u‖ * ‖v‖ := by rw [hsqM]
    have hstep : ‖∑ i : ι, inner ℂ (x i) (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ (y i))‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ * ((Fintype.card Θ : ℝ) * ‖u‖ * ‖v‖) := by
      calc ‖∑ i : ι, inner ℂ (x i) (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ (y i))‖
          ≤ ∑ i : ι, ‖inner ℂ (x i) (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ (y i))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ * (‖x i‖ * ‖y i‖) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ‖inner ℂ (x i) (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ (y i))‖
                ≤ ‖x i‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ (y i)‖ := norm_inner_le_norm _ _
              _ ≤ ‖x i‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ * ‖y i‖) := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ * (‖x i‖ * ‖y i‖) := by ring
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ * ∑ i : ι, ‖x i‖ * ‖y i‖ := by
            rw [← Finset.mul_sum]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ * ((Fintype.card Θ : ℝ) * ‖u‖ * ‖v‖) := by
            gcongr
    calc ((Fintype.card Θ : ℝ) ^ 2)⁻¹ *
          ‖∑ i : ι, inner ℂ (x i) (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ (y i))‖
        ≤ ((Fintype.card Θ : ℝ) ^ 2)⁻¹ *
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ * ((Fintype.card Θ : ℝ) * ‖u‖ * ‖v‖)) := by
          gcongr
      _ = (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)) * ‖u‖ * ‖v‖ := by
          field_simp [hMpos.ne']
  -- Deduce operator norm bound by setting u = S_B S_C v.
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v = 0
  · rw [hv0, norm_zero]
    positivity
  · have hpos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v‖ :=
      norm_pos_iff.mpr hv0
    have hle_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v‖ ^ 2 ≤
        ‖inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v)‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact Complex.re_le_norm _
    have hb := hle_norm.trans
      (hinner_bound (Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * opSC Q C) v) v)
    nlinarith

/-- **Corollary 5.5 (`cor:Z-moments`)**: for every `ℓ : ℕ`,
`‖S_B (I - 2D)^ℓ S_C‖ ≤ ‖Γ‖ / M`. -/
theorem norm_opSB_mul_pow_mul_opSC_le [Nonempty Θ] [DecidableEq Θ]
    {Q B C : Θ → Matrix ι ι ℂ} {Γ : Matrix Θ Θ ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ φ, Commute (Q θ) (B φ)) (hQC : ∀ θ φ, Commute (Q θ) (C φ))
    (hBC : ∀ θ φ, Commute (B θ) (C φ))
    (hQcomm : ∀ θ φ, Q θ * Q φ = Γ φ θ • (Q φ * Q θ)) (ℓ : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (opSB Q B * ((1 : Matrix ι ι ℂ) - (2 : ℂ) • opD B C) ^ ℓ * opSC Q C)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ) := by
  have hcard : (Fintype.card Θ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hMpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZ : (1 : Matrix ι ι ℂ) - (2 : ℂ) • opD B C =
      ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, B θ * C θ := by
    rw [opD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard]
    ring
  -- Express (∑_θ B_θ C_θ)^ℓ as ∑_{f : Fin ℓ → Θ} prodB(f) * prodC(f).
  let prodB : ∀ k : ℕ, (Fin k → Θ) → Matrix ι ι ℂ := fun k f =>
    (List.ofFn fun i : Fin k => B (f i)).prod
  let prodC : ∀ k : ℕ, (Fin k → Θ) → Matrix ι ι ℂ := fun k f =>
    (List.ofFn fun i : Fin k => C (f i)).prod
  have hprodB_unit : ∀ k f, prodB k f ∈ Matrix.unitaryGroup ι ℂ := by
    intro k f
    induction k with
    | zero =>
      change (List.ofFn fun i : Fin 0 => B (f i)).prod ∈ Matrix.unitaryGroup ι ℂ
      simp
    | succ k ih =>
      have hcons : prodB (k + 1) f = B (f 0) * prodB k (f ∘ Fin.succ) := by
        simp [prodB, List.ofFn_succ]
      rw [hcons]
      exact Submonoid.mul_mem _
        ((hBH (f 0)).mem_unitaryGroup_of_mul_self (hB2 (f 0))) (ih (f ∘ Fin.succ))
  have hprodC_unit : ∀ k f, prodC k f ∈ Matrix.unitaryGroup ι ℂ := by
    intro k f
    induction k with
    | zero =>
      change (List.ofFn fun i : Fin 0 => C (f i)).prod ∈ Matrix.unitaryGroup ι ℂ
      simp
    | succ k ih =>
      have hcons : prodC (k + 1) f = C (f 0) * prodC k (f ∘ Fin.succ) := by
        simp [prodC, List.ofFn_succ]
      rw [hcons]
      exact Submonoid.mul_mem _
        ((hCH (f 0)).mem_unitaryGroup_of_mul_self (hC2 (f 0))) (ih (f ∘ Fin.succ))
  have hprodB_comm_C : ∀ k f φ, Commute (prodB k f) (C φ) := by
    intro k f φ
    induction k with
    | zero =>
      change Commute (List.ofFn fun i : Fin 0 => B (f i)).prod (C φ)
      simp
    | succ k ih =>
      have hcons : prodB (k + 1) f = B (f 0) * prodB k (f ∘ Fin.succ) := by
        simp [prodB, List.ofFn_succ]
      rw [hcons]
      exact (hBC (f 0) φ).mul_left (ih (f ∘ Fin.succ))
  have hprodB_comm_Q : ∀ k f φ, Commute (prodB k f) (Q φ) := by
    intro k f φ
    induction k with
    | zero =>
      change Commute (List.ofFn fun i : Fin 0 => B (f i)).prod (Q φ)
      simp
    | succ k ih =>
      have hcons : prodB (k + 1) f = B (f 0) * prodB k (f ∘ Fin.succ) := by
        simp [prodB, List.ofFn_succ]
      rw [hcons]
      exact (hQB φ (f 0)).symm.mul_left (ih (f ∘ Fin.succ))
  have hprodC_comm_B : ∀ k f φ, Commute (prodC k f) (B φ) := by
    intro k f φ
    induction k with
    | zero =>
      change Commute (List.ofFn fun i : Fin 0 => C (f i)).prod (B φ)
      simp
    | succ k ih =>
      have hcons : prodC (k + 1) f = C (f 0) * prodC k (f ∘ Fin.succ) := by
        simp [prodC, List.ofFn_succ]
      rw [hcons]
      exact (hBC φ (f 0)).symm.mul_left (ih (f ∘ Fin.succ))
  have hprodC_comm_Q : ∀ k f φ, Commute (prodC k f) (Q φ) := by
    intro k f φ
    induction k with
    | zero =>
      change Commute (List.ofFn fun i : Fin 0 => C (f i)).prod (Q φ)
      simp
    | succ k ih =>
      have hcons : prodC (k + 1) f = C (f 0) * prodC k (f ∘ Fin.succ) := by
        simp [prodC, List.ofFn_succ]
      rw [hcons]
      exact (hQC φ (f 0)).symm.mul_left (ih (f ∘ Fin.succ))
  have hprodB_comm_prodC : ∀ k f, Commute (prodB k f) (prodC k f) := by
    intro k f
    have hgen : ∀ m (g : Fin m → Θ) k (f : Fin k → Θ), Commute (prodB k f) (prodC m g) := by
      intro m
      induction m with
      | zero =>
        intro g k f
        change Commute (prodB k f) (List.ofFn fun i : Fin 0 => C (g i)).prod
        simp
      | succ m ih =>
        intro g k f
        have hcons : prodC (m + 1) g = C (g 0) * prodC m (g ∘ Fin.succ) := by
          simp [prodC, List.ofFn_succ]
        rw [hcons]
        exact (hprodB_comm_C k f (g 0)).mul_right (ih (g ∘ Fin.succ) k f)
    exact hgen k f k f
  have hpow_expand : ∀ k : ℕ, (∑ θ : Θ, B θ * C θ) ^ k =
      ∑ f : Fin k → Θ, prodB k f * prodC k f := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, prodB, prodC, List.ofFn_zero, List.prod_nil, Matrix.mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]
    | succ k ih =>
      rw [pow_succ', ih, Matrix.sum_mul]
      simp_rw [Matrix.mul_sum]
      let e : (Θ × (Fin k → Θ)) ≃ (Fin (k + 1) → Θ) := (Fin.consEquiv (fun _ => Θ))
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun ⟨θ, f⟩ => ?_
      have hBcons : prodB (k + 1) (e (θ, f)) = B θ * prodB k f := by
        simp [prodB, e, List.ofFn_succ]
      have hCcons : prodC (k + 1) (e (θ, f)) = C θ * prodC k f := by
        simp [prodC, e, List.ofFn_succ]
      rw [hBcons, hCcons]
      calc (B θ * C θ) * (prodB k f * prodC k f)
          = B θ * (C θ * prodB k f) * prodC k f := by simp only [Matrix.mul_assoc]
        _ = B θ * (prodB k f * C θ) * prodC k f := by rw [(hprodB_comm_C k f θ).symm.eq]
        _ = (B θ * prodB k f) * (C θ * prodC k f) := by simp only [Matrix.mul_assoc]
  -- Commute prodC past S_B and prodB past S_C.
  have hcomm_prodC_SB : ∀ f : Fin ℓ → Θ, Commute (opSB Q B) (prodC ℓ f) := by
    intro f
    rw [opSB]
    refine (Commute.sum_left Finset.univ _ _ fun θ _ => ?_).smul_left _
    exact (hprodC_comm_Q ℓ f θ).symm.mul_left (hprodC_comm_B ℓ f θ).symm
  have hcomm_prodB_SC : ∀ f : Fin ℓ → Θ, Commute (prodB ℓ f) (opSC Q C) := by
    intro f
    rw [opSC]
    refine (Commute.sum_right Finset.univ _ _ fun θ _ => ?_).smul_right _
    exact (hprodB_comm_Q ℓ f θ).mul_right (hprodB_comm_C ℓ f θ)
  have hrew : opSB Q B * ((1 : Matrix ι ι ℂ) - (2 : ℂ) • opD B C) ^ ℓ * opSC Q C =
      (((Fintype.card Θ : ℂ) ^ ℓ)⁻¹) •
        ∑ f : Fin ℓ → Θ, prodC ℓ f * (opSB Q B * opSC Q C) * prodB ℓ f := by
    rw [hZ, smul_pow, inv_pow, hpow_expand, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    calc opSB Q B * (prodB ℓ f * prodC ℓ f) * opSC Q C
        = opSB Q B * (prodC ℓ f * prodB ℓ f) * opSC Q C := by rw [(hprodB_comm_prodC ℓ f).eq]
      _ = (opSB Q B * prodC ℓ f) * (prodB ℓ f * opSC Q C) := by simp only [Matrix.mul_assoc]
      _ = (prodC ℓ f * opSB Q B) * (opSC Q C * prodB ℓ f) := by
          rw [(hcomm_prodC_SB f).eq, (hcomm_prodB_SC f).eq]
      _ = prodC ℓ f * (opSB Q B * opSC Q C) * prodB ℓ f := by simp only [Matrix.mul_assoc]
  rw [hrew, map_smul, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, map_sum]
  have hbase := norm_opSB_mul_opSC_le hQH hBH hCH hQ2 hB2 hC2 hQB hQC hBC hQcomm
  have hsum_le : ‖∑ f : Fin ℓ → Θ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (prodC ℓ f * (opSB Q B * opSC Q C) * prodB ℓ f)‖ ≤
      (Fintype.card Θ : ℝ) ^ ℓ *
        (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)) := by
    calc ‖∑ f : Fin ℓ → Θ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (prodC ℓ f * (opSB Q B * opSC Q C) * prodB ℓ f)‖
        ≤ ∑ f : Fin ℓ → Θ,
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (prodC ℓ f * (opSB Q B * opSC Q C) * prodB ℓ f)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _f : Fin ℓ → Θ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ) := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [opNorm_mul_unitary_right (hprodB_unit ℓ f),
            opNorm_mul_unitary_left (hprodC_unit ℓ f)]
          exact hbase
      _ = (Fintype.card Θ : ℝ) ^ ℓ *
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  calc ((Fintype.card Θ : ℝ) ^ ℓ)⁻¹ *
        ‖∑ f : Fin ℓ → Θ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (prodC ℓ f * (opSB Q B * opSC Q C) * prodB ℓ f)‖
      ≤ ((Fintype.card Θ : ℝ) ^ ℓ)⁻¹ *
          ((Fintype.card Θ : ℝ) ^ ℓ *
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ))) := by gcongr
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero ℓ hMpos.ne'), one_mul]

/-- **Corollary 5.6 (`cor:cross-resolvent`)**: for any `δ > 0`,
`‖S_B (D + δ I)⁻¹ S_C‖ ≤ (‖Γ‖ / M) / δ`. -/
theorem norm_opSB_mul_resolvent_mul_opSC_le [Nonempty Θ] [DecidableEq Θ]
    {Q B C : Θ → Matrix ι ι ℂ} {Γ : Matrix Θ Θ ℂ}
    (hQH : ∀ θ, (Q θ).IsHermitian) (hBH : ∀ θ, (B θ).IsHermitian)
    (hCH : ∀ θ, (C θ).IsHermitian)
    (hQ2 : ∀ θ, Q θ * Q θ = 1) (hB2 : ∀ θ, B θ * B θ = 1) (hC2 : ∀ θ, C θ * C θ = 1)
    (hQB : ∀ θ φ, Commute (Q θ) (B φ)) (hQC : ∀ θ φ, Commute (Q θ) (C φ))
    (hBC : ∀ θ φ, Commute (B θ) (C φ))
    (hQcomm : ∀ θ φ, Q θ * Q φ = Γ φ θ • (Q φ * Q θ))
    {δ : ℝ} (hδ : 0 < δ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (opSB Q B * (opD B C + (δ : ℂ) • 1)⁻¹ * opSC Q C)‖ ≤
      (‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)) / δ := by
  let clm := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
  let Z : Matrix ι ι ℂ := (1 : Matrix ι ι ℂ) - (2 : ℂ) • opD B C
  let r : ℝ := (1 + 2 * δ)⁻¹
  have h12δ : 0 < 1 + 2 * δ := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h12δ
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hcard : (Fintype.card Θ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hMpos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Bound ‖Z‖ ≤ 1, hence ‖r • clm Z‖ < 1.
  have hZ_eq : Z = ((Fintype.card Θ : ℂ)⁻¹) • ∑ θ : Θ, B θ * C θ := by
    dsimp only [Z]
    rw [opD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard]
    ring
  have hZ_norm : ‖clm Z‖ ≤ 1 := by
    rw [hZ_eq, map_smul, norm_smul, norm_inv, Complex.norm_natCast, map_sum]
    calc (Fintype.card Θ : ℝ)⁻¹ * ‖∑ θ : Θ, clm (B θ * C θ)‖
        ≤ (Fintype.card Θ : ℝ)⁻¹ * ∑ θ : Θ, ‖clm (B θ * C θ)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (Fintype.card Θ : ℝ)⁻¹ * ∑ _θ : Θ, (1 : ℝ) := by
          gcongr with θ
          exact opNorm_unitary_le_one
            ((isHermitian_mul_of_commute (hBH θ) (hCH θ) (hBC θ θ)).mem_unitaryGroup_of_mul_self
              (mul_self_of_commute (hB2 θ) (hC2 θ) (hBC θ θ)))
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hMpos.ne']
  let X : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := (r : ℂ) • clm Z
  have hX_lt : ‖X‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    calc r * ‖clm Z‖ ≤ r * 1 := by gcongr
      _ = r := mul_one r
      _ < 1 := hr_lt
  -- Neumann series: HasSum (fun ℓ => X ^ ℓ) (1 - X)⁻¹ʳ, and relate (1 - X)⁻¹ʳ to (D + δ I)⁻¹.
  have hDδ_pd : (opD B C + (δ : ℂ) • 1).PosDef := by
    have hD_psd := opD_posSemidef hBH hCH hB2 hC2 (fun θ => hBC θ θ)
    have hδ1 : ((δ : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
      have hs := (Matrix.PosDef.one (n := ι) (R := ℂ)).smul hδ
      have heq : δ • (1 : Matrix ι ι ℂ) = (δ : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rwa [heq] at hs
    exact posDef_of_posSemidef_add_posDef hD_psd hδ1
  have hfactor : clm (opD B C + (δ : ℂ) • 1) = (((1 + 2 * δ) / 2 : ℝ) : ℂ) • (1 - X) := by
    have hmat : opD B C + (δ : ℂ) • (1 : Matrix ι ι ℂ) =
        (((1 + 2 * δ) / 2 : ℝ) : ℂ) • (1 - (r : ℂ) • Z) := by
      ext i j
      simp only [Z, r, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      have h12c : (1 + 2 * (δ : ℂ)) ≠ 0 := by exact_mod_cast h12δ.ne'
      field_simp [h12c]
      ring
    rw [hmat, map_smul, map_sub, map_one, map_smul]
  have hgeom : HasSum (fun ℓ : ℕ => X ^ ℓ) (Ring.inverse (1 - X)) :=
    hasSum_geom_series_inverse X hX_lt
  have hinv_eq : clm (opD B C + (δ : ℂ) • 1)⁻¹ = ((2 * r : ℝ) : ℂ) • Ring.inverse (1 - X) := by
    have hmul_id : clm (opD B C + (δ : ℂ) • 1) * clm (opD B C + (δ : ℂ) • 1)⁻¹ = 1 := by
      rw [← map_mul, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hDδ_pd.isUnit), map_one]
    have hmul_left : Ring.inverse (1 - X) * (1 - X) = 1 :=
      Ring.inverse_mul_cancel (1 - X) (Units.oneSub X hX_lt).isUnit
    have h12c : (((1 + 2 * δ) / 2 : ℝ) : ℂ) * ((2 * r : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have : (1 + 2 * δ) / 2 * (2 * r) = 1 := by
        dsimp [r]; field_simp [h12δ.ne']
      rw [this, Complex.ofReal_one]
    calc clm (opD B C + (δ : ℂ) • 1)⁻¹
        = 1 * clm (opD B C + (δ : ℂ) • 1)⁻¹ := (one_mul _).symm
      _ = (((2 * r : ℝ) : ℂ) • Ring.inverse (1 - X)) * ((((1 + 2 * δ) / 2 : ℝ) : ℂ) • (1 - X)) *
            clm (opD B C + (δ : ℂ) • 1)⁻¹ := by
          rw [smul_mul_smul_comm, mul_comm ((2 * r : ℝ) : ℂ), h12c, one_smul, hmul_left]
      _ = (((2 * r : ℝ) : ℂ) • Ring.inverse (1 - X)) *
            (clm (opD B C + (δ : ℂ) • 1) * clm (opD B C + (δ : ℂ) • 1)⁻¹) := by
          rw [mul_assoc, hfactor]
      _ = ((2 * r : ℝ) : ℂ) • Ring.inverse (1 - X) := by rw [hmul_id, mul_one]
  -- Multiply the Neumann series on the left by S_B and right by S_C.
  let f : ℕ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := fun ℓ =>
    ((2 * r : ℝ) : ℂ) • (clm (opSB Q B) * X ^ ℓ * clm (opSC Q C))
  have hf_sum : HasSum f (clm (opSB Q B * (opD B C + (δ : ℂ) • 1)⁻¹ * opSC Q C)) := by
    have h1 := hgeom.mul_left (clm (opSB Q B))
    have h2 := h1.mul_right (clm (opSC Q C))
    have h3 := h2.const_smul ((2 * r : ℝ) : ℂ)
    have htarget : ((2 * r : ℝ) : ℂ) • (clm (opSB Q B) * Ring.inverse (1 - X) * clm (opSC Q C)) =
        clm (opSB Q B * (opD B C + (δ : ℂ) • 1)⁻¹ * opSC Q C) := by
      rw [map_mul, map_mul, hinv_eq, mul_smul_comm, smul_mul_assoc]
    rw [htarget] at h3
    exact h3
  -- Bound each term using Corollary 5.5 (cor:Z-moments).
  let ε : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Γ‖ / (Fintype.card Θ : ℝ)
  have hε_nn : 0 ≤ ε := by positivity
  have hterm_le : ∀ ℓ : ℕ, ‖f ℓ‖ ≤ (2 * r * ε) * r ^ ℓ := by
    intro ℓ
    have hXpow : X ^ ℓ = ((r ^ ℓ : ℝ) : ℂ) • clm (Z ^ ℓ) := by
      simp only [X, smul_pow, map_pow, Complex.ofReal_pow]
    have hf_eq : f ℓ = ((2 * r * r ^ ℓ : ℝ) : ℂ) • clm (opSB Q B * Z ^ ℓ * opSC Q C) := by
      simp only [f, hXpow, mul_smul_comm, smul_mul_assoc, smul_smul, map_mul,
        Complex.ofReal_mul]
    rw [hf_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcor : ‖clm (opSB Q B * Z ^ ℓ * opSC Q C)‖ ≤ ε :=
      norm_opSB_mul_pow_mul_opSC_le hQH hBH hCH hQ2 hB2 hC2 hQB hQC hBC hQcomm ℓ
    calc 2 * r * r ^ ℓ * ‖clm (opSB Q B * Z ^ ℓ * opSC Q C)‖
        ≤ 2 * r * r ^ ℓ * ε := by gcongr
      _ = (2 * r * ε) * r ^ ℓ := by ring
  have hgeom_real : HasSum (fun ℓ : ℕ => (2 * r * ε) * r ^ ℓ) (ε / δ) := by
    have hg := (hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_left (2 * r * ε)
    have hval : (2 * r * ε) * (1 - r)⁻¹ = ε / δ := by
      dsimp [r]
      have hsub : 1 - (1 + 2 * δ)⁻¹ = 2 * δ / (1 + 2 * δ) := by
        field_simp [h12δ.ne']
        ring
      rw [hsub]
      field_simp [h12δ.ne', hδ.ne']
    rwa [hval] at hg
  have hnorm_sum := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    hterm_le hgeom_real.summable)
  rw [hf_sum.tsum_eq] at hnorm_sum
  calc ‖clm (opSB Q B * (opD B C + (δ : ℂ) • 1)⁻¹ * opSC Q C)‖
      ≤ ∑' ℓ : ℕ, ‖f ℓ‖ := hnorm_sum
    _ ≤ ∑' ℓ : ℕ, (2 * r * ε) * r ^ ℓ :=
        Summable.tsum_le_tsum hterm_le
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_real.summable)
          hgeom_real.summable
    _ = ε / δ := hgeom_real.tsum_eq

end AbstractOperators

end Papers.arxiv_2607_21811
