module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Kumar Ray, "Unique operator space
   structures on a family of two dimensional Banach spaces", arXiv:2610.04608,
   https://arxiv.org/abs/2610.04608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04608.ComplexRealification
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Algebra.Star.FormLocalization
public import Mathlib.Algebra.Polynomial.AlgebraMap

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.OperatorPolynomialRiesz
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Quadratic Operator Pencil Completion and the Gram Corollary

This module formalizes Section 3 of `arXiv:2610.04608`, establishing the operator-valued
half-line Riesz representation, positive-block contraction factorization, real and complex
quadratic operator pencil completion, and the Gram dilation corollary under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04608.operatorPolynomial_nonneg_iff_exists_sum_hermitianSquares`:
  half-line `[0, ∞)` Riesz representation for real-Hilbert-space operator polynomials
  (`prop:operator Riesz type`).
- `Papers.arxiv_2610_04608.isPositive_blockOp_iff_exists_contraction_factor`: contraction
  factorization `X = CFC.sqrt P ∘L K ∘L CFC.sqrt Q` for positive `2 × 2` block operators
  (`lem:positive-block`).
- `Papers.arxiv_2610_04608.pencil_nonneg_tfae_real` and
  `Papers.arxiv_2610_04608.pencil_nonneg_tfae_complex`: three-way equivalence between quadratic
  operator pencil positivity `0 ≤ P + t • S + t^2 • Q` on `[0, ∞)`, contraction coupling
  `CFC.sqrt P ∘L K ∘L CFC.sqrt Q + CFC.sqrt Q ∘L K† ∘L CFC.sqrt P ≤ S`, and positive block
  completion (`lem:completion`).
- `Papers.arxiv_2610_04608.exists_contraction_re_ge_and_blockOp_ge_gram`: construction of a
  contraction `T` with `Re T ≥ c • 1` dominating the Gram block of `(A, B)` (`cor:gram`).

## Source correspondence

Cites `circular_arcs_revised__2_.tex` (`arXiv:2610.04608`):
- Section 3: `prop:operator Riesz type`, `lem:positive-block`, `lem:completion`
  (`\eqref{eq:pencil}`, `\eqref{eq:coupling}`, `\eqref{eq:block}`), `cor:gram`
  (`\eqref{eq:test}`, `\eqref{eq:gram}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04608

open ContinuousLinearMap
open scoped ComplexOrder InnerProduct InnerProductSpace

/-! ### 1. Operator-Valued Riesz Representation on `[0, ∞)` -/

/-- An operator polynomial `F : Polynomial (H →L[ℝ] H)` satisfies `0 ≤ F(t)` for all `t ≥ 0`
if and only if `F = ∑ i, star (U i) * U i + X * ∑ j, star (V j) * V j` for finitely many
operator polynomials `U i` and `V j` (`prop:operator Riesz type`). Note that positivity on
`[0, ∞)` automatically forces every coefficient `F.coeff k` to be self-adjoint
(`ContinuousLinearMap.isSelfAdjoint_coeff_of_forall_eval_nonneg`). -/
theorem operatorPolynomial_nonneg_iff_exists_sum_hermitianSquares
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Polynomial (H →L[ℝ] H)) :
    (∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ (H →L[ℝ] H) t)) ↔
      ∃ (n m : ℕ) (U : Fin n → Polynomial (H →L[ℝ] H))
          (V : Fin m → Polynomial (H →L[ℝ] H)),
        F = (∑ i : Fin n, star (U i) * U i) +
            Polynomial.X * (∑ j : Fin m, star (V j) * V j) := by
  constructor
  · intro hF
    obtain ⟨n, m, U, V, hF_eq, -, -⟩ :=
      ContinuousLinearMap.exists_sum_star_mul_self_add_X_mul_of_nonneg F hF
    exact ⟨n, m, U, V, hF_eq⟩
  · rintro ⟨n, m, U, V, rfl⟩ t ht
    rw [ContinuousLinearMap.eval_sum_star_mul_self_add_X_mul,
      ContinuousLinearMap.nonneg_iff_isPositive]
    exact (ContinuousLinearMap.isPositive_sum Finset.univ fun i _ ↦
      ContinuousLinearMap.isPositive_adjoint_comp_self _).add
      ((ContinuousLinearMap.isPositive_sum Finset.univ fun j _ ↦
        ContinuousLinearMap.isPositive_adjoint_comp_self _).smul_of_nonneg ht)

/-! ### 2. Positive-Block Factorization -/

/-- Positive-block factorization (`lem:positive-block`): for positive operators `P` and `Q` on
complete Hilbert spaces `H₁` and `H₂` over `𝕜` (`[RCLike 𝕜]`), `0 ≤ blockOp P X X.adjoint Q`
if and only if `X = CFC.sqrt P ∘L K ∘L CFC.sqrt Q` for some contraction `K : H₂ →L[𝕜] H₁`
(`‖K‖ ≤ 1`). -/
theorem isPositive_blockOp_iff_exists_contraction_factor
    {𝕜 : Type*} [RCLike 𝕜]
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [Algebra ℝ (H₁ →L[𝕜] H₁)] [IsScalarTower ℝ 𝕜 (H₁ →L[𝕜] H₁)]
    [Algebra ℝ (H₂ →L[𝕜] H₂)] [IsScalarTower ℝ 𝕜 (H₂ →L[𝕜] H₂)]
    {P : H₁ →L[𝕜] H₁} {Q : H₂ →L[𝕜] H₂} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (X : H₂ →L[𝕜] H₁) :
    0 ≤ ContinuousLinearMap.blockOp P X X.adjoint Q ↔
      ∃ K : H₂ →L[𝕜] H₁, ‖K‖ ≤ 1 ∧ X = CFC.sqrt P ∘L K ∘L CFC.sqrt Q := by
  have hPsqrt : (CFC.sqrt P).adjoint = CFC.sqrt P :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)).isSelfAdjoint.adjoint_eq
  have hQsqrt : (CFC.sqrt Q).adjoint = CFC.sqrt Q :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)).isSelfAdjoint.adjoint_eq
  have hiff := ContinuousLinearMap.blockOp_nonneg_iff_exists_contraction_comp_sqrt
    hP hQ X.adjoint
  rw [adjoint_adjoint] at hiff
  rw [hiff]
  constructor
  · rintro ⟨K₀, hK₀, hXadj⟩
    refine ⟨K₀.adjoint, by rwa [adjoint.norm_map], ?_⟩
    calc X = X.adjoint.adjoint := (adjoint_adjoint X).symm
      _ = (CFC.sqrt Q ∘L K₀ ∘L CFC.sqrt P).adjoint := congrArg adjoint hXadj
      _ = CFC.sqrt P ∘L K₀.adjoint ∘L CFC.sqrt Q := by
        rw [adjoint_comp, adjoint_comp, hPsqrt, hQsqrt, comp_assoc]
  · rintro ⟨K, hK, rfl⟩
    refine ⟨K.adjoint, by rwa [adjoint.norm_map], ?_⟩
    rw [adjoint_comp, adjoint_comp, hPsqrt, hQsqrt, comp_assoc]

/-! ### 3. Quadratic Operator Pencil Completion -/

private lemma blockOp_sum {𝕜 E₁ E₂ F₁ F₂ ι : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
    [Module 𝕜 E₁] [Module 𝕜 E₂] [Module 𝕜 F₁] [Module 𝕜 F₂]
    (s : Finset ι) (A : ι → E₁ →L[𝕜] F₁) (B : ι → E₂ →L[𝕜] F₁)
    (C : ι → E₁ →L[𝕜] F₂) (D : ι → E₂ →L[𝕜] F₂) :
    blockOp (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) (∑ i ∈ s, D i) =
      ∑ i ∈ s, blockOp (A i) (B i) (C i) (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockOp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.sum_insert ha, Finset.sum_insert ha, blockOp_add, ih]

private lemma forall_pencil_nonneg_of_blockOp
    {𝕜 : Type*} [RCLike 𝕜]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {P Q S : H →L[𝕜] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : IsSelfAdjoint S)
    (X : H →L[𝕜] H) (hblk : 0 ≤ blockOp P X X.adjoint Q) (hXS : X + X.adjoint ≤ S)
    (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ P + (t : 𝕜) • S + ((t ^ 2 : ℝ) : 𝕜) • Q := by
  have hPpos := nonneg_iff_isPositive.mp hP
  have hQpos := nonneg_iff_isPositive.mp hQ
  have hblk_pos := nonneg_iff_isPositive.mp hblk
  have hXS_pos := le_def.mp hXS
  have hsa : IsSelfAdjoint (P + (t : 𝕜) • S + ((t ^ 2 : ℝ) : 𝕜) • Q) := by
    rw [isSelfAdjoint_iff, star_add, star_add, star_smul, star_smul,
      RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_ofReal,
      hPpos.isSelfAdjoint.star_eq, hS.star_eq, hQpos.isSelfAdjoint.star_eq]
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩)
  rw [reApplyInnerSelf, inner_re_symm]
  let v : WithLp 2 (H × H) := WithLp.toLp 2 (x, (t : 𝕜) • x)
  have hv_nonneg : 0 ≤ RCLike.re ⟪v, blockOp P X X.adjoint Q v⟫_𝕜 :=
    hblk_pos.re_inner_nonneg_right v
  have hv_eq : RCLike.re ⟪v, blockOp P X X.adjoint Q v⟫_𝕜 =
      RCLike.re ⟪x, P x⟫_𝕜 + t * (RCLike.re ⟪x, X x⟫_𝕜 + RCLike.re ⟪x, X.adjoint x⟫_𝕜) +
        t ^ 2 * RCLike.re ⟪x, Q x⟫_𝕜 := by
    have h1 : ⟪v, blockOp P X X.adjoint Q v⟫_𝕜 =
        ⟪x, P x⟫_𝕜 + ⟪x, X ((t : 𝕜) • x)⟫_𝕜 +
          ⟪(t : 𝕜) • x, X.adjoint x⟫_𝕜 + ⟪(t : 𝕜) • x, Q ((t : 𝕜) • x)⟫_𝕜 := by
      simpa [v] using inner_blockOp_apply P X X.adjoint Q v v
    have hre1 : RCLike.re ⟪x, X ((t : 𝕜) • x)⟫_𝕜 = t * RCLike.re ⟪x, X x⟫_𝕜 := by
      rw [map_smul, inner_smul_right, RCLike.re_ofReal_mul]
    have hre2 : RCLike.re ⟪(t : 𝕜) • x, X.adjoint x⟫_𝕜 = t * RCLike.re ⟪x, X.adjoint x⟫_𝕜 := by
      rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    have hre3 :
        RCLike.re ⟪(t : 𝕜) • x, Q ((t : 𝕜) • x)⟫_𝕜 = t ^ 2 * RCLike.re ⟪x, Q x⟫_𝕜 := by
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
        ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
      ring
    rw [h1, map_add, map_add, map_add, hre1, hre2, hre3]
    ring
  have hXS_x : 0 ≤ RCLike.re ⟪x, (S - (X + X.adjoint)) x⟫_𝕜 :=
    hXS_pos.re_inner_nonneg_right x
  have hXS_re : RCLike.re ⟪x, X x⟫_𝕜 + RCLike.re ⟪x, X.adjoint x⟫_𝕜 ≤ RCLike.re ⟪x, S x⟫_𝕜 := by
    simp only [sub_apply, add_apply, inner_sub_right, inner_add_right, map_sub, map_add,
      sub_nonneg] at hXS_x
    exact hXS_x
  have hpen : RCLike.re ⟪x, (P + (t : 𝕜) • S + ((t ^ 2 : ℝ) : 𝕜) • Q) x⟫_𝕜 =
      RCLike.re ⟪x, P x⟫_𝕜 + t * RCLike.re ⟪x, S x⟫_𝕜 + t ^ 2 * RCLike.re ⟪x, Q x⟫_𝕜 := by
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, map_add,
      RCLike.re_ofReal_mul]
  have hmul : t * (RCLike.re ⟪x, X x⟫_𝕜 + RCLike.re ⟪x, X.adjoint x⟫_𝕜) ≤
      t * RCLike.re ⟪x, S x⟫_𝕜 :=
    mul_le_mul_of_nonneg_left hXS_re ht
  linarith

private lemma coeff_sum {ι A : Type*} [Semiring A] (s : Finset ι) (f : ι → Polynomial A)
    (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum ({ toFun := fun p : Polynomial A ↦ p.coeff n
             map_zero' := Polynomial.coeff_zero n
             map_add' := fun p q ↦ Polynomial.coeff_add p q n } : Polynomial A →+ A) f s

private lemma coeff_zero_of_mul {A : Type*} [Semiring A] (p q : Polynomial A) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma coeff_two_of_mul {A : Type*} [Semiring A] (p q : Polynomial A) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ p.coeff i * q.coeff j) 2]
  simp [Finset.sum_range_succ, add_assoc]

private lemma coeff_one_of_mul {A : Type*} [Semiring A] (p q : Polynomial A) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ p.coeff i * q.coeff j) 1]
  simp [Finset.sum_range_succ]

private lemma real_pencil_exists_blockOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P Q S : H →L[ℝ] H}
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ P + t • S + (t ^ 2) • Q) :
    ∃ X : H →L[ℝ] H,
      0 ≤ ContinuousLinearMap.blockOp P X X.adjoint Q ∧ X + X.adjoint ≤ S := by
  let F : Polynomial (H →L[ℝ] H) :=
    Polynomial.C P + Polynomial.C S * Polynomial.X + Polynomial.C Q * Polynomial.X ^ 2
  have hF_eval (t : ℝ) : F.eval (algebraMap ℝ (H →L[ℝ] H) t) = P + t • S + (t ^ 2) • Q := by
    dsimp [F]
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_C_mul,
      Polynomial.eval_C_mul, Polynomial.eval_X, Polynomial.eval_X_pow, ← map_pow,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_smul_comm, mul_one, mul_one]
  have hF_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.eval (algebraMap ℝ (H →L[ℝ] H) t) := fun t ht ↦ by
    rw [hF_eval t]
    exact hpos t ht
  obtain ⟨n, m, U, V, hF_eq, hU_deg, hV_deg⟩ :=
    ContinuousLinearMap.exists_sum_star_mul_self_add_X_mul_of_nonneg F hF_nonneg
  have hX_deg : (Polynomial.X : Polynomial (H →L[ℝ] H)).natDegree ≤ 1 :=
    Polynomial.natDegree_X_le
  have hF_deg : F.natDegree ≤ 2 := by
    dsimp [F]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
    · have hX2 : ((Polynomial.X : Polynomial (H →L[ℝ] H)) ^ 2).natDegree ≤ 2 :=
        (Polynomial.natDegree_pow_le (p := Polynomial.X) (n := 2)).trans (by omega)
      exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
  have hU_deg_le (i : Fin n) : (U i).natDegree ≤ 1 := by
    have hi := (hU_deg i).trans hF_deg
    omega
  have hV_deg_zero (j : Fin m) : (V j).natDegree = 0 := by
    rcases hV_deg j with h0 | hle
    · simp [h0]
    · have hj := hle.trans hF_deg
      omega
  have hU_coeff2 (i : Fin n) : (U i).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt (hU_deg_le i) (by decide))
  have hV_coeff1 (j : Fin m) : (V j).coeff 1 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt (hV_deg_zero j).le (by decide))
  let A : Fin n → (H →L[ℝ] H) := fun i ↦ (U i).coeff 0
  let B : Fin n → (H →L[ℝ] H) := fun i ↦ (U i).coeff 1
  let C : Fin m → (H →L[ℝ] H) := fun j ↦ (V j).coeff 0
  have hF0 : F.coeff 0 = P := by
    simp [F, Polynomial.coeff_C, Polynomial.coeff_X_pow]
  have hF1 : F.coeff 1 = S := by
    simp [F, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hF2 : F.coeff 2 = Q := by
    simp [F, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hP_eq : P = ∑ i : Fin n, (A i).adjoint ∘L A i := by
    have h0 := congrArg (fun p : Polynomial (H →L[ℝ] H) ↦ p.coeff 0) hF_eq
    rw [hF0, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero, coeff_sum] at h0
    refine h0.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [coeff_zero_of_mul, Polynomial.coeff_star, star_eq_adjoint, mul_def]
  have hQ_eq : Q = ∑ i : Fin n, (B i).adjoint ∘L B i := by
    have h2 := congrArg (fun p : Polynomial (H →L[ℝ] H) ↦ p.coeff 2) hF_eq
    rw [hF2, Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_sum, coeff_sum] at h2
    have hV_zero : (∑ j : Fin m, (star (V j) * V j).coeff 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [coeff_one_of_mul, Polynomial.coeff_star, Polynomial.coeff_star, hV_coeff1 j,
          star_zero, mul_zero, zero_mul, add_zero]
    rw [hV_zero, add_zero] at h2
    refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [coeff_two_of_mul, Polynomial.coeff_star, Polynomial.coeff_star, Polynomial.coeff_star,
      hU_coeff2 i, star_zero, mul_zero, zero_mul, zero_add, add_zero, star_eq_adjoint, mul_def]
  let X : H →L[ℝ] H := ∑ i : Fin n, (A i).adjoint ∘L B i
  let Z : H →L[ℝ] H := ∑ j : Fin m, (C j).adjoint ∘L C j
  have hS_eq : S = X + X.adjoint + Z := by
    have h1 := congrArg (fun p : Polynomial (H →L[ℝ] H) ↦ p.coeff 1) hF_eq
    rw [hF1, Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_sum, coeff_sum] at h1
    have hU_sum : (∑ i : Fin n, (star (U i) * U i).coeff 1) = X + X.adjoint := by
      have hterm (i : Fin n) :
          (star (U i) * U i).coeff 1 = (A i).adjoint ∘L B i + (B i).adjoint ∘L A i := by
        rw [coeff_one_of_mul, Polynomial.coeff_star, Polynomial.coeff_star, star_eq_adjoint,
          star_eq_adjoint, mul_def, mul_def]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [adjoint_comp, adjoint_adjoint]
    have hV_sum : (∑ j : Fin m, (star (V j) * V j).coeff 0) = Z := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_zero_of_mul, Polynomial.coeff_star, star_eq_adjoint, mul_def]
    rw [hU_sum, hV_sum] at h1
    exact h1
  refine ⟨X, ?_, ?_⟩
  · have hXadj : X.adjoint = ∑ i : Fin n, (B i).adjoint ∘L A i := by
      dsimp [X]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [adjoint_comp, adjoint_adjoint]
    rw [hP_eq, hQ_eq, hXadj]
    change 0 ≤ blockOp (∑ i : Fin n, (A i).adjoint ∘L A i)
      (∑ i : Fin n, (A i).adjoint ∘L B i)
      (∑ i : Fin n, (B i).adjoint ∘L A i)
      (∑ i : Fin n, (B i).adjoint ∘L B i)
    rw [blockOp_sum]
    exact nonneg_iff_isPositive.mpr <| isPositive_sum Finset.univ fun i _ ↦
      nonneg_iff_isPositive.mp (blockOp_adjoint_comp_nonneg (B i) (A i))
  · rw [le_def, hS_eq, add_sub_cancel_left]
    exact isPositive_sum Finset.univ fun j _ ↦ isPositive_adjoint_comp_self (C j)

/-- Three-way completion characterization for quadratic operator pencils on a real Hilbert space
(`lem:completion`, real case): positivity of `P + t • S + t^2 • Q` on `[0, ∞)`
(`\eqref{eq:pencil}`), existence of a contraction `K` satisfying the coupling bound
`\eqref{eq:coupling}`, and existence of a positive `2 × 2` block completion `\eqref{eq:block}`
are equivalent. -/
theorem pencil_nonneg_tfae_real
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P Q S : H →L[ℝ] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : IsSelfAdjoint S) :
    [∀ t : ℝ, 0 ≤ t → 0 ≤ P + t • S + (t ^ 2) • Q,
      ∃ K : H →L[ℝ] H, ‖K‖ ≤ 1 ∧
        CFC.sqrt P ∘L K ∘L CFC.sqrt Q + CFC.sqrt Q ∘L K.adjoint ∘L CFC.sqrt P ≤ S,
      ∃ X : H →L[ℝ] H,
        0 ≤ ContinuousLinearMap.blockOp P X X.adjoint Q ∧ X + X.adjoint ≤ S].TFAE := by
  have hPsqrt : (CFC.sqrt P).adjoint = CFC.sqrt P :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)).isSelfAdjoint.adjoint_eq
  have hQsqrt : (CFC.sqrt Q).adjoint = CFC.sqrt Q :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)).isSelfAdjoint.adjoint_eq
  tfae_have 1 → 3 := fun hpos ↦ real_pencil_exists_blockOp hpos
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨K, hK, hK_le⟩
      refine ⟨CFC.sqrt P ∘L K ∘L CFC.sqrt Q, ?_, ?_⟩
      · exact (isPositive_blockOp_iff_exists_contraction_factor hP hQ _).mpr ⟨K, hK, rfl⟩
      · rwa [adjoint_comp, adjoint_comp, hPsqrt, hQsqrt, comp_assoc]
    · rintro ⟨X, hblk, hXS⟩
      obtain ⟨K, hK, rfl⟩ :=
        (isPositive_blockOp_iff_exists_contraction_factor hP hQ X).mp hblk
      refine ⟨K, hK, ?_⟩
      rwa [adjoint_comp, adjoint_comp, hPsqrt, hQsqrt, comp_assoc] at hXS
  tfae_have 3 → 1 := by
    rintro ⟨X, hblk, hXS⟩ t ht
    exact forall_pencil_nonneg_of_blockOp hP hQ hS X hblk hXS t ht
  tfae_finish

private lemma opRealify_smul_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : ℝ) (T : H →L[ℂ] H) :
    RealificationHilbert.opRealify ((t : ℂ) • T) = t • RealificationHilbert.opRealify T := by
  ext x
  change (t : ℂ) • T x.ofComplex = (t : ℂ) • T x.ofComplex
  rfl

private lemma complexSymmetrize_coupling_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q S : H →L[ℂ] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (K₀ : RealificationHilbert H →L[ℝ] RealificationHilbert H)
    (hineq₀ :
      CFC.sqrt (RealificationHilbert.opRealify P) ∘L K₀ ∘L
          CFC.sqrt (RealificationHilbert.opRealify Q) +
        CFC.sqrt (RealificationHilbert.opRealify Q) ∘L K₀.adjoint ∘L
          CFC.sqrt (RealificationHilbert.opRealify P) ≤
      RealificationHilbert.opRealify S) :
    CFC.sqrt P ∘L RealificationHilbert.complexSymmetrize K₀ ∘L CFC.sqrt Q +
        CFC.sqrt Q ∘L (RealificationHilbert.complexSymmetrize K₀).adjoint ∘L CFC.sqrt P ≤
      S := by
  let J := RealificationHilbert.complexJ H
  let K := RealificationHilbert.complexSymmetrize K₀
  have hP_sqrt : CFC.sqrt (RealificationHilbert.opRealify P) =
      RealificationHilbert.opRealify (CFC.sqrt P) :=
    (RealificationHilbert.opRealify_sqrt hP).symm
  have hQ_sqrt : CFC.sqrt (RealificationHilbert.opRealify Q) =
      RealificationHilbert.opRealify (CFC.sqrt Q) :=
    (RealificationHilbert.opRealify_sqrt hQ).symm
  rw [hP_sqrt, hQ_sqrt] at hineq₀
  let A₀ : RealificationHilbert H →L[ℝ] RealificationHilbert H :=
    RealificationHilbert.opRealify (CFC.sqrt P) ∘L K₀ ∘L
        RealificationHilbert.opRealify (CFC.sqrt Q) +
      RealificationHilbert.opRealify (CFC.sqrt Q) ∘L K₀.adjoint ∘L
        RealificationHilbert.opRealify (CFC.sqrt P)
  let D : RealificationHilbert H →L[ℝ] RealificationHilbert H :=
    RealificationHilbert.opRealify S - A₀
  have hD : D.IsPositive := le_def.mp hineq₀
  have havg_pos : ((1 / 2 : ℝ) • (D + J.adjoint ∘L D ∘L J)).IsPositive :=
    (hD.add (hD.adjoint_conj J)).smul_of_nonneg (by positivity)
  have hJ_adj : J.adjoint = -J := RealificationHilbert.adjoint_complexJ
  have hJ_sq : J ∘L J = -1 := RealificationHilbert.complexJ_comp_complexJ H
  have hcomm_left (T : H →L[ℂ] H) :
      J ∘L RealificationHilbert.opRealify T = RealificationHilbert.opRealify T ∘L J :=
    (RealificationHilbert.opRealify_comp_complexJ T).symm
  have hcomm_conj (T : H →L[ℂ] H) :
      J.adjoint ∘L RealificationHilbert.opRealify T ∘L J =
        RealificationHilbert.opRealify T := by
    rw [hJ_adj, neg_comp, RealificationHilbert.opRealify_comp_complexJ T, ← comp_assoc, hJ_sq,
      neg_comp, one_def, id_comp, neg_neg]
  have hK_eq : RealificationHilbert.opRealify K = (1 / 2 : ℝ) • (K₀ - J ∘L K₀ ∘L J) :=
    RealificationHilbert.opRealify_complexSymmetrize K₀
  have hKadj_eq : (RealificationHilbert.opRealify K).adjoint =
      (1 / 2 : ℝ) • (K₀.adjoint - J ∘L K₀.adjoint ∘L J) := by
    rw [hK_eq, map_smul, map_sub, adjoint_comp, adjoint_comp, hJ_adj, comp_assoc]
    simp only [comp_neg, neg_comp, neg_neg]
  have hJD_eq : J.adjoint ∘L A₀ ∘L J =
      -(RealificationHilbert.opRealify (CFC.sqrt P) ∘L (J ∘L K₀ ∘L J) ∘L
          RealificationHilbert.opRealify (CFC.sqrt Q)) -
        RealificationHilbert.opRealify (CFC.sqrt Q) ∘L (J ∘L K₀.adjoint ∘L J) ∘L
          RealificationHilbert.opRealify (CFC.sqrt P) := by
    have ht1 : J.adjoint ∘L (RealificationHilbert.opRealify (CFC.sqrt P) ∘L K₀ ∘L
          RealificationHilbert.opRealify (CFC.sqrt Q)) ∘L J =
        -(RealificationHilbert.opRealify (CFC.sqrt P) ∘L (J ∘L K₀ ∘L J) ∘L
          RealificationHilbert.opRealify (CFC.sqrt Q)) := by
      calc J.adjoint ∘L (RealificationHilbert.opRealify (CFC.sqrt P) ∘L K₀ ∘L
              RealificationHilbert.opRealify (CFC.sqrt Q)) ∘L J
          = (-J) ∘L ((RealificationHilbert.opRealify (CFC.sqrt P) ∘L K₀ ∘L
              RealificationHilbert.opRealify (CFC.sqrt Q)) ∘L J) := by
              rw [hJ_adj, comp_assoc]
        _ = -((J ∘L RealificationHilbert.opRealify (CFC.sqrt P)) ∘L K₀ ∘L
              (RealificationHilbert.opRealify (CFC.sqrt Q) ∘L J)) := by
              rw [neg_comp]; simp only [comp_assoc]
        _ = -((RealificationHilbert.opRealify (CFC.sqrt P) ∘L J) ∘L K₀ ∘L
              (J ∘L RealificationHilbert.opRealify (CFC.sqrt Q))) := by
              rw [hcomm_left (CFC.sqrt P),
                RealificationHilbert.opRealify_comp_complexJ (CFC.sqrt Q)]
        _ = -(RealificationHilbert.opRealify (CFC.sqrt P) ∘L (J ∘L K₀ ∘L J) ∘L
              RealificationHilbert.opRealify (CFC.sqrt Q)) := by simp only [comp_assoc]
    have ht2 : J.adjoint ∘L (RealificationHilbert.opRealify (CFC.sqrt Q) ∘L K₀.adjoint ∘L
          RealificationHilbert.opRealify (CFC.sqrt P)) ∘L J =
        -(RealificationHilbert.opRealify (CFC.sqrt Q) ∘L (J ∘L K₀.adjoint ∘L J) ∘L
          RealificationHilbert.opRealify (CFC.sqrt P)) := by
      calc J.adjoint ∘L (RealificationHilbert.opRealify (CFC.sqrt Q) ∘L K₀.adjoint ∘L
              RealificationHilbert.opRealify (CFC.sqrt P)) ∘L J
          = (-J) ∘L ((RealificationHilbert.opRealify (CFC.sqrt Q) ∘L K₀.adjoint ∘L
              RealificationHilbert.opRealify (CFC.sqrt P)) ∘L J) := by
              rw [hJ_adj, comp_assoc]
        _ = -((J ∘L RealificationHilbert.opRealify (CFC.sqrt Q)) ∘L K₀.adjoint ∘L
              (RealificationHilbert.opRealify (CFC.sqrt P) ∘L J)) := by
              rw [neg_comp]; simp only [comp_assoc]
        _ = -((RealificationHilbert.opRealify (CFC.sqrt Q) ∘L J) ∘L K₀.adjoint ∘L
              (J ∘L RealificationHilbert.opRealify (CFC.sqrt P))) := by
              rw [hcomm_left (CFC.sqrt Q),
                RealificationHilbert.opRealify_comp_complexJ (CFC.sqrt P)]
        _ = -(RealificationHilbert.opRealify (CFC.sqrt Q) ∘L (J ∘L K₀.adjoint ∘L J) ∘L
              RealificationHilbert.opRealify (CFC.sqrt P)) := by simp only [comp_assoc]
    dsimp [A₀]
    rw [add_comp, comp_add, ht1, ht2]
    abel
  have havg_eq : (1 / 2 : ℝ) • (D + J.adjoint ∘L D ∘L J) =
      RealificationHilbert.opRealify
        (S - (CFC.sqrt P ∘L K ∘L CFC.sqrt Q + CFC.sqrt Q ∘L K.adjoint ∘L CFC.sqrt P)) := by
    have hD_conj :
        J.adjoint ∘L D ∘L J = RealificationHilbert.opRealify S - J.adjoint ∘L A₀ ∘L J := by
      dsimp [D]
      rw [sub_comp, comp_sub, hcomm_conj S]
    have hR_rhs : RealificationHilbert.opRealify
          (CFC.sqrt P ∘L K ∘L CFC.sqrt Q + CFC.sqrt Q ∘L K.adjoint ∘L CFC.sqrt P) =
        (1 / 2 : ℝ) • (A₀ + J.adjoint ∘L A₀ ∘L J) := by
      rw [RealificationHilbert.opRealify_add, RealificationHilbert.opRealify_comp,
        RealificationHilbert.opRealify_comp, RealificationHilbert.opRealify_comp,
        RealificationHilbert.opRealify_comp, ← RealificationHilbert.adjoint_opRealify,
        hKadj_eq, hK_eq]
      simp only [smul_comp, comp_smul, sub_comp, comp_sub]
      rw [← smul_add, hJD_eq]
      congr 1
      dsimp [A₀]
      abel
    rw [RealificationHilbert.opRealify_sub, hR_rhs, hD_conj]
    have hS_half : RealificationHilbert.opRealify S =
        (1 / 2 : ℝ) • (RealificationHilbert.opRealify S + RealificationHilbert.opRealify S) := by
      rw [← two_smul ℝ (RealificationHilbert.opRealify S), smul_smul]
      norm_num
    conv_rhs => rw [hS_half]
    rw [← smul_sub]
    congr 1
    dsimp [D]
    abel
  rw [havg_eq] at havg_pos
  rw [le_def, ← nonneg_iff_isPositive]
  exact (RealificationHilbert.nonneg_opRealify_iff _).mp (nonneg_iff_isPositive.mpr havg_pos)

/-- Three-way completion characterization for quadratic operator pencils on a complex Hilbert
space (`lem:completion`, complex case): positivity of `P + (t : ℂ) • S + (t ^ 2 : ℂ) • Q` on
`[0, ∞)` (`\eqref{eq:pencil}`), existence of a contraction `K` satisfying the coupling bound
`\eqref{eq:coupling}`, and existence of a positive `2 × 2` block completion `\eqref{eq:block}`
are equivalent. -/
theorem pencil_nonneg_tfae_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q S : H →L[ℂ] H} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : IsSelfAdjoint S) :
    [∀ t : ℝ, 0 ≤ t → 0 ≤ P + (t : ℂ) • S + (t ^ 2 : ℂ) • Q,
      ∃ K : H →L[ℂ] H, ‖K‖ ≤ 1 ∧
        CFC.sqrt P ∘L K ∘L CFC.sqrt Q + CFC.sqrt Q ∘L K.adjoint ∘L CFC.sqrt P ≤ S,
      ∃ X : H →L[ℂ] H,
        0 ≤ ContinuousLinearMap.blockOp P X X.adjoint Q ∧ X + X.adjoint ≤ S].TFAE := by
  have hPsqrt : (CFC.sqrt P).adjoint = CFC.sqrt P :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)).isSelfAdjoint.adjoint_eq
  have hQsqrt : (CFC.sqrt Q).adjoint = CFC.sqrt Q :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)).isSelfAdjoint.adjoint_eq
  tfae_have 1 → 2 := by
    intro hpos
    have hP_real : 0 ≤ RealificationHilbert.opRealify P :=
      (RealificationHilbert.nonneg_opRealify_iff P).mpr hP
    have hQ_real : 0 ≤ RealificationHilbert.opRealify Q :=
      (RealificationHilbert.nonneg_opRealify_iff Q).mpr hQ
    have hS_real : IsSelfAdjoint (RealificationHilbert.opRealify S) :=
      (RealificationHilbert.isSelfAdjoint_opRealify_iff S).mpr hS
    have hpos_real : ∀ t : ℝ, 0 ≤ t →
        0 ≤ RealificationHilbert.opRealify P + t • RealificationHilbert.opRealify S +
          (t ^ 2) • RealificationHilbert.opRealify Q := by
      intro t ht
      have h_eq : RealificationHilbert.opRealify P + t • RealificationHilbert.opRealify S +
            (t ^ 2) • RealificationHilbert.opRealify Q =
          RealificationHilbert.opRealify (P + (t : ℂ) • S + (t ^ 2 : ℂ) • Q) := by
        rw [RealificationHilbert.opRealify_add, RealificationHilbert.opRealify_add,
          opRealify_smul_complex t S, ← Complex.ofReal_pow, opRealify_smul_complex (t ^ 2) Q]
      rw [h_eq, RealificationHilbert.nonneg_opRealify_iff]
      exact hpos t ht
    obtain ⟨K₀, hK₀, hineq₀⟩ :=
      ((pencil_nonneg_tfae_real hP_real hQ_real hS_real).out 1 2).mp hpos_real
    refine ⟨RealificationHilbert.complexSymmetrize K₀,
      (RealificationHilbert.norm_complexSymmetrize_le K₀).trans hK₀,
      complexSymmetrize_coupling_nonneg hP hQ K₀ hineq₀⟩
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨K, hK, hK_le⟩
      refine ⟨CFC.sqrt P ∘L K ∘L CFC.sqrt Q, ?_, ?_⟩
      · exact (isPositive_blockOp_iff_exists_contraction_factor hP hQ _).mpr ⟨K, hK, rfl⟩
      · rwa [adjoint_comp, adjoint_comp, hPsqrt, hQsqrt, comp_assoc]
    · rintro ⟨X, hblk, hXS⟩
      obtain ⟨K, hK, rfl⟩ :=
        (isPositive_blockOp_iff_exists_contraction_factor hP hQ X).mp hblk
      refine ⟨K, hK, ?_⟩
      rwa [adjoint_comp, adjoint_comp, hPsqrt, hQsqrt, comp_assoc] at hXS
  tfae_have 3 → 1 := by
    rintro ⟨X, hblk, hXS⟩ t ht
    rw [← Complex.ofReal_pow]
    exact forall_pencil_nonneg_of_blockOp hP hQ hS X hblk hXS t ht
  tfae_finish

/-! ### 4. Gram Block Corollary -/

private lemma norm_right_le_one_of_forall_norm_sub_smul_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (c : ℝ)
    (htest : ∀ t : ℝ, 0 ≤ t → ‖A - (t : ℂ) • B‖ ^ 2 ≤ 1 + t ^ 2 - 2 * c * t) :
    ‖B‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hBpos : 0 < ‖B‖ := zero_lt_one.trans hlt
  have hB2 : 0 < ‖B‖ ^ 2 - 1 := by nlinarith
  let t : ℝ := max (max 1 (‖A‖ / ‖B‖)) ((2 * (‖A‖ * ‖B‖ + |c|) + 2) / (‖B‖ ^ 2 - 1))
  have ht1 : 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have htA : ‖A‖ / ‖B‖ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht_main : (2 * (‖A‖ * ‖B‖ + |c|) + 2) / (‖B‖ ^ 2 - 1) ≤ t := le_max_right _ _
  have hlin_nonneg : 0 ≤ t * ‖B‖ - ‖A‖ := by
    have h := (div_le_iff₀ hBpos).mp htA
    linarith
  have htri : t * ‖B‖ - ‖A‖ ≤ ‖A - (t : ℂ) • B‖ := by
    have hnorm_tB : ‖(t : ℂ) • B‖ = t * ‖B‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hsub : ‖(t : ℂ) • B‖ - ‖A‖ ≤ ‖(t : ℂ) • B - A‖ := norm_sub_norm_le _ _
    rw [hnorm_tB, norm_sub_rev] at hsub
    exact hsub
  have hsq : (t * ‖B‖ - ‖A‖) ^ 2 ≤ ‖A - (t : ℂ) • B‖ ^ 2 :=
    pow_le_pow_left₀ hlin_nonneg htri 2
  have hupper := hsq.trans (htest t ht0)
  have hmul : 2 * (‖A‖ * ‖B‖ + |c|) + 2 ≤ (‖B‖ ^ 2 - 1) * t := by
    rw [mul_comm (‖B‖ ^ 2 - 1) t]
    exact (div_le_iff₀ hB2).mp ht_main
  have hmul_t : (2 * (‖A‖ * ‖B‖ + |c|) + 2) * t ≤ (‖B‖ ^ 2 - 1) * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmul ht0
    linarith
  have h_abs : -c ≤ |c| := neg_le_abs c
  nlinarith [sq_nonneg ‖A‖]

/-- Gram dilation corollary (`cor:gram`): if `‖A - t • B‖ ^ 2 ≤ 1 + t ^ 2 - 2 * c * t` for all
`t ≥ 0` (`\eqref{eq:test}`), then there exists a contraction `T` with `Re T ≥ c • 1` such that
`blockOp (A† ∘L A) (A† ∘L B) (B† ∘L A) (B† ∘L B) ≤ blockOp 1 T T† 1` (`\eqref{eq:gram}`). -/
theorem exists_contraction_re_ge_and_blockOp_ge_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (c : ℝ)
    (htest : ∀ t : ℝ, 0 ≤ t → ‖A - (t : ℂ) • B‖ ^ 2 ≤ 1 + t ^ 2 - 2 * c * t) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint) ∧
      ContinuousLinearMap.blockOp
          (A.adjoint ∘L A) (A.adjoint ∘L B) (B.adjoint ∘L A) (B.adjoint ∘L B) ≤
        ContinuousLinearMap.blockOp 1 T T.adjoint 1 := by
  have hA_norm : ‖A‖ ≤ 1 := by
    have h0 := htest 0 (le_refl 0)
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_zero] at h0
    nlinarith [norm_nonneg A]
  have hB_norm : ‖B‖ ≤ 1 := norm_right_le_one_of_forall_norm_sub_smul_sq_le A B c htest
  have hAA_le : A.adjoint ∘L A ≤ 1 := by
    have h := (self_comp_adjoint_le_one_iff A.adjoint).mpr (by rwa [adjoint.norm_map])
    rwa [adjoint_adjoint] at h
  have hBB_le : B.adjoint ∘L B ≤ 1 := by
    have h := (self_comp_adjoint_le_one_iff B.adjoint).mpr (by rwa [adjoint.norm_map])
    rwa [adjoint_adjoint] at h
  let P : H →L[ℂ] H := 1 - A.adjoint ∘L A
  let Q : H →L[ℂ] H := 1 - B.adjoint ∘L B
  let S : H →L[ℂ] H := A.adjoint ∘L B + B.adjoint ∘L A - ((2 * c : ℝ) : ℂ) • 1
  have hP : 0 ≤ P := nonneg_iff_isPositive.mpr (le_def.mp hAA_le)
  have hQ : 0 ≤ Q := nonneg_iff_isPositive.mpr (le_def.mp hBB_le)
  have hPpos := nonneg_iff_isPositive.mp hP
  have hQpos := nonneg_iff_isPositive.mp hQ
  have hS : IsSelfAdjoint S := by
    have h1 : IsSelfAdjoint (A.adjoint ∘L B + B.adjoint ∘L A) := by
      simp only [isSelfAdjoint_iff, star_add, star_eq_adjoint, adjoint_comp, adjoint_adjoint,
        add_comm]
    have h2 : IsSelfAdjoint (((2 * c : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
      rw [isSelfAdjoint_iff, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    exact h1.sub h2
  have hpen : ∀ t : ℝ, 0 ≤ t → 0 ≤ P + (t : ℂ) • S + (t ^ 2 : ℂ) • Q := by
    intro t ht
    have hsa : IsSelfAdjoint (P + (t : ℂ) • S + (t ^ 2 : ℂ) • Q) := by
      rw [isSelfAdjoint_iff, star_add, star_add, star_smul, star_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_pow, Complex.conj_ofReal,
        hPpos.isSelfAdjoint.star_eq, hS.star_eq, hQpos.isSelfAdjoint.star_eq]
    refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hsa, fun x ↦ ?_⟩)
    rw [reApplyInnerSelf, inner_re_symm]
    have hnorm_sq : ‖(A - (t : ℂ) • B) x‖ ^ 2 =
        ‖A x‖ ^ 2 - 2 * t * (⟪A x, B x⟫_ℂ).re + t ^ 2 * ‖B x‖ ^ 2 := by
      have h1 : ‖(A - (t : ℂ) • B) x‖ ^ 2 =
          (⟪A x - (t : ℂ) • B x, A x - (t : ℂ) • B x⟫_ℂ).re := by
        rw [sub_apply, smul_apply, ← RCLike.re_to_complex,
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hba : (⟪B x, A x⟫_ℂ).re = (⟪A x, B x⟫_ℂ).re := by
        rw [← RCLike.re_to_complex, ← RCLike.re_to_complex, inner_re_symm]
      have hAA : (⟪A x, A x⟫_ℂ).re = ‖A x‖ ^ 2 := by
        rw [← RCLike.re_to_complex, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hBB : (⟪B x, B x⟫_ℂ).re = ‖B x‖ ^ 2 := by
        rw [← RCLike.re_to_complex, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
        hAA, hBB, hba]
      ring
    have hre_pen : RCLike.re ⟪x, (P + (t : ℂ) • S + (t ^ 2 : ℂ) • Q) x⟫_ℂ =
        (1 + t ^ 2 - 2 * c * t) * ‖x‖ ^ 2 - ‖(A - (t : ℂ) • B) x‖ ^ 2 := by
      have hx_norm : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
        rw [← RCLike.re_to_complex, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hxA : (⟪x, (A.adjoint ∘L A) x⟫_ℂ).re = ‖A x‖ ^ 2 := by
        rw [comp_apply, adjoint_inner_right, ← RCLike.re_to_complex,
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hxB : (⟪x, (B.adjoint ∘L B) x⟫_ℂ).re = ‖B x‖ ^ 2 := by
        rw [comp_apply, adjoint_inner_right, ← RCLike.re_to_complex,
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hxAB : (⟪x, (A.adjoint ∘L B) x⟫_ℂ).re = (⟪A x, B x⟫_ℂ).re := by
        rw [comp_apply, adjoint_inner_right]
      have hxBA : (⟪x, (B.adjoint ∘L A) x⟫_ℂ).re = (⟪A x, B x⟫_ℂ).re := by
        rw [comp_apply, adjoint_inner_right, ← RCLike.re_to_complex,
          ← RCLike.re_to_complex, inner_re_symm]
      rw [RCLike.re_to_complex, hnorm_sq]
      simp only [P, Q, S, add_apply, sub_apply, smul_apply, one_apply_eq_self, inner_add_right,
        inner_sub_right, inner_smul_right, Complex.add_re, Complex.sub_re,
        Complex.re_ofReal_mul, ← Complex.ofReal_pow, hx_norm, hxA, hxB, hxAB, hxBA]
      ring
    have hbound : ‖(A - (t : ℂ) • B) x‖ ^ 2 ≤ (1 + t ^ 2 - 2 * c * t) * ‖x‖ ^ 2 := by
      have hle : ‖(A - (t : ℂ) • B) x‖ ≤ ‖A - (t : ℂ) • B‖ * ‖x‖ := le_opNorm _ x
      have hsq_le : ‖(A - (t : ℂ) • B) x‖ ^ 2 ≤ ‖A - (t : ℂ) • B‖ ^ 2 * ‖x‖ ^ 2 := by
        calc ‖(A - (t : ℂ) • B) x‖ ^ 2
            ≤ (‖A - (t : ℂ) • B‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = ‖A - (t : ℂ) • B‖ ^ 2 * ‖x‖ ^ 2 := by ring
      exact hsq_le.trans (mul_le_mul_of_nonneg_right (htest t ht) (sq_nonneg _))
    linarith
  obtain ⟨K, hK, hK_le⟩ := ((pencil_nonneg_tfae_complex hP hQ hS).out 1 2).mp hpen
  let D_A : H →L[ℂ] H := CFC.sqrt P
  let D_B : H →L[ℂ] H := CFC.sqrt Q
  have hD_A_adj : D_A.adjoint = D_A :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)).isSelfAdjoint.adjoint_eq
  have hD_B_adj : D_B.adjoint = D_B :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)).isSelfAdjoint.adjoint_eq
  have hD_A_sq : D_A ∘L D_A = P := CFC.sqrt_mul_sqrt_self P hP
  have hD_B_sq : D_B ∘L D_B = Q := CFC.sqrt_mul_sqrt_self Q hQ
  let T : H →L[ℂ] H := A.adjoint ∘L B - D_A ∘L K ∘L D_B
  have hre_T : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint) := by
    have hdiff_pos : (S - (D_A ∘L K ∘L D_B + D_B ∘L K.adjoint ∘L D_A)).IsPositive :=
      le_def.mp hK_le
    have hhalf_pos :
        ((1 / 2 : ℝ) • (S - (D_A ∘L K ∘L D_B + D_B ∘L K.adjoint ∘L D_A))).IsPositive := by
      rw [← Complex.coe_smul]
      exact hdiff_pos.smul_of_nonneg (Complex.zero_le_real.mpr (by norm_num))
    have heq : (1 / 2 : ℝ) • (S - (D_A ∘L K ∘L D_B + D_B ∘L K.adjoint ∘L D_A)) =
        (1 / 2 : ℝ) • (T + T.adjoint) - (c : ℂ) • (1 : H →L[ℂ] H) := by
      have hT_adj : T.adjoint = B.adjoint ∘L A - D_B ∘L K.adjoint ∘L D_A := by
        dsimp [T]
        rw [map_sub, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_adjoint,
          hD_A_adj, hD_B_adj, comp_assoc]
      ext x
      simp only [S, T, hT_adj, smul_apply, sub_apply, add_apply, one_apply_eq_self]
      have hc2 : ((2 * c : ℝ) : ℂ) • x = (2 : ℝ) • ((c : ℂ) • x) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_smul]
        rfl
      rw [hc2]
      module
    rw [le_def, ← heq]
    exact hhalf_pos
  have hblk_le :
      blockOp (A.adjoint ∘L A) (A.adjoint ∘L B) (B.adjoint ∘L A) (B.adjoint ∘L B) ≤
        blockOp 1 T T.adjoint 1 := by
    let M_K : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp 1 (-K) (-K).adjoint 1
    let D_blk : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp D_A 0 0 D_B
    have hM_K_pos : M_K.IsPositive :=
      (isPositive_blockOp_one_iff_opNorm_le_one (-K)).mpr (by simpa [norm_neg] using hK)
    have hD_adj : D_blk.adjoint = D_blk := by
      dsimp [D_blk]
      rw [adjoint_blockOp, map_zero, hD_A_adj, hD_B_adj]
    have hfactor : blockOp 1 T T.adjoint 1 -
        blockOp (A.adjoint ∘L A) (A.adjoint ∘L B) (B.adjoint ∘L A) (B.adjoint ∘L B) =
        D_blk.adjoint ∘L M_K ∘L D_blk := by
      have hT_adj : T.adjoint = B.adjoint ∘L A - D_B ∘L K.adjoint ∘L D_A := by
        dsimp [T]
        rw [map_sub, adjoint_comp, adjoint_comp, adjoint_comp, adjoint_adjoint,
          hD_A_adj, hD_B_adj, comp_assoc]
      rw [hD_adj]
      dsimp [D_blk, M_K]
      rw [← blockOp_sub, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [zero_comp, comp_zero, add_zero, one_def]
        exact hD_A_sq.symm
      · simp [T]
      · simp [hT_adj]
      · simp only [zero_comp, comp_zero, zero_add, one_def]
        exact hD_B_sq.symm
    rw [le_def, hfactor]
    exact hM_K_pos.adjoint_conj D_blk
  have hgram_pos :
      0 ≤ blockOp (A.adjoint ∘L A) (A.adjoint ∘L B) (B.adjoint ∘L A) (B.adjoint ∘L B) :=
    blockOp_adjoint_comp_nonneg B A
  have hT_norm : ‖T‖ ≤ 1 :=
    (isPositive_blockOp_one_iff_opNorm_le_one T).mp
      (nonneg_iff_isPositive.mp (hgram_pos.trans hblk_le))
  exact ⟨T, hT_norm, hre_T, hblk_le⟩

end Papers.arxiv_2610_04608
