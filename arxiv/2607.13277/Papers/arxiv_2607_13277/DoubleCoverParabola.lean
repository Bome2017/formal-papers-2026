module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2607_13277.Conormal

import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Double-Cover Parabola Counterexample to Unqualified Parameterized Critical-Ideal Degree

This module constructs a degree-`2` polynomial parameterization `x ↦ (x^2, x^4)` of the standard
plane parabola `y = x^2` over `ℂ`, showing that at the real data point `u = ![2, 3 / 2]` outside
the parabola, the parameterized critical ideal of Huang and Rodriguez (2026), Subsection 2.4
(`arXiv:2607.13277v1`, line 223), is radical of degree `6 = 2 * 3`, whereas the unit Euclidean
distance degree of the parabola equals `3`.

## Main declarations

- `Papers.arxiv_2607_13277.parabolaImplicitPoly`,
  `Papers.arxiv_2607_13277.doubleCoverParabolaParam`,
  `Papers.arxiv_2607_13277.doubleCoverParabolaSyzygy`,
  `Papers.arxiv_2607_13277.doubleCoverParabolaData`,
  `Papers.arxiv_2607_13277.paramVariety_doubleCoverParabolaParam_eq`,
  `Papers.arxiv_2607_13277.isKernelSyzygyMatrix_doubleCoverParabola`,
  `Papers.arxiv_2607_13277.unitEDDegree_parabolaImplicitPoly`,
  `Papers.arxiv_2607_13277.ncard_paramCriticalSet_doubleCoverParabola_data`,
  `Papers.arxiv_2607_13277.idealDegree_paramCriticalIdeal_doubleCoverParabola_data`,
  `Papers.arxiv_2607_13277.idealDegree_paramCriticalIdeal_ne_unitEDDegree_doubleCoverParabola`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Subsection `\label{subsec:conormal}`, p. 5, line 223:
  `doubleCoverParabolaParam`, `doubleCoverParabolaSyzygy`, `unitEDDegree_parabolaImplicitPoly`,
  `ncard_paramCriticalSet_doubleCoverParabola_data`,
  `idealDegree_paramCriticalIdeal_doubleCoverParabola_data`,
  `idealDegree_paramCriticalIdeal_ne_unitEDDegree_doubleCoverParabola`.

## Formalization Notes

- Subsection `\label{subsec:conormal}`, p. 5, line 223 (`arXiv:2607.13277v1`) states without a
  birationality hypothesis on `\phi` that the degree of the parameterized critical ideal generated
  by Eq. (13) equals the weighted ED degree of `X = \overline{\mathrm{im}\,\phi}`. On
  `x \mapsto (x^2, x^4)` at `u = ![2, 3/2]`, `idealDegree (paramCriticalIdeal ...) = 6` whereas
  `unitEDDegree parabolaImplicitPoly 1 = 3`
  (`idealDegree_paramCriticalIdeal_ne_unitEDDegree_doubleCoverParabola`).
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial
open scoped Matrix

section DoubleCoverParabola

private lemma one_le_rank_of_ne_zero {K m p : Type*} [Field K] [Fintype p] {A : Matrix m p K}
    {i : m} {j : p} (h : A i j ≠ 0) : 1 ≤ A.rank := by
  classical
  rw [Matrix.rank, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩, fun h0 ↦ h ?_⟩
  simpa using congrFun (congrArg Subtype.val h0) i

private lemma ncard_eval_eq_zero_of_separable {K : Type*} [Field K] [IsAlgClosed K]
    {P : Polynomial K} (hsep : P.Separable) :
    {r : K | P.eval r = 0}.Finite ∧ {r : K | P.eval r = 0}.ncard = P.natDegree := by
  classical
  have hset : {r : K | P.eval r = 0} = P.rootSet K := Set.ext fun r ↦ by
    rw [Set.mem_ofPred_eq, Polynomial.mem_rootSet_of_ne hsep.ne_zero, Polynomial.coe_aeval_eq_eval]
  rw [hset]; refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree (K := K) hsep (by simpa using IsAlgClosed.splits P)]

/-- Implicit defining equation `![X 1 - X 0 ^ 2]` of the standard plane parabola in `ℂ²`. -/
noncomputable def parabolaImplicitPoly : Fin 1 → MvPolynomial (Fin 2) ℂ := ![X 1 - X 0 ^ 2]
theorem parabolaImplicitPoly_def : parabolaImplicitPoly = ![X 1 - X 0 ^ 2] := rfl
/-- Degree-`2` polynomial parameterization `x ↦ (x², x⁴)` of the plane parabola `y = x²`. -/
noncomputable def doubleCoverParabolaParam : Fin 2 → MvPolynomial (Fin 1) ℂ := ![X 0 ^ 2, X 0 ^ 4]
theorem doubleCoverParabolaParam_def : doubleCoverParabolaParam = ![X 0 ^ 2, X 0 ^ 4] := rfl
/-- Kernel syzygy matrix `![![-2 * X 0 ^ 2], ![1]]` for `doubleCoverParabolaParam`. -/
noncomputable def doubleCoverParabolaSyzygy : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 1) ℂ) :=
  Matrix.of ![![-2 * X 0 ^ 2], ![1]]
theorem doubleCoverParabolaSyzygy_def :
    doubleCoverParabolaSyzygy = Matrix.of ![![-2 * X 0 ^ 2], ![1]] := rfl
/-- Real data point `u = ![2, 3 / 2]` outside the parabola `y = x²`. -/
noncomputable def doubleCoverParabolaData : Fin 2 → ℂ := ![2, 3 / 2]
theorem doubleCoverParabolaData_def : doubleCoverParabolaData = ![2, 3 / 2] := rfl

private lemma exists_sq_eq_complex (c : ℂ) : ∃ t : ℂ, t ^ 2 = c := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) <| by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; norm_num
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at ht; exact ⟨t, ht⟩

/-- Over `ℂ`, `paramVariety doubleCoverParabolaParam` equals
`zeroLocus ℂ (span parabolaImplicitPoly)`. -/
theorem paramVariety_doubleCoverParabolaParam_eq : paramVariety doubleCoverParabolaParam =
    zeroLocus ℂ (Ideal.span (Set.range parabolaImplicitPoly)) := by
  have hrange : Set.range (paramEvalMap doubleCoverParabolaParam) =
      zeroLocus ℂ (Ideal.span (Set.range parabolaImplicitPoly)) := by
    ext z; rw [Set.mem_range, zeroLocus_span]; refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨x, rfl⟩ _ ⟨i, rfl⟩; fin_cases i
      simp [parabolaImplicitPoly_def, doubleCoverParabolaParam_def, aeval_eq_eval]; ring
    · have hz0 : z 1 - z 0 ^ 2 = 0 := by
        simpa [parabolaImplicitPoly_def, aeval_eq_eval] using hz _ ⟨0, rfl⟩
      obtain ⟨t, ht⟩ := exists_sq_eq_complex (z 0); refine ⟨![t], funext fun j ↦ ?_⟩
      rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl
      · simp [doubleCoverParabolaParam_def, ht]
      · rw [show paramEvalMap doubleCoverParabolaParam ![t] 1 = t ^ 4 by
          simp [doubleCoverParabolaParam_def]]; linear_combination -hz0 + (t ^ 2 + z 0) * ht
  rw [paramVariety_def, hrange, ← isClosed_affineZariski_iff_zariskiClosure]
  exact isClosed_affineZariski_zeroLocus _

/-- `doubleCoverParabolaSyzygy` is a kernel syzygy matrix for `doubleCoverParabolaParam`, with
`paramVariety` Krull dimension `1` and `affineConormalVariety` Krull dimension `2`. -/
theorem isKernelSyzygyMatrix_doubleCoverParabola :
    IsKernelSyzygyMatrix doubleCoverParabolaParam doubleCoverParabolaSyzygy ∧
      ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸
        vanishingIdeal ℂ (paramVariety doubleCoverParabolaParam)) = 1 ∧
      ringKrullDim (MvPolynomial (Fin 2 ⊕ Fin 2) ℂ ⧸ vanishingIdeal ℂ
        (affineConormalVariety doubleCoverParabolaParam doubleCoverParabolaSyzygy)) = 2 := by
  have hrk1 : (TauCeti.jacobiMatrixAt doubleCoverParabolaParam ![1]).rank = 1 :=
    le_antisymm ((TauCeti.jacobiMatrixAt _ _).rank_le_card_width.trans_eq (Fintype.card_fin 1))
      (one_le_rank_of_ne_zero (i := 0) (j := 0)
        (by simp [doubleCoverParabolaParam_def, TauCeti.jacobiMatrixAt_apply]))
  have hsyz : IsKernelSyzygyMatrix doubleCoverParabolaParam doubleCoverParabolaSyzygy := by
    refine ⟨?_, ![0], le_antisymm
      ((doubleCoverParabolaSyzygy.map _).rank_le_card_width.trans_eq (Fintype.card_fin 1))
      (one_le_rank_of_ne_zero (i := 1) (j := 0) (by simp [doubleCoverParabolaSyzygy_def]))⟩
    refine Matrix.ext fun i j ↦ ?_
    obtain rfl : i = 0 := Fin.ext (by omega); obtain rfl : j = 0 := Fin.ext (by omega)
    dsimp only [doubleCoverParabolaSyzygy_def]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, jacobianMatrix_apply,
      doubleCoverParabolaParam_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      pderiv_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, pderiv_X_self, Matrix.zero_apply]; ring
  exact ⟨hsyz, by simpa using ringKrullDim_paramVariety_eq ⟨![1], hrk1⟩,
    by simpa using ringKrullDim_affineConormalVariety_eq (by omega : 1 < 2) ⟨![1], hrk1⟩ hsyz⟩

/-- `doubleCoverParabolaData` does not lie on `paramVariety doubleCoverParabolaParam`. -/
theorem doubleCoverParabolaData_notMem_paramVariety :
    doubleCoverParabolaData ∉ paramVariety doubleCoverParabolaParam := by
  rw [paramVariety_doubleCoverParabolaParam_eq, zeroLocus_span]; intro h; have h0 := h _ ⟨0, rfl⟩
  simp only [parabolaImplicitPoly_def, doubleCoverParabolaData_def, aeval_eq_eval,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_pow, eval_X] at h0; norm_num at h0

private lemma rank_jacobiMatrixAt_parabolaImplicitPoly (y : Fin 2 → ℂ) :
    (TauCeti.jacobiMatrixAt parabolaImplicitPoly y).rank = 1 := by
  refine le_antisymm ?_ (one_le_rank_of_ne_zero (i := 0) (j := 1)
    (by simp [parabolaImplicitPoly_def, TauCeti.jacobiMatrixAt_apply]))
  rw [← Matrix.rank_transpose]
  exact (TauCeti.jacobiMatrixAt parabolaImplicitPoly y)ᵀ.rank_le_card_width.trans_eq
    (Fintype.card_fin 1)

private lemma mem_unitEDCriticalSet_parabola_iff (u z : Fin 2 → ℂ) :
    z ∈ unitEDCriticalSet parabolaImplicitPoly 1 u ↔
      z 1 = z 0 ^ 2 ∧ z 0 ^ 3 + (1 / 2 - u 1) * z 0 - u 0 / 2 = 0 := by
  have htan (y v : Fin 2 → ℂ) :
      v ∈ zariskiTangentSubspace parabolaImplicitPoly y ↔ v 1 = 2 * y 0 * v 0 := by
    rw [mem_zariskiTangentSubspace_iff, funext_iff, Fin.forall_fin_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply,
      parabolaImplicitPoly_def, Matrix.cons_val_zero, map_sub, pderiv_X, pderiv_pow, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, Pi.zero_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      map_zero, map_one, map_mul, map_ofNat, eval_X]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [unitEDCriticalSet_def, mem_weightedEDCriticalSet_iff, isWeightedEDCriticalPoint_iff,
    Set.mem_sdiff, mem_zeroLocus_jacobiSingularIdeal_iff, zeroLocus_span]; constructor
  · rintro ⟨⟨hz0, -⟩, hcrit⟩
    have hz1 : z 1 = z 0 ^ 2 := by
      have h := hz0 _ ⟨0, rfl⟩
      simp only [parabolaImplicitPoly_def, Matrix.cons_val_zero, aeval_eq_eval,
        map_sub, map_pow, eval_X] at h; linear_combination h
    have hv := hcrit ![1, 2 * z 0] (by rw [htan]; simp)
    simp only [Fin.sum_univ_two, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz1] at hv
    exact ⟨hz1, by linear_combination hv / 4⟩
  · rintro ⟨hz1, hcub⟩
    refine ⟨⟨fun _ ⟨i, hi⟩ ↦ by fin_cases i; subst hi; simp [parabolaImplicitPoly_def, hz1],
      fun ⟨_, hlt⟩ ↦ by rw [rank_jacobiMatrixAt_parabolaImplicitPoly] at hlt; omega⟩, fun v hv ↦ ?_⟩
    have hv1 := (htan z v).mp hv
    simp only [Fin.sum_univ_two, Pi.one_apply, hv1, hz1]; linear_combination 4 * v 0 * hcub

private lemma ncard_unitEDCriticalSet_parabola_of_disc {u : Fin 2 → ℂ}
    (hdisc : 4 * (1 / 2 - u 1) ^ 3 + 27 * (-u 0 / 2) ^ 2 ≠ 0) :
    (unitEDCriticalSet parabolaImplicitPoly 1 u).Finite ∧
      (unitEDCriticalSet parabolaImplicitPoly 1 u).ncard = 3 := by
  let p : ℂ := 1 / 2 - u 1; let q : ℂ := -u 0 / 2
  let Q : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q
  have hQ_sep : Q.Separable := by
    rw [Polynomial.separable_def']; let d : ℂ := 4 * p ^ 3 + 27 * q ^ 2
    let A : Polynomial ℂ := -Polynomial.C (18 * p) * Polynomial.X + Polynomial.C (27 * q)
    let B : Polynomial ℂ := Polynomial.C (6 * p) * Polynomial.X ^ 2 -
      Polynomial.C (9 * q) * Polynomial.X + Polynomial.C (4 * p ^ 2)
    refine ⟨Polynomial.C d⁻¹ * A, Polynomial.C d⁻¹ * B, ?_⟩
    have hd : Q.derivative = 3 * Polynomial.X ^ 2 + Polynomial.C p := by
      simp only [Q, map_add, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
        Polynomial.derivative_C, Polynomial.derivative_X, Nat.cast_ofNat, map_ofNat]; ring
    have hid : A * Q + B * (3 * Polynomial.X ^ 2 + Polynomial.C p) = Polynomial.C d := by
      simp only [A, B, Q, d, map_add, map_mul, map_pow, map_ofNat]; ring
    rw [hd, show Polynomial.C d⁻¹ * A * Q +
        Polynomial.C d⁻¹ * B * (3 * Polynomial.X ^ 2 + Polynomial.C p) =
      Polynomial.C d⁻¹ * (A * Q + B * (3 * Polynomial.X ^ 2 + Polynomial.C p)) by ring,
      hid, ← map_mul, inv_mul_cancel₀ hdisc, map_one]
  have hQ_deg : Q.natDegree = 3 := by
    have h1 : (Polynomial.C p * Polynomial.X + Polynomial.C q).natDegree <
        (Polynomial.X ^ 3 : Polynomial ℂ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt Polynomial.natDegree_mul_le
          (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
      · rw [Polynomial.natDegree_C]; omega
    rw [show Q = Polynomial.X ^ 3 + (Polynomial.C p * Polynomial.X + Polynomial.C q) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  obtain ⟨hR_fin, hR_card⟩ := ncard_eval_eq_zero_of_separable hQ_sep
  let emb : ℂ → (Fin 2 → ℂ) := fun t ↦ ![t, t ^ 2]
  have hemb_inj : Function.Injective emb := fun a b h ↦ by simpa [emb] using congrFun h 0
  have himg : emb '' {t : ℂ | Q.eval t = 0} = unitEDCriticalSet parabolaImplicitPoly 1 u := by
    ext z; rw [Set.mem_image, mem_unitEDCriticalSet_parabola_iff]; constructor
    · rintro ⟨t, ht, rfl⟩; change Q.eval t = 0 at ht
      simp only [Q, p, q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at ht
      exact ⟨rfl, by dsimp [emb]; linear_combination ht⟩
    · rintro ⟨hz1, hcub⟩; refine ⟨z 0, ?_, by ext i; fin_cases i <;> simp [emb, hz1]⟩
      change Q.eval (z 0) = 0
      simp only [Q, p, q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; linear_combination hcub
  rw [← himg]
  exact ⟨hR_fin.image emb, (Set.ncard_image_of_injective _ hemb_inj).trans (hR_card.trans hQ_deg)⟩

/-- `parabolaImplicitPoly` satisfies `HasConstantWeightedEDDegree parabolaImplicitPoly 1 1 3`. -/
theorem hasConstantWeightedEDDegree_parabolaImplicitPoly :
    HasConstantWeightedEDDegree parabolaImplicitPoly 1 1 3 := by
  let Δ : MvPolynomial (Fin 2) ℂ :=
    4 * (C (1 / 2 : ℂ) - X 1) ^ 3 + 27 * (C (-1 / 2 : ℂ) * X 0) ^ 2
  have hΔ_data : eval doubleCoverParabolaData Δ = 23 := by
    simp only [Δ, doubleCoverParabolaData_def, map_add, map_sub, map_mul, map_pow, map_ofNat,
      eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨Δ, fun h0 ↦ by norm_num [h0] at hΔ_data, fun u hu ↦ ?_⟩
  rw [weightedEDCriticalSet_one]; refine ncard_unitEDCriticalSet_parabola_of_disc ?_
  have hu' : 4 * (1 / 2 - u 1) ^ 3 + 27 * (-1 / 2 * u 0) ^ 2 ≠ 0 := by simpa [Δ] using hu
  exact (by ring_nf : 4 * (1 / 2 - u 1) ^ 3 + 27 * (-1 / 2 * u 0) ^ 2 =
    4 * (1 / 2 - u 1) ^ 3 + 27 * (-u 0 / 2) ^ 2) ▸ hu'
/-- The unit Euclidean distance degree of the parabola `X 1 - X 0 ^ 2 = 0` over `ℂ` is `3`. -/
theorem unitEDDegree_parabolaImplicitPoly : unitEDDegree parabolaImplicitPoly 1 = 3 :=
  hasConstantWeightedEDDegree_parabolaImplicitPoly.unitEDDegree_eq
/-- At `doubleCoverParabolaData = ![2, 3/2]`, `unitEDCriticalSet parabolaImplicitPoly 1` has
cardinality `3`. -/
theorem ncard_unitEDCriticalSet_parabolaImplicitPoly_data :
    (unitEDCriticalSet parabolaImplicitPoly 1 doubleCoverParabolaData).Finite ∧
      (unitEDCriticalSet parabolaImplicitPoly 1 doubleCoverParabolaData).ncard = 3 :=
  ncard_unitEDCriticalSet_parabola_of_disc (by simp [doubleCoverParabolaData_def]; norm_num)

private lemma paramCriticalIdeal_doubleCoverParabola_eq_span :
    paramCriticalIdeal doubleCoverParabolaParam doubleCoverParabolaSyzygy
        doubleCoverParabolaData 1 =
      Ideal.span {X (Sum.inr 0) - (2 * X (Sum.inl 0) ^ 4 - 3),
        X (Sum.inl 0) ^ 6 - X (Sum.inl 0) ^ 2 - 1} := by
  let x : MvPolynomial (Fin 1 ⊕ Fin (2 - 1)) ℂ := X (Sum.inl 0)
  let lam : MvPolynomial (Fin 1 ⊕ Fin (2 - 1)) ℂ := X (Sum.inr 0)
  let g₀ := paramCriticalPoly doubleCoverParabolaParam doubleCoverParabolaSyzygy
    doubleCoverParabolaData 1 0
  let g₁ := paramCriticalPoly doubleCoverParabolaParam doubleCoverParabolaSyzygy
    doubleCoverParabolaData 1 1
  have hg₀ : g₀ = 2 * x ^ 2 - 4 + 2 * x ^ 2 * lam := by
    dsimp only [g₀, paramCriticalPoly_def]; rw [Fin.sum_univ_one]
    simp only [doubleCoverParabolaParam_def, doubleCoverParabolaSyzygy_def,
      doubleCoverParabolaData_def, Pi.one_apply, Matrix.cons_val_zero, Matrix.of_apply,
      map_one, map_ofNat, map_pow, map_mul, map_neg, rename_X, x, lam]; ring
  have hg₁ : g₁ = 2 * x ^ 4 - 3 - lam := by
    dsimp only [g₁, paramCriticalPoly_def]; rw [Fin.sum_univ_one]
    have hC : (2 : MvPolynomial (Fin 1 ⊕ Fin (2 - 1)) ℂ) * C (3 / 2 : ℂ) = 3 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num; exact map_ofNat C 3
    simp only [doubleCoverParabolaParam_def, doubleCoverParabolaSyzygy_def,
      doubleCoverParabolaData_def, Pi.one_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.of_apply, map_one, map_pow, rename_X, x, lam]; linear_combination -hC
  rw [paramCriticalIdeal_def]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; let J := Ideal.span {lam - (2 * x ^ 4 - 3), x ^ 6 - x ^ 2 - 1}
    have hmem1 : lam - (2 * x ^ 4 - 3) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    have hmem2 : x ^ 6 - x ^ 2 - 1 ∈ J :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    fin_cases i
    · change g₀ ∈ J; rw [show g₀ = 4 * (x ^ 6 - x ^ 2 - 1) + 2 * x ^ 2 * (lam - (2 * x ^ 4 - 3))
        by rw [hg₀]; ring]
      exact J.add_mem (J.mul_mem_left 4 hmem2) (J.mul_mem_left (2 * x ^ 2) hmem1)
    · change g₁ ∈ J; rw [show g₁ = -(lam - (2 * x ^ 4 - 3)) by rw [hg₁]; ring]
      exact J.neg_mem hmem1
  · intro p hp
    let I := Ideal.span (Set.range (paramCriticalPoly doubleCoverParabolaParam
      doubleCoverParabolaSyzygy doubleCoverParabolaData 1))
    have h0 : g₀ ∈ I := Ideal.subset_span ⟨0, rfl⟩; have h1 : g₁ ∈ I := Ideal.subset_span ⟨1, rfl⟩
    rcases Set.mem_insert_iff.mp hp with rfl | hp'
    · rw [show lam - (2 * x ^ 4 - 3) = -g₁ by rw [hg₁]; ring]; exact I.neg_mem h1
    · rw [Set.mem_singleton_iff.mp hp']
      have h4 : g₀ + 2 * x ^ 2 * g₁ = 4 * (x ^ 6 - x ^ 2 - 1) := by rw [hg₀, hg₁]; ring
      have hc : C (1 / 4 : ℂ) * (4 : MvPolynomial (Fin 1 ⊕ Fin (2 - 1)) ℂ) = 1 := by
        rw [← map_ofNat C 4, ← map_mul]; norm_num
      rw [show x ^ 6 - x ^ 2 - 1 = C (1 / 4 : ℂ) * (g₀ + 2 * x ^ 2 * g₁) by
        rw [h4, ← mul_assoc, hc, one_mul]]
      exact I.mul_mem_left _ (I.add_mem h0 (I.mul_mem_left _ h1))

/-- At `doubleCoverParabolaData = ![2, 3/2]`, `paramCriticalSet` for `doubleCoverParabolaParam` is
finite of cardinality `6 = 2 * 3` via `ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet`.
-/
theorem ncard_paramCriticalSet_doubleCoverParabola_data :
    (paramCriticalSet doubleCoverParabolaParam doubleCoverParabolaSyzygy
        doubleCoverParabolaData 1).Finite ∧
      (paramCriticalSet doubleCoverParabolaParam doubleCoverParabolaSyzygy
          doubleCoverParabolaData 1).ncard = 6 := by
  have hrk_parab {x : Fin 1 → ℂ} (hx0 : x 0 ≠ 0) :
      (TauCeti.jacobiMatrixAt doubleCoverParabolaParam x).rank = 1 ∧
        (doubleCoverParabolaSyzygy.map (eval x)).rank = 1 :=
    ⟨le_antisymm ((TauCeti.jacobiMatrixAt _ _).rank_le_card_width.trans_eq (Fintype.card_fin 1))
      (one_le_rank_of_ne_zero (i := 0) (j := 0)
        (by simp [doubleCoverParabolaParam_def, TauCeti.jacobiMatrixAt_apply, hx0])),
     le_antisymm
      ((doubleCoverParabolaSyzygy.map _).rank_le_card_width.trans_eq (Fintype.card_fin 1))
      (one_le_rank_of_ne_zero (i := 1) (j := 0) (by simp [doubleCoverParabolaSyzygy_def]))⟩
  obtain ⟨hfin3, hcard3⟩ := ncard_unitEDCriticalSet_parabolaImplicitPoly_data
  rw [← weightedEDCriticalSet_one] at hfin3 hcard3
  have hmul := ncard_paramCriticalSet_eq_mul_ncard_weightedEDCriticalSet (δ := 2)
    isKernelSyzygyMatrix_doubleCoverParabola.1
    (fun x ↦ by
      rw [← paramVariety_doubleCoverParabolaParam_eq, paramVariety_def]
      exact (zariskiClosure ℂ).le_closure _ ⟨x, rfl⟩)
    (fun z hz ↦ by
      rw [paramCriticalSet_def, paramCriticalIdeal_doubleCoverParabola_eq_span,
        zeroLocus_span] at hz
      have h6 := hz _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hx0 : (z ∘ Sum.inl) 0 ≠ 0 := fun h0 ↦ by
        change z (Sum.inl 0) = 0 at h0; simp [aeval_eq_eval, h0] at h6
      exact ⟨(hrk_parab hx0).1, (hrk_parab hx0).2, fun hsing ↦ by
        have hlt := (mem_zeroLocus_jacobiSingularIdeal_iff _ _ _).mp hsing |>.2
        rw [rank_jacobiMatrixAt_parabolaImplicitPoly] at hlt; omega⟩)
    (fun y hy ↦ by
      rw [weightedEDCriticalSet_one, mem_unitEDCriticalSet_parabola_iff] at hy
      have hy0 : y 0 ≠ 0 := fun h0 ↦ by simp [h0, doubleCoverParabolaData_def] at hy
      obtain ⟨t, ht⟩ := exists_sq_eq_complex (y 0)
      have ht0 : t ≠ 0 := fun h0 ↦ hy0 (by simpa [h0] using ht.symm)
      have hne_pm : (![t] : Fin 1 → ℂ) ≠ ![-t] := fun h ↦ ht0 <| by
        have h1 : t = -t := congrFun h 0; linear_combination h1 / 2
      have hset :
          {x : Fin 1 → ℂ | paramEvalMap doubleCoverParabolaParam x = y} = {![t], ![-t]} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, ?_⟩
        · have hx2 : (x 0 - t) * (x 0 + t) = 0 := by
            have h0 := congrFun hx 0; simp [doubleCoverParabolaParam_def, ← ht] at h0
            linear_combination h0
          rcases mul_eq_zero.mp hx2 with hm | hp
          · left; ext i; fin_cases i; simp [sub_eq_zero.mp hm]
          · right; ext i; fin_cases i; simp [show x 0 = -t by linear_combination hp]
        · rintro (rfl | rfl) <;> (ext j; fin_cases j <;>
            simp [doubleCoverParabolaParam_def, ht, hy.1]; linear_combination (t ^ 2 + y 0) * ht)
      refine ⟨hset ▸ by simp, hset ▸ Set.ncard_pair hne_pm, fun x hx ↦ hrk_parab ?_⟩
      change x ∈ {x : Fin 1 → ℂ | paramEvalMap doubleCoverParabolaParam x = y} at hx
      rw [hset] at hx; rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · simpa using ht0
      · rw [Set.mem_singleton_iff.mp hx']; simpa using ht0) hfin3
  exact ⟨hmul.1, by rw [hmul.2, hcard3]⟩

private lemma isRadical_and_idealDegree_of_algEquiv {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℂ)} {P : Polynomial ℂ} (hP : P ≠ 0)
    (eqv : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (Polynomial ℂ ⧸ Ideal.span {P}))
    (hfin : (zeroLocus ℂ I).Finite) (hcard : (zeroLocus ℂ I).ncard = P.natDegree) :
    I.IsRadical ∧ idealDegree I = P.natDegree := by
  have hdeg_I : idealDegree I = P.natDegree := by
    rw [idealDegree_def, eqv.toLinearEquiv.finrank_eq, finrank_quotient_span_eq_natDegree]
  have : Module.Finite ℂ (Polynomial ℂ ⧸ Ideal.span {P}) := (AdjoinRoot.powerBasis hP).finite
  have : Module.Finite ℂ (MvPolynomial σ ℂ ⧸ I) := Module.Finite.equiv eqv.toLinearEquiv.symm
  have hzl_rad : zeroLocus ℂ I.radical = zeroLocus ℂ I :=
    le_antisymm (zeroLocus_anti_mono Ideal.le_radical) (fun z hz f ⟨m, hfm⟩ ↦
      eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hz _ hfm))
  obtain ⟨_, hdeg_rad⟩ :=
    finite_and_idealDegree_eq_ncard_of_isRadical (Ideal.radical_isRadical I) (hzl_rad ▸ hfin)
  rw [hzl_rad, hcard] at hdeg_rad
  let facAlg : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial σ ℂ ⧸ I.radical) :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ ℂ I.radical) fun _ ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical ha)
  have hfac_mk (f : MvPolynomial σ ℂ) :
      facAlg.toLinearMap (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I.radical f := rfl
  have hfac_surj : Function.Surjective facAlg.toLinearMap := fun q ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q; exact ⟨Ideal.Quotient.mk I f, hfac_mk f⟩
  have hfn_eq : Module.finrank ℂ (MvPolynomial σ ℂ ⧸ I) =
      Module.finrank ℂ (MvPolynomial σ ℂ ⧸ I.radical) := by
    rw [← idealDegree_def, ← idealDegree_def, hdeg_I, hdeg_rad]
  have hfac_inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfn_eq).mpr hfac_surj
  refine ⟨fun f hf ↦ ?_, hdeg_I⟩
  have h0 := (hfac_mk f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff _ hfac_inj).mp h0)

/-- At `doubleCoverParabolaData = ![2, 3/2]`, `paramCriticalIdeal` is radical of `idealDegree = 6`.
-/
theorem idealDegree_paramCriticalIdeal_doubleCoverParabola_data :
    (paramCriticalIdeal doubleCoverParabolaParam doubleCoverParabolaSyzygy
        doubleCoverParabolaData 1).IsRadical ∧
      idealDegree (paramCriticalIdeal doubleCoverParabolaParam doubleCoverParabolaSyzygy
        doubleCoverParabolaData 1) = 6 := by
  let I := paramCriticalIdeal doubleCoverParabolaParam doubleCoverParabolaSyzygy
    doubleCoverParabolaData 1
  let P : Polynomial ℂ := Polynomial.X ^ 6 - Polynomial.X ^ 2 - 1
  have hP_ne : P ≠ 0 := fun h ↦ by have := congrArg (Polynomial.eval 0) h; simp [P] at this
  have hP_deg : P.natDegree = 6 := by
    have h1 : (Polynomial.X ^ 2 + 1 : Polynomial ℂ).natDegree <
        (Polynomial.X ^ 6 : Polynomial ℂ).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_) <;> simp
    change P.natDegree = 6
    rw [show P = Polynomial.X ^ 6 - (Polynomial.X ^ 2 + 1) by ring,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  let t : Polynomial ℂ ⧸ Ideal.span {P} := Ideal.Quotient.mk (Ideal.span {P}) Polynomial.X
  have ht_P : t ^ 6 - t ^ 2 - 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let toQ_raw : MvPolynomial (Fin 1 ⊕ Fin (2 - 1)) ℂ →ₐ[ℂ] (Polynomial ℂ ⧸ Ideal.span {P}) :=
    aeval (Sum.elim ![t] ![2 * t ^ 4 - 3])
  have hI_ker (a : MvPolynomial (Fin 1 ⊕ Fin (2 - 1)) ℂ) (ha : a ∈ I) : toQ_raw a = 0 := by
    change a ∈ RingHom.ker toQ_raw.toRingHom
    refine Ideal.span_le.mpr (fun p hp ↦ ?_)
      (by rwa [← paramCriticalIdeal_doubleCoverParabola_eq_span])
    rcases Set.mem_insert_iff.mp hp with rfl | hp'
    · change toQ_raw _ = 0; simp [toQ_raw]
    · rw [Set.mem_singleton_iff.mp hp']; change toQ_raw _ = 0; simpa [toQ_raw] using ht_P
  let φQ := Ideal.Quotient.liftₐ I toQ_raw hI_ker
  let fromQ_raw : Polynomial ℂ →ₐ[ℂ] (MvPolynomial (Fin 1 ⊕ Fin (2 - 1)) ℂ ⧸ I) :=
    Polynomial.aeval (Ideal.Quotient.mk I (X (Sum.inl 0)))
  have hP_ker (a : Polynomial ℂ) (ha : a ∈ Ideal.span {P}) : fromQ_raw a = 0 := by
    change a ∈ RingHom.ker fromQ_raw.toRingHom
    refine Ideal.span_le.mpr (fun p hp ↦ ?_) ha
    rw [Set.mem_singleton_iff.mp hp]; change fromQ_raw P = 0
    have hmem : X (Sum.inl 0) ^ 6 - X (Sum.inl 0) ^ 2 - 1 ∈ I := by
      change _ ∈ paramCriticalIdeal _ _ _ _; rw [paramCriticalIdeal_doubleCoverParabola_eq_span]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa [fromQ_raw, P] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let ψQ := Ideal.Quotient.liftₐ (Ideal.span {P}) fromQ_raw hP_ker
  have hφ_mk (p) : φQ (Ideal.Quotient.mk I p) = toQ_raw p := rfl
  have hψ_mk (p) : ψQ (Ideal.Quotient.mk (Ideal.span {P}) p) = fromQ_raw p := rfl
  have hcomp1 : ψQ.comp φQ = AlgHom.id ℂ _ := by
    apply AlgHom.ext; intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (ψQ.comp φQ).comp (Ideal.Quotient.mkₐ ℂ I) p = Ideal.Quotient.mkₐ ℂ I p
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun s ↦ ?_) p
    change ψQ (φQ (Ideal.Quotient.mk I (X s))) = Ideal.Quotient.mk I (X s); rw [hφ_mk]
    cases s with
    | inl i =>
      obtain rfl : i = 0 := Fin.ext (by omega)
      rw [show toQ_raw (X (Sum.inl 0)) = t by simp [toQ_raw], hψ_mk]; simp [fromQ_raw]
    | inr a =>
      obtain rfl : a = 0 := Fin.ext (by omega)
      have hlam_mem : X (Sum.inr 0) - (2 * X (Sum.inl 0) ^ 4 - 3) ∈ I := by
        change _ ∈ paramCriticalIdeal _ _ _ _; rw [paramCriticalIdeal_doubleCoverParabola_eq_span]
        exact Ideal.subset_span (Set.mem_insert _ _)
      rw [show toQ_raw (X (Sum.inr 0)) = Ideal.Quotient.mk (Ideal.span {P})
        (2 * Polynomial.X ^ 4 - 3) by simp only [toQ_raw, aeval_X, Sum.elim_inr,
          Matrix.cons_val_zero, t, map_sub, map_mul, map_pow, map_ofNat], hψ_mk]
      simpa only [fromQ_raw, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] using
        (Ideal.Quotient.eq.mpr hlam_mem).symm
  have hcomp2 : φQ.comp ψQ = AlgHom.id ℂ _ := by
    apply AlgHom.ext; intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change (φQ.comp ψQ).comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {P})) p =
      Ideal.Quotient.mkₐ ℂ (Ideal.span {P}) p
    refine DFunLike.congr_fun (Polynomial.algHom_ext ?_) p
    change φQ (ψQ (Ideal.Quotient.mk (Ideal.span {P}) Polynomial.X)) =
      Ideal.Quotient.mk (Ideal.span {P}) Polynomial.X
    rw [hψ_mk, show fromQ_raw Polynomial.X = Ideal.Quotient.mk I (X (Sum.inl 0)) from
      Polynomial.aeval_X _, hφ_mk]; simp [toQ_raw, t]
  obtain ⟨hfin_zl, hcard_zl⟩ := ncard_paramCriticalSet_doubleCoverParabola_data
  rw [paramCriticalSet_def] at hfin_zl hcard_zl; rw [← hP_deg]
  exact isRadical_and_idealDegree_of_algEquiv hP_ne
    (AlgEquiv.ofAlgHom φQ ψQ hcomp2 hcomp1) hfin_zl (hcard_zl.trans hP_deg.symm)

/-- **Disproof of Unqualified Degree Equality**: for `doubleCoverParabolaParam` at
`doubleCoverParabolaData = ![2, 3/2]`, `idealDegree (paramCriticalIdeal ...) = 6` whereas
`unitEDDegree parabolaImplicitPoly 1 = 3` (`6 ≠ 3`). -/
theorem idealDegree_paramCriticalIdeal_ne_unitEDDegree_doubleCoverParabola :
    idealDegree (paramCriticalIdeal doubleCoverParabolaParam doubleCoverParabolaSyzygy
      doubleCoverParabolaData 1) ≠ unitEDDegree parabolaImplicitPoly 1 := by
  rw [idealDegree_paramCriticalIdeal_doubleCoverParabola_data.2, unitEDDegree_parabolaImplicitPoly]
  decide

end DoubleCoverParabola

end Papers.arxiv_2607_13277
