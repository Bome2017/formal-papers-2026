module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "The Ferrers bound for
   spanning trees in bipartite graphs", arXiv:2603.17997, https://arxiv.org/abs/2603.17997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrictMajorization
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spectral and Majorization Ingredients for the Ferrers Bound

This module develops the real symmetric orthogonal projection API, Ky Fan's maximum principle,
and the majorization and strict Schur-concavity inequalities used in the proof of Ehrenborg's
conjecture (`arXiv:2603.17997`).

## Main declarations

* Orthogonal projections on finite real Euclidean space: `IsOrthProjection`,
  `isOrthProjection_def`, `isOrthProjection_iff`, `IsOrthProjection.isHermitian`,
  `IsOrthProjection.isIdempotentElem`, `IsOrthProjection.one_sub`,
  `IsOrthProjection.eigenvalues_eq_zero_or_one`, `IsOrthProjection.rank_eq_trace`,
  `IsOrthProjection.trace_eq_rank`, `IsOrthProjection.rank_le_card`,
  `IsOrthProjection.dotProduct_mulVec_nonneg`, `IsOrthProjection.dotProduct_mulVec_le_one`.
* Ky Fan's maximum principle: `kyFan_trace_le`, `exists_isOrthProjection_trace_eq`,
  `kyFan_isGreatest`, `kyFan_sSup_eq`.
* Majorization and strict Schur-concavity: `Majorizes`, `majorizes_def`, `majorizes_iff`,
  `majorizes_of_antitone`, `strict_schur_concave_sum`, `strict_schur_concave_sum_eq_iff`,
  `prod_le_of_majorizes`, `prod_eq_iff_of_antitone_majorizes`.

## Source correspondence

Read against `ferrers.tex`:

* `\label{thm:ky-fan}` and Appendix `\label{sec:A}`: `IsOrthProjection`,
  `IsOrthProjection.eigenvalues_eq_zero_or_one`, `IsOrthProjection.rank_eq_trace`,
  `IsOrthProjection.trace_eq_rank`, `IsOrthProjection.rank_le_card`,
  `IsOrthProjection.dotProduct_mulVec_nonneg`, `IsOrthProjection.dotProduct_mulVec_le_one`,
  `kyFan_trace_le`, `exists_isOrthProjection_trace_eq`, `kyFan_isGreatest`, `kyFan_sSup_eq`.
* `\label{def:majorization}`: `Majorizes`, `majorizes_def`, `majorizes_iff`,
  `majorizes_of_antitone`.
* `\label{prop:strict-schur}`: `strict_schur_concave_sum`, `strict_schur_concave_sum_eq_iff`,
  `prod_le_of_majorizes`, `prod_eq_iff_of_antitone_majorizes`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2603_17997

/-! ### 1. Orthogonal projections on finite real Euclidean space -/

/-- A real square matrix `P` is an orthogonal projection if it is symmetric (`Pᵀ = P`) and
idempotent (`P * P = P`). -/
def IsOrthProjection {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) : Prop :=
  P.IsSymm ∧ P * P = P

section OrthProjection

variable {ι : Type*} [Fintype ι]

/-- Definitional characterization of `IsOrthProjection`. -/
theorem isOrthProjection_def {P : Matrix ι ι ℝ} :
    IsOrthProjection P ↔ P.IsSymm ∧ P * P = P := by
  rw [IsOrthProjection]

/-- `P` is an orthogonal projection if and only if `P.IsSymm ∧ P * P = P`. -/
@[simp, grind =]
theorem isOrthProjection_iff {P : Matrix ι ι ℝ} :
    IsOrthProjection P ↔ P.IsSymm ∧ P * P = P :=
  isOrthProjection_def

/-- An orthogonal projection matrix is Hermitian. -/
theorem IsOrthProjection.isHermitian {P : Matrix ι ι ℝ} (hP : IsOrthProjection P) :
    P.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hP.1

/-- An orthogonal projection matrix is idempotent (`P * P = P`). -/
theorem IsOrthProjection.isIdempotentElem {P : Matrix ι ι ℝ} (hP : IsOrthProjection P) :
    IsIdempotentElem P :=
  hP.2

/-- For an orthogonal projection `P`, the quadratic form `v ⬝ᵥ (P *ᵥ v)` is nonnegative. -/
theorem IsOrthProjection.dotProduct_mulVec_nonneg {P : Matrix ι ι ℝ} (hP : IsOrthProjection P)
    (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by
  have hmul : v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    calc
      v ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ ((P * P) *ᵥ v) := by rw [hP.2]
      _ = v ⬝ᵥ (P *ᵥ (P *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = (v ᵥ* P) ⬝ᵥ (P *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
      _ = (Pᵀ *ᵥ v) ⬝ᵥ (P *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by rw [hP.1.eq]
  rw [hmul]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

section DecidableEq

variable [DecidableEq ι]

/-- The complement `1 - P` of an orthogonal projection `P` is an orthogonal projection. -/
theorem IsOrthProjection.one_sub {P : Matrix ι ι ℝ} (hP : IsOrthProjection P) :
    IsOrthProjection (1 - P) := by
  refine ⟨Matrix.isSymm_one.sub hP.1, ?_⟩
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP.2]
  abel

/-- Every eigenvalue of an orthogonal projection matrix is either `0` or `1`. -/
theorem IsOrthProjection.eigenvalues_eq_zero_or_one {P : Matrix ι ι ℝ} (hP : IsOrthProjection P)
    (i : ι) :
    hP.isHermitian.eigenvalues i = 0 ∨ hP.isHermitian.eigenvalues i = 1 := by
  set μ : ℝ := hP.isHermitian.eigenvalues i
  set v : ι → ℝ := ⇑(hP.isHermitian.eigenvectorBasis i)
  have hv : P *ᵥ v = μ • v := hP.isHermitian.mulVec_eigenvectorBasis i
  have hv2 : (P * P) *ᵥ v = (μ * μ) • v := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
  rw [hP.2, hv] at hv2
  have hv_ne : v ≠ 0 := by
    intro h
    apply hP.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    exact PiLp.ext fun r ↦ congr_fun h r
  have hμ : μ = μ * μ := smul_left_injective ℝ hv_ne hv2
  have hfac : μ * (μ - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end DecidableEq

/-- The rank of an orthogonal projection matrix equals its trace. -/
theorem IsOrthProjection.rank_eq_trace {P : Matrix ι ι ℝ} (hP : IsOrthProjection P) :
    (P.rank : ℝ) = P.trace := by
  classical
  rw [hP.isHermitian.rank_eq_card_non_zero_eigs, hP.isHermitian.trace_eq_sum_eigenvalues]
  have hterm : ∀ i : ι,
      hP.isHermitian.eigenvalues i = if hP.isHermitian.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
    intro i
    rcases hP.eigenvalues_eq_zero_or_one i with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    (Fintype.card {i : ι // hP.isHermitian.eigenvalues i ≠ 0} : ℝ)
        = ((Finset.univ.filter fun i : ι ↦ hP.isHermitian.eigenvalues i ≠ 0).card : ℝ) := by
          rw [Fintype.card_subtype]
    _ = ∑ i : ι, if hP.isHermitian.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum]
          simp
    _ = ∑ i : ι, hP.isHermitian.eigenvalues i :=
          Finset.sum_congr rfl fun i _ ↦ (hterm i).symm

/-- The trace of an orthogonal projection matrix equals its rank. -/
theorem IsOrthProjection.trace_eq_rank {P : Matrix ι ι ℝ} (hP : IsOrthProjection P) :
    P.trace = (P.rank : ℝ) :=
  hP.rank_eq_trace.symm

/-- The rank of an orthogonal projection matrix is at most `Fintype.card ι`. -/
theorem IsOrthProjection.rank_le_card {P : Matrix ι ι ℝ} (hP : IsOrthProjection P) :
    P.rank ≤ Fintype.card ι := by
  classical
  rw [hP.isHermitian.rank_eq_card_non_zero_eigs]
  exact Fintype.card_subtype_le _

/-- For an orthogonal projection `P` and a vector `v` with `v ⬝ᵥ v ≤ 1`,
`v ⬝ᵥ (P *ᵥ v) ≤ 1`. -/
theorem IsOrthProjection.dotProduct_mulVec_le_one {P : Matrix ι ι ℝ} (hP : IsOrthProjection P)
    {v : ι → ℝ} (hv : v ⬝ᵥ v ≤ 1) : v ⬝ᵥ (P *ᵥ v) ≤ 1 := by
  classical
  have hnonneg := hP.one_sub.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnonneg
  linarith

end OrthProjection

/-! ### 2. Ky Fan's maximum principle -/

section KyFan

private lemma card_filter_val_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin m ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma trace_eq_sum_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (A : Matrix ι ι ℝ) :
    Matrix.trace A =
      ∑ j : ι, ⇑(hS.eigenvectorBasis j) ⬝ᵥ (A *ᵥ ⇑(hS.eigenvectorBasis j)) := by
  let U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
  have htrace : Matrix.trace A = Matrix.trace (star U * (A * U)) := by
    calc
      Matrix.trace A = Matrix.trace (A * (U * star U)) := by
        rw [← Unitary.coe_star, Unitary.coe_mul_star_self hS.eigenvectorUnitary, mul_one]
      _ = Matrix.trace (star U * (A * U)) := by
        rw [Matrix.trace_mul_cycle']
  rw [htrace, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
    Matrix.star_apply, star_trivial, U, hS.eigenvectorUnitary_apply, Finset.mul_sum]

private lemma eigenbasis_dotProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (j : ι) :
    ⇑(hS.eigenvectorBasis j) ⬝ᵥ ⇑(hS.eigenvectorBasis j) = 1 := by
  let U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU : star U * U = 1 := by simp [U]
  have h1 : (star U * U) j j = 1 := by
    rw [hU, Matrix.one_apply_eq]
  simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, U,
    hS.eigenvectorUnitary_apply, dotProduct] using h1

/-- **Ky Fan's maximum principle (upper bound):** for any real symmetric matrix `S` and any
orthogonal projection `P` of rank `k`, `Matrix.trace (P * S)` is at most the sum of the `k`
largest eigenvalues of `S`. -/
theorem kyFan_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S P : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hP : IsOrthProjection P) {k : ℕ} (hk : P.rank = k) :
    Matrix.trace (P * S) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < k),
        hS.eigenvalues₀ i := by
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin m)
  let u : Fin m → (ι → ℝ) := fun i ↦ ⇑(hS.eigenvectorBasis (e i))
  let d : Fin m → ℝ := fun i ↦ u i ⬝ᵥ (P *ᵥ u i)
  let θ : Fin m → ℝ := hS.eigenvalues₀
  have hd_nonneg : ∀ i : Fin m, 0 ≤ d i := fun i ↦ hP.dotProduct_mulVec_nonneg (u i)
  have hd_le_one : ∀ i : Fin m, d i ≤ 1 := fun i ↦
    hP.dotProduct_mulVec_le_one (eigenbasis_dotProduct_self hS (e i)).le
  have hd_sum : ∑ i : Fin m, d i = (k : ℝ) := by
    have hre : ∑ i : Fin m, d i =
        ∑ j : ι, ⇑(hS.eigenvectorBasis j) ⬝ᵥ (P *ᵥ ⇑(hS.eigenvectorBasis j)) :=
      Equiv.sum_comp e fun j ↦ ⇑(hS.eigenvectorBasis j) ⬝ᵥ (P *ᵥ ⇑(hS.eigenvectorBasis j))
    rw [hre, ← trace_eq_sum_eigenbasis hS P, hP.trace_eq_rank, hk]
  have htrace_PS : Matrix.trace (P * S) = ∑ i : Fin m, θ i * d i := by
    rw [trace_eq_sum_eigenbasis hS (P * S), ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSe : S *ᵥ u i = θ i • u i := by
      have hmul := hS.mulVec_eigenvectorBasis (e i)
      simpa only [u, θ, Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using hmul
    rw [← Matrix.mulVec_mulVec, hSe, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [htrace_PS]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hd0 : ∀ i : Fin m, d i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hd_nonneg r).mp (by simpa using hd_sum) i
        (Finset.mem_univ i)
    simp [hd0]
  · have hk_le : k ≤ m := hk ▸ hP.rank_le_card
    let k₀ : Fin m := ⟨k - 1, by omega⟩
    let θk : ℝ := θ k₀
    let A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < k
    have hA_card : A.card = k := card_filter_val_lt hk_le
    have hsum_split : ∑ i : Fin m, θ i * d i =
        ∑ i ∈ A, θ i * d i + ∑ i ∈ Aᶜ, θ i * d i := by
      rw [← Finset.sum_add_sum_compl A (fun i ↦ θ i * d i)]
    have htail : ∑ i ∈ Aᶜ, θ i * d i ≤ θk * ∑ i ∈ Aᶜ, d i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hnotA : ¬ i.val < k := by simpa [A] using Finset.mem_compl.mp hi
      have hki : k₀ ≤ i := Fin.le_def.mpr (by simp only [k₀]; omega)
      exact mul_le_mul_of_nonneg_right (hS.eigenvalues₀_antitone hki) (hd_nonneg i)
    have hcompl_d : ∑ i ∈ Aᶜ, d i = ∑ i ∈ A, (1 - d i) := by
      have hd_split : ∑ i ∈ A, d i + ∑ i ∈ Aᶜ, d i = (k : ℝ) := by
        rw [Finset.sum_add_sum_compl A d, hd_sum]
      have hA_one : ∑ _i ∈ A, (1 : ℝ) = (k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hA_card]
      rw [Finset.sum_sub_distrib, hA_one]
      linarith
    have hhead : θk * ∑ i ∈ A, (1 - d i) ≤ ∑ i ∈ A, θ i * (1 - d i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hinA : i.val < k := (Finset.mem_filter.mp hi).2
      have hik : i ≤ k₀ := Fin.le_def.mpr (by simp only [k₀]; omega)
      exact mul_le_mul_of_nonneg_right (hS.eigenvalues₀_antitone hik)
        (sub_nonneg.mpr (hd_le_one i))
    have hfinal : ∑ i ∈ A, (θ i * d i + θ i * (1 - d i)) = ∑ i ∈ A, θ i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      ∑ i : Fin m, θ i * d i
          = ∑ i ∈ A, θ i * d i + ∑ i ∈ Aᶜ, θ i * d i := hsum_split
      _ ≤ ∑ i ∈ A, θ i * d i + θk * ∑ i ∈ Aᶜ, d i := add_le_add le_rfl htail
      _ = ∑ i ∈ A, θ i * d i + θk * ∑ i ∈ A, (1 - d i) := by rw [hcompl_d]
      _ ≤ ∑ i ∈ A, θ i * d i + ∑ i ∈ A, θ i * (1 - d i) := add_le_add le_rfl hhead
      _ = ∑ i ∈ A, (θ i * d i + θ i * (1 - d i)) := (Finset.sum_add_distrib).symm
      _ = ∑ i ∈ A, θ i := hfinal

/-- **Ky Fan's maximum principle (attainment):** for any real symmetric matrix `S` and any
`k ≤ Fintype.card ι`, there exists an orthogonal projection `P` of rank `k` attaining
`Matrix.trace (P * S) = ∑ i < k, hS.eigenvalues₀ i`. -/
theorem exists_isOrthProjection_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ P : Matrix ι ι ℝ, IsOrthProjection P ∧ P.rank = k ∧
      Matrix.trace (P * S) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < k),
          hS.eigenvalues₀ i := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let dk : ι → ℝ := fun j ↦ if (e.symm j).val < k then 1 else 0
  let Dk : Matrix ι ι ℝ := Matrix.diagonal dk
  let P : Matrix ι ι ℝ := Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary Dk
  have hP_symm : P.IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    have hDk_star : star Dk = Dk := by
      rw [Matrix.star_eq_conjTranspose]
      exact (Matrix.isHermitian_diagonal dk).eq
    rw [← map_star (Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary) Dk, hDk_star]
  have hDk_sq : Dk * Dk = Dk := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext j
    simp only [dk]
    split_ifs <;> ring
  have hP_sq : P * P = P := by
    simp only [P, ← map_mul, hDk_sq]
  have hP : IsOrthProjection P := ⟨hP_symm, hP_sq⟩
  have htrace_conj : ∀ M : Matrix ι ι ℝ,
      Matrix.trace (Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary M) = Matrix.trace M := by
    intro M
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self hS.eigenvectorUnitary, Matrix.one_mul]
  have hP_rank : P.rank = k := by
    apply (Nat.cast_inj (R := ℝ)).mp
    rw [hP.rank_eq_trace, htrace_conj Dk, Matrix.trace_diagonal, ← Equiv.sum_comp e]
    simp only [dk, e, Equiv.symm_apply_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_val_lt hk]
  have hS_spec : S = Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary
      (Matrix.diagonal hS.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hS.spectral_theorem
  have hPS : Matrix.trace (P * S) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < k),
        hS.eigenvalues₀ i := by
    conv_lhs => rw [hS_spec]
    rw [show P * Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary (Matrix.diagonal hS.eigenvalues) =
        Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary (Dk * Matrix.diagonal hS.eigenvalues) from
      (map_mul (Unitary.conjStarAlgAut ℝ _ hS.eigenvectorUnitary) Dk
        (Matrix.diagonal hS.eigenvalues)).symm]
    rw [htrace_conj, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Equiv.sum_comp e]
    have hterm : ∀ i : Fin (Fintype.card ι),
        dk (e i) * hS.eigenvalues (e i) =
          if i.val < k then hS.eigenvalues₀ i else 0 := by
      intro i
      simp only [dk, Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter]
  exact ⟨P, hP, hP_rank, hPS⟩

/-- **Ky Fan's maximum principle (`IsGreatest`):** for any real symmetric matrix `S` and
`k ≤ Fintype.card ι`, the sum of the `k` largest eigenvalues of `S` is the maximum of
`Matrix.trace (P * S)` over all rank-`k` orthogonal projections `P`. -/
theorem kyFan_isGreatest {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    IsGreatest
      {r : ℝ | ∃ P : Matrix ι ι ℝ, IsOrthProjection P ∧ P.rank = k ∧ Matrix.trace (P * S) = r}
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < k),
        hS.eigenvalues₀ i) :=
  ⟨exists_isOrthProjection_trace_eq hS hk, by
    rintro r ⟨P, hP, hPrank, rfl⟩
    exact kyFan_trace_le hS hP hPrank⟩

/-- **Ky Fan's maximum principle (`sSup`):** for any real symmetric matrix `S` and
`k ≤ Fintype.card ι`, `sSup {Matrix.trace (P * S) | IsOrthProjection P ∧ P.rank = k}` equals
the sum of the `k` largest eigenvalues of `S`. -/
theorem kyFan_sSup_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    sSup
      {r : ℝ | ∃ P : Matrix ι ι ℝ, IsOrthProjection P ∧ P.rank = k ∧ Matrix.trace (P * S) = r} =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < k),
        hS.eigenvalues₀ i :=
  (kyFan_isGreatest hS hk).csSup_eq

end KyFan

/-! ### 3. Majorization and strict Schur-concavity -/

section Majorization

/-- `Majorizes x y` means `x` majorizes `y`: for every `1 ≤ k < m`, the sum of the `k` largest
coordinates of `x` is at least the sum of the `k` largest coordinates of `y`, and the total sums
are equal (`TauCeti.MajorizedBy y x`). -/
def Majorizes {m : ℕ} (x y : Fin m → ℝ) : Prop :=
  TauCeti.MajorizedBy y x

/-- Definitional characterization of `Majorizes`. -/
theorem majorizes_def {m : ℕ} {x y : Fin m → ℝ} :
    Majorizes x y ↔ TauCeti.MajorizedBy y x := by
  rw [Majorizes]

/-- `Majorizes x y` holds if and only if the decreasing prefix sums of `y` are bounded by those
of `x` for `1 ≤ k < m` and the total sums of `x` and `y` agree. -/
@[simp, grind =]
theorem majorizes_iff {m : ℕ} {x y : Fin m → ℝ} :
    Majorizes x y ↔
      (∀ k : ℕ, 1 ≤ k → k < m →
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), TauCeti.decSort y i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), TauCeti.decSort x i) ∧
        ∑ i, x i = ∑ i, y i := by
  rw [majorizes_def, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def]
  constructor
  · rintro ⟨hpref, hsum⟩
    refine ⟨fun k _ _ ↦ ?_, hsum.symm⟩
    simpa only [TauCeti.prefixSum_def] using hpref k
  · rintro ⟨hpref, hsum⟩
    refine ⟨fun k ↦ ?_, hsum.symm⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rcases lt_or_ge k m with hkm | hmk
      · simpa only [TauCeti.prefixSum_def] using hpref k hkpos hkm
      · rw [TauCeti.prefixSum_of_le hmk, TauCeti.prefixSum_of_le hmk,
          TauCeti.sum_decSort, TauCeti.sum_decSort, hsum]

/-- Two weakly decreasing tuples `x` and `y` satisfy `Majorizes x y` whenever every prefix sum of
`y` of length `1 ≤ k < m` is at most that of `x` and their total sums are equal. -/
theorem majorizes_of_antitone {m : ℕ} {x y : Fin m → ℝ}
    (hx : Antitone x) (hy : Antitone y)
    (hpref : ∀ k : ℕ, 1 ≤ k → k < m →
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), y i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), x i)
    (hsum : ∑ i, x i = ∑ i, y i) :
    Majorizes x y := by
  rw [majorizes_iff, TauCeti.decSort_eq_self_of_antitone hx,
    TauCeti.decSort_eq_self_of_antitone hy]
  exact ⟨hpref, hsum⟩

private lemma strictConcaveOn_Ici_min {m : ℕ} {x y : Fin m → ℝ} {φ : ℝ → ℝ} (hm : 0 < m)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hφ : StrictConcaveOn ℝ (Set.Ioi 0) φ) :
    let a : ℝ := min (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ x)
      (Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ y)
    StrictConcaveOn ℝ (Set.Ici a) φ ∧ ∀ i, x i ∈ Set.Ici a := by
  intro a
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hax : 0 < Finset.univ.inf' hne x := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hx i
  have hay : 0 < Finset.univ.inf' hne y := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hy i
  have ha : 0 < a := lt_min hax hay
  have hsub : Set.Ici a ⊆ Set.Ioi 0 := fun _ ht ↦ lt_of_lt_of_le ha ht
  refine ⟨⟨convex_Ici a, fun u hu v hv huv s t hs ht hst ↦
    hφ.2 (hsub hu) (hsub hv) huv hs ht hst⟩, fun i ↦ ?_⟩
  exact (min_le_left _ _).trans (Finset.inf'_le x (Finset.mem_univ i))

/-- **Strict Schur-concavity (Karamata's inequality for strictly concave functions):**
if `x, y : Fin m → ℝ` have strictly positive coordinates and `x` majorizes `y`, then for every
strictly concave function `φ` on `(0, ∞)`, `∑ i, φ (x i) ≤ ∑ i, φ (y i)`. -/
theorem strict_schur_concave_sum {m : ℕ} {x y : Fin m → ℝ} {φ : ℝ → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hmaj : Majorizes x y)
    (hφ : StrictConcaveOn ℝ (Set.Ioi 0) φ) :
    ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨hφ_I, hx_I⟩ := strictConcaveOn_Ici_min hm hx hy hφ
    exact (majorizes_def.mp hmaj).sum_comp_ge_of_concaveOn hφ_I.concaveOn hx_I

/-- **Equality characterization in strict Schur-concavity:** if `x, y : Fin m → ℝ` are weakly
decreasing with strictly positive coordinates, `x` majorizes `y`, and `φ` is strictly concave on
`(0, ∞)`, then `∑ i, φ (x i) = ∑ i, φ (y i)` if and only if `x = y`. -/
theorem strict_schur_concave_sum_eq_iff {m : ℕ} {x y : Fin m → ℝ} {φ : ℝ → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hmaj : Majorizes x y)
    (hφ : StrictConcaveOn ℝ (Set.Ioi 0) φ) (hx_anti : Antitone x) (hy_anti : Antitone y) :
    ∑ i, φ (x i) = ∑ i, φ (y i) ↔ x = y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Subsingleton.elim x y]
  · obtain ⟨hφ_I, hx_I⟩ := strictConcaveOn_Ici_min hm hx hy hφ
    have heq := (majorizes_def.mp hmaj).sum_comp_eq_iff_decSort_eq_of_strictConcaveOn hφ_I hx_I
    rw [TauCeti.decSort_eq_self_of_antitone hy_anti,
      TauCeti.decSort_eq_self_of_antitone hx_anti] at heq
    exact ⟨fun h ↦ (heq.mp h.symm).symm, fun h ↦ (heq.mpr h.symm).symm⟩

/-- If `x, y : Fin m → ℝ` have strictly positive coordinates and `x` majorizes `y`, then
`∏ i, x i ≤ ∏ i, y i`. -/
theorem prod_le_of_majorizes {m : ℕ} {x y : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hmaj : Majorizes x y) :
    ∏ i, x i ≤ ∏ i, y i := by
  have hlog : ∑ i, Real.log (x i) ≤ ∑ i, Real.log (y i) :=
    strict_schur_concave_sum hx hy hmaj strictConcaveOn_log_Ioi
  rw [← Real.log_prod fun i _ ↦ (hx i).ne', ← Real.log_prod fun i _ ↦ (hy i).ne'] at hlog
  exact (Real.log_le_log_iff (Finset.prod_pos fun i _ ↦ hx i)
    (Finset.prod_pos fun i _ ↦ hy i)).mp hlog

/-- If `x, y : Fin m → ℝ` are weakly decreasing with strictly positive coordinates and `x`
majorizes `y`, then `∏ i, x i = ∏ i, y i` if and only if `x = y`. -/
theorem prod_eq_iff_of_antitone_majorizes {m : ℕ} {x y : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hmaj : Majorizes x y)
    (hx_anti : Antitone x) (hy_anti : Antitone y) :
    ∏ i, x i = ∏ i, y i ↔ x = y := by
  have hlog_eq : ∏ i, x i = ∏ i, y i ↔ ∑ i, Real.log (x i) = ∑ i, Real.log (y i) := by
    rw [← Real.log_prod fun i _ ↦ (hx i).ne', ← Real.log_prod fun i _ ↦ (hy i).ne']
    exact (Real.log_injOn_pos.eq_iff (Finset.prod_pos fun i _ ↦ hx i)
      (Finset.prod_pos fun i _ ↦ hy i)).symm
  exact hlog_eq.trans
    (strict_schur_concave_sum_eq_iff hx hy hmaj strictConcaveOn_log_Ioi hx_anti hy_anti)

end Majorization

end Papers.arxiv_2603_17997
