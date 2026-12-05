module

/- Source paper attribution (adapted work):
Title: Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras
Author: Oksana Bezushchak
Source: https://arxiv.org/abs/2601.06950 (arXiv:2601.06950v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Copyright: Copyright © 2026 Oksana Bezushchak
Adaptation notice: Formalized in Lean 4 from the arXiv preprint above; modified from the
original LaTeX source.
Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Endorsement: This adaptation does not imply endorsement by the author or licensor.
-/

public import PaperLib.LinearAlgebra.Matrix.PolynomialRank
public import PaperLib.RingTheory.SimpleRing.LocallyMatrix
public import PaperLib.RingTheory.SimpleRing.LocallyMatrixInvariants
public import PaperLib.RingTheory.TensorProduct.InfiniteTensorAlgebra
public import Papers.arxiv_2601_06950.Basic
public import Papers.arxiv_2601_06950.RankPreservers

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Section 3: Determinant-Preserving Mappings of Locally Matrix Algebras

This module formalizes Section 3 of Bezushchak,
*Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras*:

- `Papers.arxiv_2601_06950.lemma2_matrix_rank_eq_sup_deg_det`: characterization of matrix rank
  as the supremum of `natDegree det (t • a + b)` over `b : Matrix (Fin n) (Fin n) F` (Lemma 2).
- `Papers.arxiv_2601_06950.lemma3_normalizedRank_le_of_preservesNormalizedDet`: every
  normalized determinant-preserving linear map `φ : A →ₗ[F] B` over `F = ℝ` or `ℂ` satisfies
  `normalizedRank a ≤ normalizedRank (φ a)` (Lemma 3).
- `Papers.arxiv_2601_06950.corollary3_bijective_of_surjective_normalizedDetPreserving`: every
  surjective normalized determinant-preserving linear map `φ : A →ₗ[F] B` is bijective and
  preserves the normalized rank (Corollary 3).
- `Papers.arxiv_2601_06950.theorem2_surjective_normalizedDetPreserving`: structure theorem for
  surjective normalized determinant-preserving linear mappings `φ : A →ₗ[F] B` over `ℝ` or `ℂ`
  (Theorem 2).
- `Papers.arxiv_2601_06950.theorem2_infiniteDim_witness`: non-vacuity witness instantiating
  Theorem 2 on the infinite-dimensional locally matrix algebra `⨂_{k ∈ ℕ} M₂(ℂ)`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2601_06950

open PaperLib
open scoped Polynomial

public section

/-! ### 1. Matrix Rank via Polynomial Pencils (Lemma 2) -/

section Lemma2

/-- **Lemma 2**: For any `n × n` matrix `a` over a field `F`, its rank equals
the supremum of `deg det (t • a + b)` as `b` ranges over `Matrix (Fin n) (Fin n) F`. -/
theorem lemma2_matrix_rank_eq_sup_deg_det {F : Type*} [Field F] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) F) :
    a.rank = sSup { d : ℕ | ∃ b : Matrix (Fin n) (Fin n) F,
      ((Polynomial.X : F[X]) • a.map Polynomial.C + b.map Polynomial.C).det.natDegree = d } :=
  Matrix.rank_eq_sSup_natDegree_det_X_smul_add a

end Lemma2

/-! ### 2. Normalized Rank Inequality and Bijectivity (Lemma 3 and Corollary 3) -/

section Lemma3AndCorollary3

private theorem matrix_eq_sum_smul_single {F : Type*} [Semiring F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : F) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_and]
  simp

private theorem eval_det_X_smul_add {F : Type*} [CommRing F] {n : ℕ}
    (M M' : Matrix (Fin n) (Fin n) F) (c : F) :
    ((Polynomial.X : F[X]) • M.map Polynomial.C + M'.map Polynomial.C).det.eval c =
      (c • M + M').det := by
  have hmap := RingHom.map_det (Polynomial.evalRingHom c)
    ((Polynomial.X : F[X]) • M.map Polynomial.C + M'.map Polynomial.C)
  rw [← Polynomial.coe_evalRingHom, hmap]
  congr 1
  ext i j
  simp [Polynomial.evalRingHom]
  ring

/-- **Lemma 3**: If `F` is `ℝ` or `ℂ` (`[RCLike F]`), `A` and `B` are unital
locally matrix `F`-algebras, and `φ : A →ₗ[F] B` preserves the normalized determinant, then
`Algebra.normalizedRank F hA a ≤ Algebra.normalizedRank F hB (φ a)` for all `a : A`. -/
theorem lemma3_normalizedRank_le_of_preservesNormalizedDet {F A B : Type*} [RCLike F]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (hA : Algebra.IsLocallyMatrix F A) (hB : Algebra.IsLocallyMatrix F B)
    (φ : A →ₗ[F] B) (hφ : PreservesNormalizedDet hA hB φ) (a : A) :
    Algebra.normalizedRank F hA a ≤ Algebra.normalizedRank F hB (φ a) := by
  classical
  obtain ⟨n, hn, A', haA', ⟨eA⟩⟩ := hA {a}
  have ha : a ∈ A' := haA' (by simp)
  let SA : Finset B := Finset.univ.image fun p : Fin n × Fin n ↦
    φ (eA.symm (Matrix.single p.1 p.2 1) : A)
  obtain ⟨m, hm, B', hSB', ⟨eB⟩⟩ := hB SA
  have hφ_mem : ∀ x : A, x ∈ A' → φ x ∈ B' := by
    intro x hx
    have h1 : A'.val ⟨x, hx⟩ = A'.val (eA.symm (eA ⟨x, hx⟩)) :=
      congrArg A'.val (eA.symm_apply_apply ⟨x, hx⟩).symm
    rw [matrix_eq_sum_smul_single (eA ⟨x, hx⟩), map_sum, map_sum] at h1
    have hx_eq : x = ∑ i : Fin n, ∑ j : Fin n,
        (eA ⟨x, hx⟩) i j • (eA.symm (Matrix.single i j 1) : A) := by
      simpa only [map_sum, map_smul, Subalgebra.coe_val] using h1
    rw [hx_eq, map_sum]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    rw [map_sum]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    rw [map_smul]
    exact Subalgebra.smul_mem _
      (hSB' (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))) _
  let M : Matrix (Fin n) (Fin n) F := eA ⟨a, ha⟩
  let N : Matrix (Fin m) (Fin m) F := eB ⟨φ a, hφ_mem a ha⟩
  obtain ⟨M', hP_ne, hP_deg⟩ := Matrix.exists_det_X_smul_add_natDegree_eq_rank M
  let P : F[X] := ((Polynomial.X : F[X]) • M.map Polynomial.C + M'.map Polynomial.C).det
  let a' : A := (eA.symm M' : A)
  have ha' : a' ∈ A' := (eA.symm M').2
  have ha'_mat : eA ⟨a', ha'⟩ = M' := by
    have hsub : (⟨a', ha'⟩ : A') = eA.symm M' := Subtype.ext rfl
    rw [hsub, eA.apply_symm_apply]
  let N' : Matrix (Fin m) (Fin m) F := eB ⟨φ a', hφ_mem a' ha'⟩
  let Q : F[X] := ((Polynomial.X : F[X]) • N.map Polynomial.C + N'.map Polynomial.C).det
  have hnorm_pow_eq : ∀ r : ℝ, ‖(P ^ m).eval (r : F)‖ = ‖(Q ^ n).eval (r : F)‖ := by
    intro r
    let xr : A := (r : F) • a + a'
    have hxr : xr ∈ A' := A'.add_mem (A'.smul_mem ha (r : F)) ha'
    have hxr_mat : eA ⟨xr, hxr⟩ = (r : F) • M + M' := by
      have hsub : (⟨xr, hxr⟩ : A') = (r : F) • ⟨a, ha⟩ + ⟨a', ha'⟩ := Subtype.ext rfl
      rw [hsub, map_add, map_smul, ha'_mat]
    have hφxr : φ xr = (r : F) • φ a + φ a' := by
      simp only [xr, map_add, map_smul]
    have hφxr_mat : eB ⟨φ xr, hφ_mem xr hxr⟩ = (r : F) • N + N' := by
      have hsub : (⟨φ xr, hφ_mem xr hxr⟩ : B') =
          (r : F) • ⟨φ a, hφ_mem a ha⟩ + ⟨φ a', hφ_mem a' ha'⟩ := Subtype.ext hφxr
      rw [hsub, map_add, map_smul]
    have hdet_eq := hφ xr
    rw [Algebra.normalizedDet_eq_of_mem_matrixSubalgebra hB hm B' eB (hφ_mem xr hxr),
      Algebra.normalizedDet_eq_of_mem_matrixSubalgebra hA hn A' eA hxr,
      hφxr_mat, hxr_mat, ← eval_det_X_smul_add N N' (r : F),
      ← eval_det_X_smul_add M M' (r : F)] at hdet_eq
    change ‖Q.eval (r : F)‖ ^ ((1 : ℝ) / (m : ℝ)) =
      ‖P.eval (r : F)‖ ^ ((1 : ℝ) / (n : ℝ)) at hdet_eq
    have hpow := congrArg (fun t : ℝ ↦ t ^ ((n : ℝ) * (m : ℝ))) hdet_eq.symm
    rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)] at hpow
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hexpL : ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * (m : ℝ)) = (m : ℝ) := by
      field_simp [hn0]
    have hexpR : ((1 : ℝ) / (m : ℝ)) * ((n : ℝ) * (m : ℝ)) = (n : ℝ) := by
      field_simp [hm0]
    rw [hexpL, hexpR, Real.rpow_natCast, Real.rpow_natCast, ← norm_pow, ← norm_pow,
      ← Polynomial.eval_pow, ← Polynomial.eval_pow] at hpow
    exact hpow
  have hdeg_eq := (Polynomial.natDegree_eq_of_norm_eval_eq (R₀ := 0)
    (fun r _ ↦ hnorm_pow_eq r)).2
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg_eq
  have hQ_le : Q.natDegree ≤ N.rank := Matrix.natDegree_det_X_smul_add_le_rank N N'
  have hmul_le : m * M.rank ≤ n * N.rank := by
    calc m * M.rank = m * P.natDegree := by rw [hP_deg]
      _ = n * Q.natDegree := hdeg_eq
      _ ≤ n * N.rank := Nat.mul_le_mul_left n hQ_le
  rw [Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hA hn A' eA ha,
    Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hB hm B' eB (hφ_mem a ha)]
  change (M.rank : ℚ) / (n : ℚ) ≤ (N.rank : ℚ) / (m : ℚ)
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  rw [div_le_div_iff₀ hn_pos hm_pos]
  have hmul_q : ((M.rank : ℚ) * (m : ℚ)) ≤ ((N.rank : ℚ) * (n : ℚ)) := by
    have hmul_comm : M.rank * m ≤ N.rank * n := by
      simpa [Nat.mul_comm] using hmul_le
    exact_mod_cast hmul_comm
  exact hmul_q

/-- **Corollary 3**: Under the hypotheses of
`lemma3_normalizedRank_le_of_preservesNormalizedDet`, if `φ : A →ₗ[F] B` is surjective, then `φ` is
bijective and preserves the normalized rank. -/
theorem corollary3_bijective_of_surjective_normalizedDetPreserving {F A B : Type*} [RCLike F]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (hA : Algebra.IsLocallyMatrix F A) (hB : Algebra.IsLocallyMatrix F B)
    (φ : A →ₗ[F] B) (hφ : PreservesNormalizedDet hA hB φ)
    (hsurj : Function.Surjective φ) :
    Function.Bijective φ ∧ PreservesNormalizedRank hA hB φ := by
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hle := lemma3_normalizedRank_le_of_preservesNormalizedDet hA hB φ hφ a
    rw [ha, Algebra.normalizedRank_zero hB] at hle
    have h0 : Algebra.normalizedRank F hA a = 0 :=
      le_antisymm hle (Algebra.normalizedRank_nonneg hA a)
    exact (Algebra.normalizedRank_eq_zero_iff hA).mp h0
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  refine ⟨hbij, fun a ↦ ?_⟩
  let e : A ≃ₗ[F] B := LinearEquiv.ofBijective φ hbij
  have hφ_inv : PreservesNormalizedDet hB hA e.symm.toLinearMap := by
    intro b
    have h := (hφ (e.symm b)).symm
    have heq : φ (e.symm b) = b := e.apply_symm_apply b
    rw [heq] at h
    exact h
  have hle1 := lemma3_normalizedRank_le_of_preservesNormalizedDet hA hB φ hφ a
  have hle2 := lemma3_normalizedRank_le_of_preservesNormalizedDet hB hA e.symm.toLinearMap
    hφ_inv (φ a)
  have hinv_apply : e.symm.toLinearMap (φ a) = a := e.symm_apply_apply a
  rw [hinv_apply] at hle2
  exact le_antisymm hle2 hle1

end Lemma3AndCorollary3

/-! ### 3. Structure of Surjective Normalized Determinant-Preserving Mappings (Theorem 2) -/

section Theorem2

/-- **Theorem 2**: Let `A, B` be unital locally matrix algebras over a field
`F = ℝ` or `ℂ` (`[RCLike F]`), and let `φ : A →ₗ[F] B` be a surjective linear mapping that
preserves the normalized determinant. Then there exist units `X, Y : Bˣ` with
`Algebra.normalizedDet F hB (X.val * Y.val) = 1`, and either an `F`-algebra isomorphism
`φ₁ : A ≃ₐ[F] B` such that `∀ a : A, φ a = X.val * φ₁ a * Y.val`, or an `F`-algebra
anti-isomorphism `φ₂ : A ≃ₐ[F] Bᵐᵒᵖ` such that `∀ a : A, φ a = X.val * (φ₂ a).unop * Y.val`. -/
theorem theorem2_surjective_normalizedDetPreserving {F A B : Type*} [RCLike F]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (hA : Algebra.IsLocallyMatrix F A) (hB : Algebra.IsLocallyMatrix F B)
    (φ : A →ₗ[F] B) (hφ : PreservesNormalizedDet hA hB φ)
    (hsurj : Function.Surjective φ) :
    ∃ (X Y : Bˣ),
      Algebra.normalizedDet F hB (X.val * Y.val) = 1 ∧
      ((∃ φ₁ : A ≃ₐ[F] B, ∀ a : A, φ a = X.val * φ₁ a * Y.val) ∨
       (∃ φ₂ : A ≃ₐ[F] Bᵐᵒᵖ, ∀ a : A, φ a = X.val * (φ₂ a).unop * Y.val)) := by
  obtain ⟨_, hrank⟩ := corollary3_bijective_of_surjective_normalizedDetPreserving hA hB φ hφ hsurj
  obtain ⟨X, Y, hcase⟩ := corollary1_surjective_normalizedRankPreserving hA hB φ hrank hsurj
  have hXY_eq : X.val * Y.val = φ 1 := by
    rcases hcase with ⟨φ₁, hφ₁⟩ | ⟨φ₂, hφ₂⟩
    · have h := hφ₁ 1
      rw [map_one φ₁, mul_one] at h
      exact h.symm
    · have h := hφ₂ 1
      rw [map_one φ₂, MulOpposite.unop_one, mul_one] at h
      exact h.symm
  have hdet_XY : Algebra.normalizedDet F hB (X.val * Y.val) = 1 := by
    rw [hXY_eq, hφ 1, Algebra.normalizedDet_one hA]
  exact ⟨X, Y, hdet_XY, hcase⟩

/-- **Non-vacuity witness for Theorem 2**: On the infinite tensor product
`A = ⨂_{k ∈ ℕ} M₂(ℂ)` (which is infinite-dimensional, `¬ FiniteDimensional ℂ A`, and a unital
locally matrix `ℂ`-algebra), the identity map `LinearMap.id : A →ₗ[ℂ] A` is a surjective linear
map preserving the normalized determinant. -/
theorem theorem2_infiniteDim_witness :
    let A := InfiniteTensorAlgebra ℂ (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) ℂ)
    ∃ (hA : Algebra.IsLocallyMatrix ℂ A) (φ : A →ₗ[ℂ] A),
      ¬ FiniteDimensional ℂ A ∧
      PreservesNormalizedDet hA hA φ ∧ Function.Surjective φ := by
  let A := InfiniteTensorAlgebra ℂ (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) ℂ)
  let hA : Algebra.IsLocallyMatrix ℂ A :=
    example1_infiniteTensorProduct_isLocallyMatrix ℂ (fun _ : ℕ ↦ ⟨2, by decide⟩)
  have hnot_fin : ¬ FiniteDimensional ℂ A := by
    intro hfin
    let n : ℕ → ℕ+ := fun _ ↦ ⟨2, by decide⟩
    let _ : Module.Finite ℂ
        (InfiniteTensorAlgebra ℂ (fun i ↦ Matrix (Fin (n i)) (Fin (n i)) ℂ)) := hfin
    let m : ℕ := Module.finrank ℂ A + 1
    obtain ⟨B, ⟨e⟩⟩ :=
      InfiniteTensorAlgebra.exists_matrixSubalgebra_prod_finset ℂ n (Finset.range m)
    have hB_eq : Module.finrank ℂ B = 2 ^ m * 2 ^ m := by
      rw [LinearEquiv.finrank_eq e.toLinearEquiv, Module.finrank_matrix,
        Fintype.card_fin, Module.finrank_self, mul_one]
      simp [n]
    have hB_le : Module.finrank ℂ B ≤ Module.finrank ℂ A :=
      Submodule.finrank_le B.toSubmodule
    have hlt : Module.finrank ℂ A < Module.finrank ℂ A := by
      calc Module.finrank ℂ A
          < m := Nat.lt_succ_self _
        _ < 2 ^ m := Nat.lt_two_pow_self
        _ ≤ 2 ^ m * 2 ^ m := Nat.le_mul_self _
        _ = Module.finrank ℂ B := hB_eq.symm
        _ ≤ Module.finrank ℂ A := hB_le
    exact Nat.lt_irrefl _ hlt
  exact ⟨hA, LinearMap.id, hnot_fin, fun _ ↦ rfl, Function.surjective_id⟩

end Theorem2

end

end Papers.arxiv_2601_06950
