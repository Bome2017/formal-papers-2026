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

public import PaperLib.RingTheory.MatrixRing.JordanMatrix.CentralSplitting
public import PaperLib.RingTheory.MatrixRing.JordanMatrix.IdempotentMap
public import PaperLib.RingTheory.SimpleRing.GlimmClassification
public import PaperLib.RingTheory.SimpleRing.LocallyMatrix
public import PaperLib.RingTheory.SimpleRing.LocallyMatrixInvariants
public import Papers.arxiv_2601_06950.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Section 2: Normalized Rank-Preserving Mappings of Locally Matrix Algebras

This module formalizes Section 2 of Bezushchak, *Normalized Rank- and Determinant-Preserving
Mappings of Locally Matrix Algebras*:

- `Papers.arxiv_2601_06950.lemma1_matrix_rankPreserving_isJordanHom` and
  `Papers.arxiv_2601_06950.lemma1_erratum_counterexample` (Lemma 1): a unital linear
  mapping `Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin m) (Fin m) F` (`0 < n`, `0 < m`,
  `char F ≠ 2`) preserving normalized rank is a Jordan homomorphism, together with a
  characteristic-`2` counterexample over `ZMod 2`.
- `Papers.arxiv_2601_06950.theorem1_normalizedRankPreserving` (Theorem 1): every linear
  mapping `φ : A →ₗ[F] B` between unital locally matrix algebras over a field `F` of
  characteristic `≠ 2` that preserves normalized rank splits as
  `φ a = X * (φ₁ a + φ₂ a) * Y` for units `X, Y : Bˣ`, orthogonal idempotents `e₁ + e₂ = 1`,
  a unital homomorphism `φ₁ : A →ₐ[F] e₁ B e₁`, and a unital antihomomorphism
  `φ₂ : A →ₐ[F] (e₂ B e₂)ᵐᵒᵖ`.
- `Papers.arxiv_2601_06950.remark_unital_hom_or_antihom_preserves_normalizedRank` (Remark):
  every unital `F`-algebra homomorphism or antihomomorphism between unital locally matrix
  algebras preserves normalized rank.
- `Papers.arxiv_2601_06950.corollary1_surjective_normalizedRankPreserving` (Corollary 1): if
  `φ : A →ₗ[F] B` in Theorem 1 is surjective, then `φ a = X * ψ a * Y` for units `X, Y : Bˣ`
  and an `F`-algebra isomorphism `ψ : A ≃ₐ[F] B` or anti-isomorphism `ψ : A ≃ₐ[F] Bᵐᵒᵖ`.

Corollary 2 is formalized in `Papers.arxiv_2601_06950.SelfMaps`. All results are proved under
standard Lean axioms.
-/

namespace Papers.arxiv_2601_06950

open PaperLib

public section

/-! ### Private Algebraic Helpers -/

private theorem matrix_eq_sum_smul_single {F : Type*} [Semiring F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : F) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_and]
  simp

private theorem isJordanRingHom_of_isJordanHom {F A B : Type*} [Field F] [NeZero (2 : F)]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    {ψ : A →ₗ[F] B} (hψ : IsJordanHom ψ) (h1 : ψ 1 = 1) :
    IsJordanRingHom ψ := by
  refine IsJordanRingHom.of_isCancelAdd h1 (fun x y ↦ map_add ψ x y) fun a b ↦ ?_
  have hanti : ∀ x y : A, ψ (x * y) + ψ (y * x) = ψ x * ψ y + ψ y * ψ x := fun x y ↦
    (map_add ψ (x * y) (y * x)).symm.trans (hψ.map_add_mul_symm x y)
  have h2_id : (2 : ℕ) • (a * b * a) =
      ((a * b + b * a) * a + a * (a * b + b * a)) - (a ^ 2 * b + b * a ^ 2) := by
    simp only [sq, two_nsmul]
    noncomm_ring
  have h2_map : (2 : ℕ) • ψ (a * b * a) = (2 : ℕ) • (ψ a * ψ b * ψ a) := by
    rw [← map_nsmul, h2_id, map_sub,
      map_add ψ ((a * b + b * a) * a) (a * (a * b + b * a)),
      map_add ψ (a ^ 2 * b) (b * a ^ 2),
      hanti (a * b + b * a) a, hanti (a ^ 2) b, hψ.map_add_mul_symm a b, hψ a]
    simp only [sq, two_nsmul]
    noncomm_ring
  have h2_F : (2 : F) • ψ (a * b * a) = (2 : F) • (ψ a * ψ b * ψ a) := by
    rw [← Nat.cast_ofNat (n := 2) (R := F), Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact h2_map
  exact smul_right_injective B (NeZero.ne (2 : F)) h2_F

private theorem twoSided_eq_zero_of_mul_mul_eq_zero {B : Type*} [Ring B] (hB : IsSimpleRing B)
    {e₁ e₂ : B} (_hsum : e₁ + e₂ = 1) (hmul : ∀ b : B, e₁ * b * e₂ = 0) :
    e₁ = 0 ∨ e₂ = 0 := by
  let I : Ideal B :=
    { carrier := {x : B | ∀ y : B, x * y * e₂ = 0}
      zero_mem' := fun y ↦ by simp
      add_mem' := fun hx hy z ↦ by rw [add_mul, add_mul, hx z, hy z, add_zero]
      smul_mem' := fun c {x} hx y ↦ by
        change (c * x) * y * e₂ = 0
        rw [mul_assoc c x, mul_assoc c (x * y), hx y, mul_zero] }
  have hI_two : I.IsTwoSided :=
    ⟨fun {x b} hx y ↦ by
      rw [mul_assoc x b y]
      exact hx (b * y)⟩
  rw [isSimpleRing_iff_isTwoSided_imp] at hB
  rcases hB.2 I hI_two with hbot | htop
  · left
    have he₁I : e₁ ∈ I := hmul
    rw [hbot] at he₁I
    exact he₁I
  · right
    have h1I : (1 : B) ∈ I := by rw [htop]; trivial
    simpa using h1I 1

/-! ### 1. Lemma 1: Normalized Rank-Preserving Matrix Maps are Jordan Homomorphisms -/

section Lemma1

/-- **Lemma 1**: Over a field `F` of characteristic `≠ 2`, every unital
`F`-linear map `φ : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin m) (Fin m) F` (`0 < n`, `0 < m`)
preserving normalized rank (`((φ a).rank : ℚ) / m = (a.rank : ℚ) / n`) is a Jordan
homomorphism. -/
theorem lemma1_matrix_rankPreserving_isJordanHom {F : Type*} [Field F] [NeZero (2 : F)]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (φ : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin m) (Fin m) F)
    (h1 : φ 1 = 1)
    (hrank : ∀ a : Matrix (Fin n) (Fin n) F,
      ((φ a).rank : ℚ) / (m : ℚ) = (a.rank : ℚ) / (n : ℚ)) :
    IsJordanHom φ := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrank_nat : ∀ a : Matrix (Fin n) (Fin n) F,
      (φ a).rank * Fintype.card (Fin n) = a.rank * Fintype.card (Fin m) := by
    intro a
    have hq := hrank a
    rw [div_eq_div_iff hm0 hn0] at hq
    simp only [Fintype.card_fin]
    exact_mod_cast hq
  have hj := Matrix.isJordanRingHom_of_normalizedRank_preserving φ h1 hrank_nat
  exact fun a ↦ hj.map_sq a

private def charTwoCounterMap :
    Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) where
  toFun A := Matrix.of
    ![![A 0 0, 0, A 1 0, 0],
      ![0, A 0 0, A 1 0, A 0 1],
      ![0, A 0 1, A 1 1, A 0 1],
      ![A 1 0, A 1 0, 0, A 1 1]]
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' r A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **Counterexample for Lemma 1 without `char F ≠ 2`**: Over `ZMod 2`, there exists a unital
`ZMod 2`-linear map `φ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2)`
preserving normalized rank (`((φ a).rank : ℚ) / 4 = (a.rank : ℚ) / 2` for all `a`) that is not a
Jordan homomorphism. -/
theorem lemma1_erratum_counterexample :
    ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2),
      φ 1 = 1 ∧
      (∀ a : Matrix (Fin 2) (Fin 2) (ZMod 2),
        ((φ a).rank : ℚ) / (4 : ℚ) = (a.rank : ℚ) / (2 : ℚ)) ∧
      ¬ IsJordanHom φ := by
  refine ⟨charTwoCounterMap, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro a
    have hcard :
        Fintype.card (LinearMap.range (charTwoCounterMap a).mulVecLin) =
          Fintype.card (LinearMap.range a.mulVecLin) ^ 2 := by
      revert a
      decide
    rw [Module.card_eq_pow_finrank
          (K := ZMod 2) (V := LinearMap.range (charTwoCounterMap a).mulVecLin),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range a.mulVecLin),
      ZMod.card 2, ← pow_mul] at hcard
    have hrank : (charTwoCounterMap a).rank = 2 * a.rank := by
      rw [mul_comm] at hcard
      exact Nat.pow_right_injective (by decide : 1 < 2) hcard
    rw [hrank]
    push_cast
    ring
  · intro hJ
    have hsq := hJ (Matrix.single 0 1 1)
    have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ M 2 3) hsq
    revert h23
    decide

end Lemma1

/-! ### 2. Theorem 1: Structure of Normalized Rank-Preserving Linear Mappings -/

section Theorem1

private theorem isJordanHom_of_preservesNormalizedRank_unital {F A B : Type*} [Field F]
    [NeZero (2 : F)] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (hA : Algebra.IsLocallyMatrix F A) (hB : Algebra.IsLocallyMatrix F B)
    (ψ₀ : A →ₗ[F] B) (hψ₀_one : ψ₀ 1 = 1) (hψ₀_rank : PreservesNormalizedRank hA hB ψ₀) :
    IsJordanHom ψ₀ := by
  classical
  intro a
  obtain ⟨n, hn, A', haA', ⟨eA⟩⟩ := hA {a, a ^ 2}
  have ha_mem : a ∈ A' := haA' (by simp)
  have ha2_mem : a ^ 2 ∈ A' := haA' (by simp)
  let SA : Finset B := Finset.univ.image fun p : Fin n × Fin n ↦
    ψ₀ (eA.symm (Matrix.single p.1 p.2 1) : A)
  obtain ⟨m, hm, B', hSB', ⟨eB⟩⟩ := hB SA
  have hψ_mem : ∀ x : A, x ∈ A' → ψ₀ x ∈ B' := by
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
  let ψ_mat : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin m) (Fin m) F :=
    { toFun := fun M ↦ eB ⟨ψ₀ (eA.symm M : A), hψ_mem _ (eA.symm M).2⟩
      map_add' := fun M₁ M₂ ↦ by
        have harg : (⟨ψ₀ (eA.symm (M₁ + M₂) : A), hψ_mem _ (eA.symm (M₁ + M₂)).2⟩ : B') =
            ⟨ψ₀ (eA.symm M₁ : A), hψ_mem _ (eA.symm M₁).2⟩ +
            ⟨ψ₀ (eA.symm M₂ : A), hψ_mem _ (eA.symm M₂).2⟩ := by
          apply Subtype.ext
          change ψ₀ (eA.symm (M₁ + M₂) : A) = ψ₀ (eA.symm M₁ : A) + ψ₀ (eA.symm M₂ : A)
          rw [map_add, Subalgebra.coe_add, map_add]
        rw [harg, map_add]
      map_smul' := fun r M ↦ by
        have harg : (⟨ψ₀ (eA.symm (r • M) : A), hψ_mem _ (eA.symm (r • M)).2⟩ : B') =
            r • ⟨ψ₀ (eA.symm M : A), hψ_mem _ (eA.symm M).2⟩ := by
          apply Subtype.ext
          change ψ₀ (eA.symm (r • M) : A) = r • ψ₀ (eA.symm M : A)
          rw [map_smul, Subalgebra.coe_smul, map_smul]
        rw [harg, map_smul, RingHom.id_apply] }
  have hψ_mat_one : ψ_mat 1 = 1 := by
    have harg : (⟨ψ₀ (eA.symm 1 : A), hψ_mem _ (eA.symm 1).2⟩ : B') = 1 := by
      apply Subtype.ext
      change ψ₀ (eA.symm 1 : A) = 1
      rw [map_one, OneMemClass.coe_one, hψ₀_one]
    change eB ⟨ψ₀ (eA.symm 1 : A), hψ_mem _ (eA.symm 1).2⟩ = 1
    rw [harg, map_one]
  have hψ_mat_rank : ∀ M : Matrix (Fin n) (Fin n) F,
      ((ψ_mat M).rank : ℚ) / (m : ℚ) = (M.rank : ℚ) / (n : ℚ) := by
    intro M
    have hB_rank := Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hB hm B' eB
      (hψ_mem (eA.symm M : A) (eA.symm M).2)
    have hA_rank := Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hA hn A' eA
      (eA.symm M).2
    have hM_id : eA ⟨(eA.symm M : A), (eA.symm M).2⟩ = M := by
      have hsub : (⟨(eA.symm M : A), (eA.symm M).2⟩ : A') = eA.symm M := Subtype.ext rfl
      rw [hsub, eA.apply_symm_apply]
    rw [hM_id] at hA_rank
    change ((eB ⟨ψ₀ (eA.symm M : A), hψ_mem _ (eA.symm M).2⟩).rank : ℚ) / (m : ℚ) =
      (M.rank : ℚ) / (n : ℚ)
    rw [← hB_rank, hψ₀_rank (eA.symm M : A), hA_rank]
  have hψ_mat_jordan := lemma1_matrix_rankPreserving_isJordanHom hn hm ψ_mat hψ_mat_one hψ_mat_rank
  let Ma : Matrix (Fin n) (Fin n) F := eA ⟨a, ha_mem⟩
  have hMa_val : (eA.symm Ma : A) = a := congrArg Subtype.val (eA.symm_apply_apply ⟨a, ha_mem⟩)
  have hMa2_val : (eA.symm (Ma ^ 2) : A) = a ^ 2 := by
    rw [map_pow, Subalgebra.coe_pow, hMa_val]
  have hsubMa : (⟨ψ₀ (eA.symm Ma : A), hψ_mem _ (eA.symm Ma).2⟩ : B') =
      ⟨ψ₀ a, hψ_mem a ha_mem⟩ := Subtype.ext (congrArg ψ₀ hMa_val)
  have hsubMa2 : (⟨ψ₀ (eA.symm (Ma ^ 2) : A), hψ_mem _ (eA.symm (Ma ^ 2)).2⟩ : B') =
      ⟨ψ₀ (a ^ 2), hψ_mem (a ^ 2) ha2_mem⟩ := Subtype.ext (congrArg ψ₀ hMa2_val)
  have hsq := congrArg (fun M ↦ (eB.symm M : B)) (hψ_mat_jordan Ma)
  have hlhs : (eB.symm (ψ_mat (Ma ^ 2)) : B) = ψ₀ (a ^ 2) := by
    change (eB.symm (eB ⟨ψ₀ (eA.symm (Ma ^ 2) : A), hψ_mem _ (eA.symm (Ma ^ 2)).2⟩) : B) =
      ψ₀ (a ^ 2)
    rw [hsubMa2, eB.symm_apply_apply]
  have hrhs : (eB.symm ((ψ_mat Ma) ^ 2) : B) = ψ₀ a ^ 2 := by
    rw [map_pow, Subalgebra.coe_pow]
    change (eB.symm (eB ⟨ψ₀ (eA.symm Ma : A), hψ_mem _ (eA.symm Ma).2⟩) : B) ^ 2 = ψ₀ a ^ 2
    rw [hsubMa, eB.symm_apply_apply]
  rw [hlhs, hrhs] at hsq
  exact hsq

/-- **Theorem 1**: Let `A` and `B` be unital locally matrix algebras over a field
`F` of characteristic `≠ 2`, and let `φ : A →ₗ[F] B` preserve the normalized rank. Then there
exist orthogonal idempotents `e₁, e₂ : B` with `e₁ + e₂ = 1`, a unital `F`-algebra homomorphism
`φ₁ : A →ₐ[F] he₁.Corner`, a unital `F`-algebra antihomomorphism `φ₂ : A →ₐ[F] (he₂.Corner)ᵐᵒᵖ`,
and units `X, Y : Bˣ` such that
`φ a = X.val * ((φ₁ a).1 + (φ₂ a).unop.1) * Y.val` for all `a : A`. -/
theorem theorem1_normalizedRankPreserving {F A B : Type*} [Field F] [NeZero (2 : F)]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (hA : Algebra.IsLocallyMatrix F A) (hB : Algebra.IsLocallyMatrix F B)
    (φ : A →ₗ[F] B) (hφ : PreservesNormalizedRank hA hB φ) :
    ∃ (e₁ e₂ : B) (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
      (φ₁ : A →ₐ[F] he₁.Corner) (φ₂ : A →ₐ[F] (he₂.Corner)ᵐᵒᵖ) (X Y : Bˣ),
      e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e₁ + e₂ = 1 ∧
      ∀ a : A, φ a = X.val * ((φ₁ a).1 + (φ₂ a).unop.1) * Y.val := by
  classical
  have h1_rank : Algebra.normalizedRank F hB (φ 1) = 1 :=
    (hφ 1).trans (Algebra.normalizedRank_one hA)
  obtain ⟨X, hX⟩ := (Algebra.normalizedRank_eq_one_iff_isUnit hB).mp h1_rank
  let ψ₀ : A →ₗ[F] B :=
    { toFun := fun a ↦ (↑X⁻¹ : B) * φ a
      map_add' := fun a b ↦ by rw [map_add, mul_add]
      map_smul' := fun r a ↦ by simp }
  have hψ₀_one : ψ₀ 1 = 1 := by
    change (↑X⁻¹ : B) * φ 1 = 1
    rw [← hX, Units.inv_mul]
  have hψ₀_rank : PreservesNormalizedRank hA hB ψ₀ := fun a ↦ by
    change Algebra.normalizedRank F hB ((↑X⁻¹ : B) * φ a) = Algebra.normalizedRank F hA a
    rw [Algebra.normalizedRank_mul_unit_left hB X⁻¹.isUnit, hφ a]
  have hψ₀_jordan : IsJordanHom ψ₀ :=
    isJordanHom_of_preservesNormalizedRank_unital hA hB ψ₀ hψ₀_one hψ₀_rank
  have hψ₀_ring : IsJordanRingHom ψ₀ := isJordanRingHom_of_isJordanHom hψ₀_jordan hψ₀_one
  have hφa_eq : ∀ a : A, φ a = (X : B) * ψ₀ a * (1 : Bˣ).val := fun a ↦ by
    change φ a = (X : B) * ((↑X⁻¹ : B) * φ a) * 1
    rw [← mul_assoc, Units.mul_inv, one_mul, mul_one]
  by_cases hcomm : ∀ x y : A, x * y = y * x
  · have ha_scalar : ∀ a : A, ∃ r : F, a = r • (1 : A) := by
      intro a
      obtain ⟨m, hm, B', haB', ⟨e'⟩⟩ := hA {a}
      have ha_mem : a ∈ B' := haB' (by simp)
      have hm_lt2 : m < 2 := by
        by_contra hge2
        push Not at hge2
        let i₀ : Fin m := ⟨0, hm⟩
        let i₁ : Fin m := ⟨1, hge2⟩
        have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
        let x : A := (e'.symm (Matrix.single i₀ i₁ 1) : A)
        let y : A := (e'.symm (Matrix.single i₁ i₀ 1) : A)
        have hxy : x * y ≠ y * x := by
          intro heq
          have hx_sub : (⟨x, (e'.symm (Matrix.single i₀ i₁ 1)).2⟩ : B') =
              e'.symm (Matrix.single i₀ i₁ 1) := Subtype.ext rfl
          have hy_sub : (⟨y, (e'.symm (Matrix.single i₁ i₀ 1)).2⟩ : B') =
              e'.symm (Matrix.single i₁ i₀ 1) := Subtype.ext rfl
          have hsub : e'.symm (Matrix.single i₀ i₁ 1) * e'.symm (Matrix.single i₁ i₀ 1) =
              e'.symm (Matrix.single i₁ i₀ 1) * e'.symm (Matrix.single i₀ i₁ 1) := by
            rw [← hx_sub, ← hy_sub]
            exact Subtype.ext heq
          have hmat := congrArg e' hsub
          simp only [map_mul, e'.apply_symm_apply] at hmat
          rw [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, mul_one]
            at hmat
          have h00 := congrFun (congrFun hmat i₀) i₀
          simp [Matrix.single_apply] at h00
          exact hi₀₁ h00.symm
        exact hxy (hcomm x y)
      have hm1 : m = 1 := by omega
      subst hm1
      let r : F := e' ⟨a, ha_mem⟩ 0 0
      refine ⟨r, ?_⟩
      have hmat_eq : e' ⟨a, ha_mem⟩ = r • (1 : Matrix (Fin 1) (Fin 1) F) := by
        ext i j; fin_cases i; fin_cases j; simp [r]
      have hsub_eq : (⟨a, ha_mem⟩ : B') = r • (1 : B') :=
        e'.injective (by rw [hmat_eq, map_smul, map_one])
      exact congrArg Subtype.val hsub_eq
    let he₁ : IsIdempotentElem (1 : B) := IsIdempotentElem.one
    let he₂ : IsIdempotentElem (0 : B) := IsIdempotentElem.zero
    let φ₁ : A →ₐ[F] he₁.Corner :=
      { toFun := fun a ↦ ⟨ψ₀ a, (Subsemigroup.mem_corner_iff he₁).mpr ⟨one_mul _, mul_one _⟩⟩
        map_one' := Subtype.ext hψ₀_one
        map_mul' := fun a b ↦ Subtype.ext (by
          obtain ⟨r, rfl⟩ := ha_scalar a
          obtain ⟨s, rfl⟩ := ha_scalar b
          change ψ₀ ((r • (1 : A)) * (s • (1 : A))) = ψ₀ (r • (1 : A)) * ψ₀ (s • (1 : A))
          simp [hψ₀_one])
        map_zero' := Subtype.ext (map_zero ψ₀)
        map_add' := fun a b ↦ Subtype.ext (map_add ψ₀ a b)
        commutes' := fun r ↦ Subtype.ext (by
          change ψ₀ (algebraMap F A r) = r • (1 : B)
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ₀_one]) }
    let φ₂ : A →ₐ[F] (he₂.Corner)ᵐᵒᵖ :=
      { toFun := fun _ ↦
          MulOpposite.op
            ⟨0, (Subsemigroup.mem_corner_iff he₂).mpr ⟨by simp, by simp⟩⟩
        map_one' := MulOpposite.unop_injective (Subtype.ext rfl)
        map_mul' := fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext (by simp))
        map_zero' := rfl
        map_add' := fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext (add_zero (0 : B)).symm)
        commutes' := fun r ↦ MulOpposite.unop_injective (Subtype.ext (by
          change (0 : B) = r • (0 : B)
          simp)) }
    refine ⟨1, 0, he₁, he₂, φ₁, φ₂, X, 1, mul_zero 1, zero_mul 1, add_zero 1, fun a ↦ ?_⟩
    rw [hφa_eq a]
    congr 1
    congr 1
    exact (add_zero (ψ₀ a)).symm
  · push Not at hcomm
    obtain ⟨x, y, hxy⟩ := hcomm
    obtain ⟨n, hn, B₀, hxyB₀, ⟨e₀⟩⟩ := hA {x, y}
    have hxB₀ : x ∈ B₀ := hxyB₀ (by simp)
    have hyB₀ : y ∈ B₀ := hxyB₀ (by simp)
    have hn2 : 2 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      by_contra hlt2
      push Not at hlt2
      have hn1 : n = 1 := by omega
      subst hn1
      have hmat_comm : e₀ ⟨x, hxB₀⟩ * e₀ ⟨y, hyB₀⟩ = e₀ ⟨y, hyB₀⟩ * e₀ ⟨x, hxB₀⟩ := by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
      rw [← map_mul, ← map_mul] at hmat_comm
      exact hxy (congrArg Subtype.val (e₀.injective hmat_comm))
    have h2B : ∀ z : B, (2 : ℕ) • z = 0 → z = 0 := fun z hz ↦ by
      have hz' : (2 : F) • z = 0 := by
        rw [← Nat.cast_ofNat (n := 2) (R := F), Nat.cast_smul_eq_nsmul]
        exact hz
      exact (smul_eq_zero.mp hz').resolve_left (NeZero.ne (2 : F))
    let E : Fin n → Fin n → A := fun i j ↦ (e₀.symm (Matrix.single i j 1) : A)
    have hE : Ring.IsMatrixUnits E :=
      Matrix.isMatrixUnits_single.map (B₀.val.toRingHom.comp e₀.symm.toRingHom)
    obtain ⟨e₁, e₂, he₁, he₂, h12, h21, hsum, hc1, hc2, hmul, hanti⟩ :=
      Ring.IsMatrixUnits.exists_central_splitting_of_isJordanRingHom hE hn2 h2B hψ₀_ring
    have hmem₁ : ∀ a : A, ψ₀ a * e₁ ∈ Subsemigroup.corner e₁ := fun a ↦
      (Subsemigroup.mem_corner_iff he₁).mpr
        ⟨by rw [← mul_assoc, hc1 a, mul_assoc, he₁.eq], by rw [mul_assoc, he₁.eq]⟩
    have hmem₂ : ∀ a : A, ψ₀ a * e₂ ∈ Subsemigroup.corner e₂ := fun a ↦
      (Subsemigroup.mem_corner_iff he₂).mpr
        ⟨by rw [← mul_assoc, hc2 a, mul_assoc, he₂.eq], by rw [mul_assoc, he₂.eq]⟩
    let φ₁ : A →ₐ[F] he₁.Corner :=
      { toFun := fun a ↦ ⟨ψ₀ a * e₁, hmem₁ a⟩
        map_one' := Subtype.ext (by change ψ₀ 1 * e₁ = e₁; rw [hψ₀_one, one_mul])
        map_mul' := fun a b ↦ Subtype.ext (hmul a b)
        map_zero' := Subtype.ext (by change ψ₀ 0 * e₁ = 0; rw [map_zero, zero_mul])
        map_add' := fun a b ↦ Subtype.ext (by
          change ψ₀ (a + b) * e₁ = ψ₀ a * e₁ + ψ₀ b * e₁; rw [map_add, add_mul])
        commutes' := fun r ↦ Subtype.ext (by
          change ψ₀ (algebraMap F A r) * e₁ = r • e₁
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ₀_one, smul_mul_assoc, one_mul]) }
    let φ₂ : A →ₐ[F] (he₂.Corner)ᵐᵒᵖ :=
      { toFun := fun a ↦ MulOpposite.op ⟨ψ₀ a * e₂, hmem₂ a⟩
        map_one' := MulOpposite.unop_injective (Subtype.ext (by
          change ψ₀ 1 * e₂ = e₂; rw [hψ₀_one, one_mul]))
        map_mul' := fun a b ↦ MulOpposite.unop_injective (Subtype.ext (hanti a b))
        map_zero' := MulOpposite.unop_injective (Subtype.ext (by
          change ψ₀ 0 * e₂ = 0; rw [map_zero, zero_mul]))
        map_add' := fun a b ↦ MulOpposite.unop_injective (Subtype.ext (by
          change ψ₀ (a + b) * e₂ = ψ₀ a * e₂ + ψ₀ b * e₂; rw [map_add, add_mul]))
        commutes' := fun r ↦ MulOpposite.unop_injective (Subtype.ext (by
          change ψ₀ (algebraMap F A r) * e₂ = r • e₂
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hψ₀_one, smul_mul_assoc, one_mul])) }
    refine ⟨e₁, e₂, he₁, he₂, φ₁, φ₂, X, 1, h12, h21, hsum, fun a ↦ ?_⟩
    rw [hφa_eq a]
    congr 1
    congr 1
    calc ψ₀ a = ψ₀ a * 1 := (mul_one _).symm
      _ = ψ₀ a * (e₁ + e₂) := by rw [← hsum]
      _ = ψ₀ a * e₁ + ψ₀ a * e₂ := mul_add _ _ _

end Theorem1

/-! ### 3. Remark and Corollary 1: Surjective Rank-Preserving Mappings -/

section Corollary1

/-- **Remark (Section 2)**: Every unital `F`-algebra homomorphism `A →ₐ[F] B` and every unital
`F`-algebra antihomomorphism `A →ₐ[F] Bᵐᵒᵖ` between unital locally matrix algebras preserves the
normalized rank. -/
theorem remark_unital_hom_or_antihom_preserves_normalizedRank {F A B : Type*} [Field F]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (hA : Algebra.IsLocallyMatrix F A) (hB : Algebra.IsLocallyMatrix F B) :
    (∀ ψ : A →ₐ[F] B, PreservesNormalizedRank hA hB ψ.toLinearMap) ∧
      (∀ ψ : A →ₐ[F] Bᵐᵒᵖ,
        PreservesNormalizedRank hA hB
          ({ toFun := fun a ↦ (ψ a).unop
             map_add' := fun a b ↦ by simp
             map_smul' := fun r a ↦ by simp } : A →ₗ[F] B)) :=
  ⟨fun ψ ↦ PreservesNormalizedRank.of_algHom hA hB ψ,
   fun ψ a ↦ Algebra.normalizedRank_antiAlgHom hA hB ψ a⟩

/-- **Corollary 1**: Under the hypotheses of `theorem1_normalizedRankPreserving`,
if `φ : A →ₗ[F] B` is surjective, then there exist units `X, Y : Bˣ` and either an `F`-algebra
isomorphism `ψ : A ≃ₐ[F] B` with `∀ a, φ a = X.val * ψ a * Y.val`, or an `F`-algebra
anti-isomorphism `ψ : A ≃ₐ[F] Bᵐᵒᵖ` with `∀ a, φ a = X.val * (ψ a).unop * Y.val`. -/
theorem corollary1_surjective_normalizedRankPreserving {F A B : Type*} [Field F] [NeZero (2 : F)]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (hA : Algebra.IsLocallyMatrix F A) (hB : Algebra.IsLocallyMatrix F B)
    (φ : A →ₗ[F] B) (hφ : PreservesNormalizedRank hA hB φ) (hsurj : Function.Surjective φ) :
    ∃ (X Y : Bˣ),
      (∃ ψ : A ≃ₐ[F] B, ∀ a : A, φ a = X.val * ψ a * Y.val) ∨
      (∃ ψ : A ≃ₐ[F] Bᵐᵒᵖ, ∀ a : A, φ a = X.val * (ψ a).unop * Y.val) := by
  obtain ⟨e₁, e₂, he₁, he₂, φ₁, φ₂, X, Y, h12, _, hsum, hdecomp⟩ :=
    theorem1_normalizedRankPreserving hA hB φ hφ
  have hB_surj : ∀ b : B, ∃ a : A, b = (φ₁ a).1 + (φ₂ a).unop.1 := by
    intro b
    obtain ⟨a, ha⟩ := hsurj ((X : B) * b * (Y : B))
    refine ⟨a, ?_⟩
    have heq : (X : B) * b * (Y : B) = (X : B) * ((φ₁ a).1 + (φ₂ a).unop.1) * (Y : B) :=
      ha.symm.trans (hdecomp a)
    have hleft := congrArg (fun z : B ↦ (↑X⁻¹ : B) * (z * (↑Y⁻¹ : B))) heq
    simp only [Units.inv_mul_cancel_left, Units.mul_inv_cancel_right] at hleft
    exact hleft
  have hmul_zero : ∀ b : B, e₁ * b * e₂ = 0 := by
    intro b
    obtain ⟨a, rfl⟩ := hB_surj b
    rw [mul_add, add_mul]
    have h1 : e₁ * (φ₁ a).1 * e₂ = 0 := by
      rw [mul_assoc, ← he₁.corner_val_mul (φ₁ a), mul_assoc, h12, mul_zero, mul_zero]
    have h2 : e₁ * (φ₂ a).unop.1 * e₂ = 0 := by
      rw [← he₂.mul_corner_val (φ₂ a).unop, ← mul_assoc, h12, zero_mul, zero_mul]
    rw [h1, h2, add_zero]
  let _ : IsSimpleRing A := hA.isSimpleRing
  let _ : IsSimpleRing B := hB.isSimpleRing
  refine ⟨X, Y, ?_⟩
  rcases twoSided_eq_zero_of_mul_mul_eq_zero hB.isSimpleRing hsum hmul_zero with he1_0 | he2_0
  · right
    have he2_1 : e₂ = 1 := by simpa [he1_0] using hsum
    have hφ₁_0 : ∀ a : A, (φ₁ a).1 = 0 := fun a ↦
      ((he₁.mul_corner_val (φ₁ a)).symm.trans (congrArg (· * (φ₁ a).1) he1_0)).trans (zero_mul _)
    let ψ₀ : A →ₐ[F] Bᵐᵒᵖ :=
      { toFun := fun a ↦ MulOpposite.op (φ₂ a).unop.1
        map_one' := by simp [he2_1]
        map_mul' := fun a₁ a₂ ↦ by simp [map_mul]
        map_zero' := by simp
        map_add' := fun a₁ a₂ ↦ by simp
        commutes' := fun r ↦ by
          simp [he2_1, Algebra.algebraMap_eq_smul_one] }
    have hψ₀_surj : Function.Surjective ψ₀ := by
      intro y
      obtain ⟨a, ha⟩ := hB_surj y.unop
      refine ⟨a, MulOpposite.unop_injective ?_⟩
      change (φ₂ a).unop.1 = y.unop
      rw [ha, hφ₁_0 a, zero_add]
    let ψ : A ≃ₐ[F] Bᵐᵒᵖ := AlgEquiv.ofBijective ψ₀ ⟨RingHom.injective ψ₀.toRingHom, hψ₀_surj⟩
    refine ⟨ψ, fun a ↦ ?_⟩
    rw [hdecomp a, hφ₁_0 a, zero_add]
    rfl
  · left
    have he1_1 : e₁ = 1 := by simpa [he2_0] using hsum
    have hφ₂_0 : ∀ a : A, (φ₂ a).unop.1 = 0 := fun a ↦
      ((he₂.mul_corner_val (φ₂ a).unop).symm.trans
        (congrArg (· * (φ₂ a).unop.1) he2_0)).trans (zero_mul _)
    let ψ₀ : A →ₐ[F] B :=
      { toFun := fun a ↦ (φ₁ a).1
        map_one' := by simp [he1_1]
        map_mul' := fun a₁ a₂ ↦ by simp
        map_zero' := by simp
        map_add' := fun a₁ a₂ ↦ by simp
        commutes' := fun r ↦ by
          simp [he1_1, Algebra.algebraMap_eq_smul_one] }
    have hψ₀_surj : Function.Surjective ψ₀ := by
      intro b
      obtain ⟨a, ha⟩ := hB_surj b
      refine ⟨a, ?_⟩
      change (φ₁ a).1 = b
      rw [ha, hφ₂_0 a, add_zero]
    let ψ : A ≃ₐ[F] B := AlgEquiv.ofBijective ψ₀ ⟨RingHom.injective ψ₀.toRingHom, hψ₀_surj⟩
    refine ⟨ψ, fun a ↦ ?_⟩
    rw [hdecomp a, hφ₂_0 a, add_zero]
    rfl

end Corollary1

end

end Papers.arxiv_2601_06950
