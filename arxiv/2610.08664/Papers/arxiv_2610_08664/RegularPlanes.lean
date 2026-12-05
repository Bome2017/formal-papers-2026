module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.WarningTheorem
public import PaperLib.InformationTheory.Coding.EuclideanHull
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth Affine Conics, Dehulling, Self-Orthogonal Variety, and Plane-Finding Algorithms

Formalizes §2.1 (`prop:conic`), §2.2 (`Dual`, `Hull`, `Dehull`, `Genus`), §3.1.2
(`prop:so-variety`, `def:code:variety`, `lem:code:variety:nsols`), §3.2 (`def:hollow:plane`,
`lem:hollow:plane`, `prop:plane:hyper`), and §3.3.2 (`FindPlane`, `FindPlaneH`) of
`arXiv:2610.08664v1` under standard Lean axioms.

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`), `lincodes.py`,
  `hollow.py`: `prop_conic`, `algoDual`, `algoHull`, `algoDehull`, `algoGenus`, `soFormPoly`,
  `soVariety`, `prop_so_variety`, `lem_code_variety_nsols`, `IsRegularPlane`, `IsHyperbolicPlane`,
  `lem_hollow_plane`, `prop_plane_hyper`, `findPlane`, `lem_algo_findplane`, `findPlaneH`,
  `lem_algo_findplane_hyper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix
open TauCeti (LinearCode)

private lemma two_ne_zero_of_inv (R : Type*) [Semiring R] [Nontrivial R]
    [Invertible (2 : R)] : (2 : R) ≠ 0 :=
  fun h0 ↦ (one_ne_zero : (1 : R) ≠ 0) (by simpa [h0] using mul_invOf_self (2 : R))

private lemma four_ne_zero_of_inv (K : Type*) [Field K] [Invertible (2 : K)] : (4 : K) ≠ 0 := by
  have h2 := two_ne_zero_of_inv K
  rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2

private lemma linearIndependent_row_of_generatedBy_eq {K ι : Type*} [Field K]
    {k : ℕ} {A B : Matrix (Fin k) ι K} (hli : LinearIndependent K A.row)
    (hgen : B.generatedBy = A.generatedBy) : LinearIndependent K B.row := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin k) = Module.finrank K (Submodule.span K (Set.range B.row))
  rw [← B.generatedBy_eq_span_rows, hgen, A.generatedBy_eq_span_rows, finrank_span_eq_card hli]

private lemma linearIndependent_fromRows_of_disjoint {K ι ρ σ : Type*} [Field K]
    [Fintype ρ] [Fintype σ] {T : Matrix ρ ι K} {H : Matrix σ ι K}
    (hT : LinearIndependent K T.row) (hH : LinearIndependent K H.row)
    (hdisj : Disjoint T.generatedBy H.generatedBy) :
    LinearIndependent K (Matrix.fromRows T H).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsplit : ∑ x : ρ ⊕ σ, c x • (Matrix.fromRows T H).row x =
      (∑ r : ρ, c (Sum.inl r) • T.row r) + ∑ s : σ, c (Sum.inr s) • H.row s :=
    Fintype.sum_sum_type _
  have heq := eq_neg_of_add_eq_zero_left (hsplit ▸ hc)
  have hmemT : (∑ r : ρ, c (Sum.inl r) • T.row r) ∈ T.generatedBy :=
    T.generatedBy_eq_span_rows ▸
      Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hmemH : (∑ r : ρ, c (Sum.inl r) • T.row r) ∈ H.generatedBy :=
    heq ▸ neg_mem (H.generatedBy_eq_span_rows ▸
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
  have hzero := (Submodule.mem_bot K).mp (hdisj.le_bot ⟨hmemT, hmemH⟩)
  have hcT := Fintype.linearIndependent_iff.mp hT (fun r ↦ c (Sum.inl r)) hzero
  have hcH := Fintype.linearIndependent_iff.mp hH (fun s ↦ c (Sum.inr s))
    (by simpa [hzero] using heq.symm)
  rintro (r | s) <;> [exact hcT r; exact hcH s]

/-! ### 1. Smooth Affine Conic Point Counting (`prop:conic`) -/

section ConicCounting

/-- Exact four-regime point-counting formula for a smooth affine conic (`prop:conic`). -/
theorem prop_conic {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (a b c d e f : K) (hD : FiniteField.conicDiscr a b c ≠ 0) :
    Nat.card {p : K × K // FiniteField.conicEval a b c d e f p = 0} =
      if FiniteField.conicShiftedConst a b c d e f = 0 then
        if quadraticChar K (FiniteField.conicDiscr a b c) = 1 then 2 * Nat.card K - 1 else 1
      else
        if quadraticChar K (FiniteField.conicDiscr a b c) = 1 then
          Nat.card K - 1
        else Nat.card K + 1 :=
  FiniteField.natCard_conic_eq a b c d e f hD

theorem prop_conic_cases {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (a b c d e f : K) :
    (FiniteField.conicShiftedConst a b c d e f = 0 →
      quadraticChar K (FiniteField.conicDiscr a b c) = -1 →
      Nat.card {p : K × K // FiniteField.conicEval a b c d e f p = 0} = 1) ∧
    (FiniteField.conicShiftedConst a b c d e f ≠ 0 →
      quadraticChar K (FiniteField.conicDiscr a b c) = 1 →
      Nat.card {p : K × K // FiniteField.conicEval a b c d e f p = 0} = Nat.card K - 1) ∧
    (FiniteField.conicShiftedConst a b c d e f ≠ 0 →
      quadraticChar K (FiniteField.conicDiscr a b c) = -1 →
      Nat.card {p : K × K // FiniteField.conicEval a b c d e f p = 0} = Nat.card K + 1) ∧
    (FiniteField.conicShiftedConst a b c d e f = 0 →
      quadraticChar K (FiniteField.conicDiscr a b c) = 1 →
      Nat.card {p : K × K // FiniteField.conicEval a b c d e f p = 0} =
        2 * Nat.card K - 1) :=
  ⟨fun hf hχ ↦ FiniteField.natCard_conic_eq_one hf hχ,
   fun hf hχ ↦ FiniteField.natCard_conic_eq_sub_one hf hχ,
   fun hf hχ ↦ FiniteField.natCard_conic_eq_add_one hf hχ,
   fun hf hχ ↦ FiniteField.natCard_conic_eq_two_mul_sub_one hf hχ⟩

theorem conic_nonempty_of_discr_ne_zero {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    (a b c d e f : K) (hD : FiniteField.conicDiscr a b c ≠ 0) :
    Nonempty {p : K × K // FiniteField.conicEval a b c d e f p = 0} :=
  FiniteField.conic_nonempty a b c d e f hD

theorem natCard_conic_le_two_mul_sub_one {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    (a b c d e f : K) (hD : FiniteField.conicDiscr a b c ≠ 0) :
    Nat.card {p : K × K // FiniteField.conicEval a b c d e f p = 0} ≤ 2 * Nat.card K - 1 := by
  cases nonempty_fintype K; classical
  have h3 := FiniteField.three_le_natCard (K := K)
  rw [prop_conic a b c d e f hD]; split_ifs <;> omega

end ConicCounting

/-! ### 2. Code Algorithms (`Dual`, `Hull`, `Dehull`, `Genus`) -/

section CodeAlgorithms

private lemma generatedBy_zero_rows {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin 0) (Fin n) K) : A.generatedBy = ⊥ := by
  rw [Matrix.generatedBy_eq_span_rows, Set.range_eq_empty_iff.mpr inferInstance,
    Submodule.span_empty]

private theorem finrank_checkedBy_eq_card_sub_finrank {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    Module.finrank K A.checkedBy = n - Module.finrank K A.generatedBy := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy]
  have hsum := Submodule.finrank_add_finrank_euclideanDual A.generatedBy
  rw [Fintype.card_fin] at hsum; omega

private theorem finrank_checkedBy_zero_eq {K : Type*} [Field K] {k n : ℕ} (hk : k = 0)
    (A : Matrix (Fin k) (Fin n) K) : n - Module.finrank K A.generatedBy = n := by
  subst hk; rw [generatedBy_zero_rows A, finrank_bot, Nat.sub_zero]

/-- Deterministic dual-code algorithm `Dual(A)` (`fig:algo:dual`, `lincodes.py`). -/
def algoDual {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    Matrix (Fin (n - Module.finrank K A.generatedBy)) (Fin n) K :=
  if hk : k = 0 then
    (1 : Matrix (Fin n) (Fin n) K).submatrix (Fin.cast (finrank_checkedBy_zero_eq hk A)) id
  else
    let b := Module.finBasisOfFinrankEq K A.checkedBy (finrank_checkedBy_eq_card_sub_finrank A)
    Matrix.of fun r ↦ (b r : Fin n → K)

@[simp] theorem algoDual_zero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin 0) (Fin n) K)
    (i : Fin (n - Module.finrank K A.generatedBy)) (j : Fin n) :
    algoDual A i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  rw [algoDual.eq_def, dite_eq_left_of_eq_true (eq_true rfl)]
  simp [Matrix.one_apply, Fin.ext_iff]

@[simp] theorem algoDual_generatedBy {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : (algoDual A).generatedBy = A.generatedBy.euclideanDual := by
  rw [algoDual.eq_def]; split_ifs with hk
  · subst hk
    have hsurj : Function.Surjective (Fin.cast (finrank_checkedBy_zero_eq rfl A)) :=
      (Fin.castOrderIso (finrank_checkedBy_zero_eq rfl A)).surjective
    rw [Matrix.generatedBy_submatrix_rows_eq_of_surjective _ _ hsurj]
    ext x; rw [Matrix.mem_generatedBy_iff, Submodule.mem_euclideanDual]
    exact ⟨fun _ y hy ↦ by rw [generatedBy_zero_rows A, Submodule.mem_bot] at hy; rw [hy,
      zero_dotProduct], fun _ ↦ ⟨x, Matrix.vecMul_one x⟩⟩
  · rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy]
    exact (TauCeti.LinearCode.isGeneratorMatrix_def A.checkedBy _).mp
      (TauCeti.LinearCode.isGeneratorMatrix_of_basis
        (Module.finBasisOfFinrankEq K A.checkedBy (finrank_checkedBy_eq_card_sub_finrank A)))

theorem linearIndependent_algoDual_row {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : LinearIndependent K (algoDual A).row := by
  rw [algoDual.eq_def]; split_ifs with hk
  · have h1 : LinearIndependent K (1 : Matrix (Fin n) (Fin n) K).row := by
      rw [Fintype.linearIndependent_iff]
      exact fun c hc j ↦ by simpa [Matrix.row_apply, Matrix.one_apply] using congrFun hc j
    exact h1.comp (Fin.cast (finrank_checkedBy_zero_eq hk A)) (Fin.cast_injective _)
  · exact TauCeti.LinearCode.linearIndependent_row_of_basis
      (Module.finBasisOfFinrankEq K A.checkedBy (finrank_checkedBy_eq_card_sub_finrank A))

private theorem finrank_checkedBy_fromRows_algoDual {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    Module.finrank K (Matrix.fromRows A (algoDual A)).checkedBy = A.generatedBy.hullDim := by
  rw [Matrix.checkedBy_fromRows_of_isGeneratorMatrix_dual rfl (algoDual_generatedBy A),
    Submodule.hullDim_def]

/-- Deterministic hull algorithm `Hull(A)` (`fig:algo:hull`, `lincodes.py`). -/
def algoHull {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    Matrix (Fin A.generatedBy.hullDim) (Fin n) K :=
  let b := Module.finBasisOfFinrankEq K (Matrix.fromRows A (algoDual A)).checkedBy
    (finrank_checkedBy_fromRows_algoDual A)
  Matrix.of fun r ↦ (b r : Fin n → K)

@[simp] theorem algoHull_generatedBy {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : (algoHull A).generatedBy = A.generatedBy.euclideanHull := by
  rw [algoHull.eq_def]
  exact ((TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
    (TauCeti.LinearCode.isGeneratorMatrix_of_basis
      (Module.finBasisOfFinrankEq K (Matrix.fromRows A (algoDual A)).checkedBy
        (finrank_checkedBy_fromRows_algoDual A)))).trans
    (Matrix.checkedBy_fromRows_of_isGeneratorMatrix_dual rfl (algoDual_generatedBy A))

theorem linearIndependent_algoHull_row {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : LinearIndependent K (algoHull A).row := by
  rw [algoHull.eq_def]
  exact TauCeti.LinearCode.linearIndependent_row_of_basis
    (Module.finBasisOfFinrankEq K (Matrix.fromRows A (algoDual A)).checkedBy
      (finrank_checkedBy_fromRows_algoDual A))

private theorem finrank_quotient_algoHull {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    Module.finrank K
      (A.generatedBy ⧸ (algoHull A).generatedBy.comap A.generatedBy.subtype) =
      Module.finrank K A.generatedBy - A.generatedBy.hullDim := by
  let H_sub := (algoHull A).generatedBy.comap A.generatedBy.subtype
  have hmap : H_sub.map A.generatedBy.subtype = (algoHull A).generatedBy := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr
      (algoHull_generatedBy A ▸ A.generatedBy.euclideanHull_le_self)]
  have hfinH : Module.finrank K H_sub = A.generatedBy.hullDim := by
    rw [Submodule.hullDim_def, ← algoHull_generatedBy A, ← hmap]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective A.generatedBy.subtype A.generatedBy.injective_subtype H_sub)
  have hquot := Submodule.finrank_quotient_add_finrank H_sub
  dsimp only [H_sub] at hquot hfinH
  have hle_fin : Module.finrank K H_sub ≤ Module.finrank K A.generatedBy := Submodule.finrank_le _
  omega

private def algoDehullAux {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    { T : Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K //
      LinearIndependent K T.row ∧ A.generatedBy.IsLCDComplement T.generatedBy } :=
  let H_sub := (algoHull A).generatedBy.comap A.generatedBy.subtype
  let V := Module.finBasisOfFinrankEq K (A.generatedBy ⧸ H_sub) (finrank_quotient_algoHull A)
  let liftVec := fun r ↦ (Submodule.Quotient.mk_surjective H_sub (V r)).choose
  let hmk : ∀ r, H_sub.mkQ (liftVec r) = V r :=
    fun r ↦ (Submodule.Quotient.mk_surjective H_sub (V r)).choose_spec
  let T : Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K :=
    Matrix.of fun r ↦ ((liftVec r : A.generatedBy) : Fin n → K)
  have hT_li : LinearIndependent K T.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hC0 : ∑ r, c r • liftVec r = 0 := Subtype.ext (by simpa [T, liftVec] using hc)
    have hQ0 : ∑ r, c r • V r = 0 := by simp_rw [← hmk, ← map_smul, ← map_sum, hC0, map_zero]
    exact Fintype.linearIndependent_iff.mp V.linearIndependent c hQ0
  have hT_le : T.generatedBy ≤ A.generatedBy := Matrix.generatedBy_le_iff.mpr fun r ↦ (liftVec r).2
  have hdisj : Disjoint A.generatedBy.euclideanHull T.generatedBy := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxH, hxT⟩
    obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp hxT
    have hxC_val : ((∑ r, c r • liftVec r : A.generatedBy) : Fin n → K) = c ᵥ* T := by
      ext j; simp [Matrix.vecMul, dotProduct, T, liftVec, smul_eq_mul]
    have hxC_mem : (∑ r, c r • liftVec r) ∈ H_sub := by
      rw [Submodule.mem_comap, Submodule.coe_subtype, hxC_val, algoHull_generatedBy]; exact hxH
    have hQ0 : ∑ r, c r • V r = 0 := by
      simp_rw [← hmk, ← map_smul, ← map_sum]
      exact (Submodule.Quotient.mk_eq_zero H_sub).mpr hxC_mem
    have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.mp V.linearIndependent c hQ0)
    rw [hc0, Matrix.zero_vecMul]; exact zero_mem _
  have hcomp : A.generatedBy.IsLCDComplement T.generatedBy := by
    refine Submodule.isLCDComplement_def.mpr ⟨hT_le, hdisj, ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq (sup_le A.generatedBy.euclideanHull_le_self hT_le)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.generatedBy.euclideanHull T.generatedBy
    have hfinT : Module.finrank K T.generatedBy =
        Module.finrank K A.generatedBy - A.generatedBy.hullDim := by
      rw [T.generatedBy_eq_span_rows, finrank_span_eq_card hT_li, Fintype.card_fin]
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hfinT, ← A.generatedBy.hullDim_def] at hsum
    have hle_fin := A.generatedBy.hullDim_le_finrank; omega
  ⟨T, hT_li, hcomp⟩

/-- The LCD-complement matrix `T` produced by `Dehull(A)` (`fig:algo:dehull`, `lincodes.py`). -/
def algoDehullT {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K :=
  (algoDehullAux A).1

/-- Deterministic dehulling algorithm `Dehull(A)` (`fig:algo:dehull`, `lincodes.py`). -/
def algoDehull {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K ×
      Matrix (Fin A.generatedBy.hullDim) (Fin n) K :=
  (algoDehullT A, algoHull A)

theorem algoDehull_def {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    algoDehull A = (algoDehullT A, algoHull A) := algoDehull.eq_def A

@[simp] theorem algoDehull_fst {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    (algoDehull A).1 = algoDehullT A := congrArg Prod.fst (algoDehull.eq_def A)

@[simp] theorem algoDehull_snd {K : Type*} [Field K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    (algoDehull A).2 = algoHull A := congrArg Prod.snd (algoDehull.eq_def A)

theorem linearIndependent_algoDehull_fst_row {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : LinearIndependent K (algoDehull A).1.row := by
  rw [algoDehull_fst, algoDehullT.eq_def]; exact (algoDehullAux A).2.1

theorem linearIndependent_algoDehull_snd_row {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : LinearIndependent K (algoDehull A).2.row := by
  rw [algoDehull_snd]; exact linearIndependent_algoHull_row A

theorem isLCDComplement_algoDehull_fst {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    A.generatedBy.IsLCDComplement (algoDehull A).1.generatedBy := by
  rw [algoDehull_fst, algoDehullT.eq_def]; exact (algoDehullAux A).2.2

theorem isLCD_algoDehull_fst {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : (algoDehull A).1.generatedBy.IsLCD :=
  (isLCDComplement_algoDehull_fst A).isLCD

theorem algoDehull_snd_generatedBy {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    (algoDehull A).2.generatedBy = A.generatedBy.euclideanHull := by
  rw [algoDehull_snd, algoHull_generatedBy]

theorem generatedBy_fromRows_algoDehull {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    (Matrix.fromRows (algoDehull A).1 (algoDehull A).2).generatedBy = A.generatedBy := by
  rw [Matrix.generatedBy_fromRows, algoDehull_snd_generatedBy, sup_comm]
  exact (isLCDComplement_algoDehull_fst A).sup_eq

theorem linearIndependent_fromRows_algoDehull {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    LinearIndependent K (Matrix.fromRows (algoDehull A).1 (algoDehull A).2).row := by
  refine linearIndependent_fromRows_of_disjoint (linearIndependent_algoDehull_fst_row A)
    (linearIndependent_algoDehull_snd_row A) ?_
  rw [algoDehull_snd_generatedBy]; exact (isLCDComplement_algoDehull_fst A).disjoint.symm

theorem quadraticChar_det_algoDehull_fst {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    quadraticChar K ((algoDehull A).1 * (algoDehull A).1ᵀ).det =
      A.generatedBy.euclideanSquareClass :=
  (isLCDComplement_algoDehull_fst A).quadraticChar_det_mul_transpose_eq rfl
    (linearIndependent_algoDehull_fst_row A)

/-- The code genus `(h, χ_C)` computed from `algoDehull A` (`lincodes.py`). -/
def algoGenus {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : ℕ × ℤ :=
  (A.generatedBy.hullDim, quadraticChar K ((algoDehull A).1 * (algoDehull A).1ᵀ).det)

theorem algoGenus_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    algoGenus A = (A.generatedBy.hullDim, A.generatedBy.euclideanSquareClass) := by
  rw [algoGenus.eq_def, quadraticChar_det_algoDehull_fst]

theorem code_euclideanSquareClass_of_isSelfOrthogonal {K ι : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] {C : Submodule K (ι → K)} (hC : C.IsSelfOrthogonal) :
    C.euclideanSquareClass = 1 :=
  Submodule.euclideanSquareClass_of_isSelfOrthogonal hC

theorem code_euclideanSquareClass_euclideanDual {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] (C : Submodule K (ι → K)) :
    C.euclideanDual.euclideanSquareClass =
      C.euclideanSquareClass * quadraticChar K (-1) ^ Module.finrank K C.euclideanHull :=
  Submodule.euclideanSquareClass_euclideanDual C

theorem code_exists_isSelfDual_iff {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] {k : ℕ} (hn : Fintype.card ι = 2 * k) :
    (∃ C : Submodule K (ι → K), C.IsSelfDual) ↔ quadraticChar K (-1) ^ k = 1 :=
  Submodule.exists_isSelfDual_iff hn

end CodeAlgorithms

/-! ### 3. Variety of Self-Orthogonal Vectors (`prop:so-variety`, `lem:code:variety:nsols`) -/

section SelfOrthogonalVariety

/-- The homogeneous quadratic polynomial $f_A(x) = x^\top A A^\top x$ (`prop:so-variety`). -/
def soFormPoly {K : Type*} [CommRing K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    MvPolynomial (Fin k) K :=
  ∑ i : Fin k, ∑ j : Fin k,
    MvPolynomial.C ((A * Aᵀ) i j) * (MvPolynomial.X i * MvPolynomial.X j)

theorem soFormPoly_def {K : Type*} [CommRing K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) :
    soFormPoly A = ∑ i : Fin k, ∑ j : Fin k,
      MvPolynomial.C ((A * Aᵀ) i j) * (MvPolynomial.X i * MvPolynomial.X j) :=
  soFormPoly.eq_def A

@[simp] theorem constantCoeff_soFormPoly {K : Type*} [CommRing K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : MvPolynomial.constantCoeff (soFormPoly A) = 0 := by
  simp [soFormPoly_def]

theorem totalDegree_soFormPoly_le {K : Type*} [CommRing K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) : (soFormPoly A).totalDegree ≤ 2 := by
  rw [soFormPoly_def]
  rcases subsingleton_or_nontrivial K with _ | _
  · rw [Subsingleton.elim (∑ i : Fin k, _) (0 : MvPolynomial (Fin k) K),
      MvPolynomial.totalDegree_zero]; exact Nat.zero_le 2
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])

@[simp, grind =]
theorem eval_soFormPoly {K : Type*} [CommRing K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (y : Fin k → K) : MvPolynomial.eval y (soFormPoly A) = (y ᵥ* A) ⬝ᵥ (y ᵥ* A) := by
  rw [soFormPoly_def]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
    Matrix.vecMul, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ i : Fin k, ∑ j : Fin k, (∑ m : Fin n, A i m * A j m) * (y i * y j)
      = ∑ i : Fin k, ∑ m : Fin n, ∑ j : Fin k, (A i m * A j m) * (y i * y j) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ m : Fin n, (∑ i : Fin k, y i * A i m) * ∑ j : Fin k, y j * A j m := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The variety $\mathcal{V}_C$ of self-orthogonal vectors in `C` (`def:code:variety`). -/
def soVariety {K : Type*} [CommRing K] {n : ℕ} (C : Submodule K (Fin n → K)) :
    Set (Fin n → K) := {v | v ∈ C ∧ v ⬝ᵥ v = 0}

theorem soVariety_def {K : Type*} [CommRing K] {n : ℕ} (C : Submodule K (Fin n → K)) :
    soVariety C = {v | v ∈ C ∧ v ⬝ᵥ v = 0} := soVariety.eq_def C

@[simp, grind =]
theorem mem_soVariety {K : Type*} [CommRing K] {n : ℕ} {C : Submodule K (Fin n → K)}
    {v : Fin n → K} : v ∈ soVariety C ↔ v ∈ C ∧ v ⬝ᵥ v = 0 := by rw [soVariety_def]; rfl

theorem zero_mem_soVariety {K : Type*} [CommRing K] {n : ℕ} (C : Submodule K (Fin n → K)) :
    (0 : Fin n → K) ∈ soVariety C := ⟨C.zero_mem, zero_dotProduct 0⟩

/-- **Variety of self-orthogonal vectors (`prop:so-variety`)**. -/
theorem prop_so_variety {K : Type*} [Field K] {k n : ℕ} {C : Submodule K (Fin n → K)}
    {A : Matrix (Fin k) (Fin n) K} (hA : A.generatedBy = C) (y : Fin k → K) :
    y ᵥ* A ∈ soVariety C ↔ MvPolynomial.eval y (soFormPoly A) = 0 := by
  rw [mem_soVariety, eval_soFormPoly]
  exact and_iff_right (hA ▸ Matrix.mem_generatedBy_iff.mpr ⟨y, rfl⟩)

/-- Bijection between roots of `soFormPoly A` and `soVariety C` (`def:code:variety`). -/
def soVariety_equiv_eval_zero {K : Type*} [Field K] {k n : ℕ} {C : Submodule K (Fin n → K)}
    {A : Matrix (Fin k) (Fin n) K} (hA : A.generatedBy = C) (hli : LinearIndependent K A.row) :
    {y : Fin k → K // MvPolynomial.eval y (soFormPoly A) = 0} ≃
      {v : Fin n → K // v ∈ soVariety C} :=
  let hGen := (TauCeti.LinearCode.isGeneratorMatrix_def C A).mpr hA
  let e := hGen.encodingEquiv hli
  { toFun := fun y ↦ ⟨y.1 ᵥ* A, (prop_so_variety hA y.1).mpr y.2⟩
    invFun := fun v ↦ ⟨e.symm ⟨v.1, (mem_soVariety.mp v.2).1⟩, by
      rw [← prop_so_variety hA, hGen.vecMul_encodingEquiv_symm_apply hli ⟨v.1, _⟩]; exact v.2⟩
    left_inv := fun y ↦ Subtype.ext <| by
      dsimp only
      have heq :
          (⟨y.1 ᵥ* A, (mem_soVariety.mp ((prop_so_variety hA y.1).mpr y.2)).1⟩ : C) = e y.1 :=
        Subtype.ext (hGen.coe_encodingEquiv_apply hli y.1).symm
      rw [heq, e.symm_apply_apply]
    right_inv := fun v ↦
      Subtype.ext <| hGen.vecMul_encodingEquiv_symm_apply hli ⟨v.1, (mem_soVariety.mp v.2).1⟩ }

theorem zpow_sub_two_le_card_soVariety {K R : Type*} [Field K] [Finite K] [Semifield R]
    [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} (C : Submodule K (Fin n → K)) :
    (Nat.card K : R) ^ ((Module.finrank K C : ℤ) - 2) ≤
      (Nat.card {v : Fin n → K // v ∈ soVariety C} : R) := by
  obtain ⟨A, hA, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hgen := (TauCeti.LinearCode.isGeneratorMatrix_def C A).mp hA
  rw [← Nat.card_congr (soVariety_equiv_eval_zero hgen hli)]
  simpa only [Nat.card_fin, Nat.cast_ofNat] using
    MvPolynomial.zpow_sub_le_card_solutions_of_constantCoeff_eq_zero (R := R)
      (totalDegree_soFormPoly_le A) (constantCoeff_soFormPoly A)

/-- **Lower bound on self-orthogonal codewords (`lem:code:variety:nsols`)**. -/
theorem lem_code_variety_nsols {K : Type*} [Field K] [Finite K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    (Nat.card K : ℚ) ^ ((Module.finrank K C : ℤ) - 2) ≤
      (Nat.card {v : Fin n → K // v ∈ soVariety C} : ℚ) :=
  zpow_sub_two_le_card_soVariety C

theorem pow_sub_two_le_natCard_soVariety {K : Type*} [Field K] [Finite K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    Nat.card K ^ (Module.finrank K C - 2) ≤ Nat.card {v : Fin n → K // v ∈ soVariety C} := by
  by_cases hk : 2 ≤ Module.finrank K C
  · have hq := lem_code_variety_nsols C
    rw [show (Module.finrank K C : ℤ) - 2 = ((Module.finrank K C - 2 : ℕ) : ℤ) by omega,
      zpow_natCast] at hq
    exact_mod_cast hq
  · rw [show Module.finrank K C - 2 = 0 by omega, pow_zero]
    have _ : Nonempty {v : Fin n → K // v ∈ soVariety C} := ⟨⟨0, zero_mem_soVariety C⟩⟩
    exact Nat.card_pos

end SelfOrthogonalVariety

/-! ### 4. Regular and Hyperbolic Planes (`def:hollow:plane`, `lem:hollow:plane`,
`prop:plane:hyper`) -/

section RegularAndHyperbolicPlanes

/-- A *regular plane* (`def:hollow:plane`) is a 2-dimensional LCD subcode $P \le K^\iota$. -/
def IsRegularPlane {K ι : Type*} [Field K] [Fintype ι] (P : Submodule K (ι → K)) : Prop :=
  P.IsLCD ∧ Module.finrank K P = 2

theorem isRegularPlane_def {K ι : Type*} [Field K] [Fintype ι] (P : Submodule K (ι → K)) :
    IsRegularPlane P ↔ P.IsLCD ∧ Module.finrank K P = 2 := by rw [IsRegularPlane.eq_def]

@[simp, grind =]
theorem isRegularPlane_iff {K ι : Type*} [Field K] [Fintype ι] (P : Submodule K (ι → K)) :
    IsRegularPlane P ↔ P.IsLCD ∧ Module.finrank K P = 2 := by rw [IsRegularPlane.eq_def]

theorem IsRegularPlane.isLCD {K ι : Type*} [Field K] [Fintype ι] {P : Submodule K (ι → K)}
    (hP : IsRegularPlane P) : P.IsLCD := (isRegularPlane_def P).mp hP |>.1

theorem IsRegularPlane.finrank_eq {K ι : Type*} [Field K] [Fintype ι] {P : Submodule K (ι → K)}
    (hP : IsRegularPlane P) : Module.finrank K P = 2 := (isRegularPlane_def P).mp hP |>.2

/-- A *hyperbolic plane* (`def:hollow:plane`) is a regular plane with $\chi_P = \chi_q(-1)$. -/
def IsHyperbolicPlane {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    [Fintype ι] (P : Submodule K (ι → K)) : Prop :=
  IsRegularPlane P ∧ P.euclideanSquareClass = quadraticChar K (-1)

theorem isHyperbolicPlane_def {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] (P : Submodule K (ι → K)) :
    IsHyperbolicPlane P ↔ IsRegularPlane P ∧ P.euclideanSquareClass = quadraticChar K (-1) := by
  rw [IsHyperbolicPlane.eq_def]

@[simp, grind =]
theorem isHyperbolicPlane_iff {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] (P : Submodule K (ι → K)) :
    IsHyperbolicPlane P ↔ IsRegularPlane P ∧ P.euclideanSquareClass = quadraticChar K (-1) := by
  rw [IsHyperbolicPlane.eq_def]

theorem IsHyperbolicPlane.isRegularPlane {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] {P : Submodule K (ι → K)} (hP : IsHyperbolicPlane P) :
    IsRegularPlane P := (isHyperbolicPlane_def P).mp hP |>.1

theorem IsHyperbolicPlane.euclideanSquareClass_eq {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] {P : Submodule K (ι → K)}
    (hP : IsHyperbolicPlane P) : P.euclideanSquareClass = quadraticChar K (-1) :=
  (isHyperbolicPlane_def P).mp hP |>.2

private theorem pairMatrix_generatedBy {K ι : Type*} [Field K] (v w : ι → K) :
    (Matrix.of ![v, w]).generatedBy = Submodule.span K {v, w} := by
  rw [Matrix.generatedBy_eq_span_rows]; congr 1; ext x
  simp only [Set.mem_range, Matrix.row_of, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
    by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩

private theorem pairMatrix_det_mul_transpose {K ι : Type*} [Field K] [Fintype ι] (v w : ι → K) :
    (Matrix.of ![v, w] * (Matrix.of ![v, w])ᵀ).det =
      (v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change (v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) * (w ⬝ᵥ v) = _; rw [dotProduct_comm w v, sq]

theorem isRegularPlane_span_pair_iff {K ι : Type*} [Field K] [Fintype ι] (v w : ι → K) :
    IsRegularPlane (Submodule.span K {v, w}) ↔ (v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2 ≠ 0 := by
  let M : Matrix (Fin 2) ι K := Matrix.of ![v, w]; have hgen := pairMatrix_generatedBy v w
  rw [← pairMatrix_det_mul_transpose v w,
    Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD, hgen, isRegularPlane_iff]
  refine ⟨fun ⟨hLCD, hfin⟩ ↦ ⟨?_, hLCD⟩, fun ⟨hli, hLCD⟩ ↦ ⟨hLCD, ?_⟩⟩
  · rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin 2) = Module.finrank K (Submodule.span K (Set.range M.row))
    rw [← M.generatedBy_eq_span_rows, hgen, hfin, Fintype.card_fin]
  · rw [← hgen, M.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]

theorem isHyperbolicPlane_span_pair_iff {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] (v w : ι → K) :
    IsHyperbolicPlane (Submodule.span K {v, w}) ↔
      (v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2 ≠ 0 ∧
        quadraticChar K ((v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2) = quadraticChar K (-1) := by
  let M : Matrix (Fin 2) ι K := Matrix.of ![v, w]
  have hgen := pairMatrix_generatedBy v w; have hdet := pairMatrix_det_mul_transpose v w
  have hchar : ∀ hD : (v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2 ≠ 0,
      quadraticChar K ((v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2) =
        (Submodule.span K {v, w}).euclideanSquareClass := fun hD ↦ by
    have hli := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD M).mp
      (hdet ▸ hD) |>.1
    rw [← hdet, Submodule.quadraticChar_det_mul_transpose_eq_euclideanSquareClass
      ((isRegularPlane_span_pair_iff v w).mpr hD).1 hgen hli]
  rw [isHyperbolicPlane_iff, isRegularPlane_span_pair_iff]
  exact ⟨fun ⟨hD, hχ⟩ ↦ ⟨hD, (hchar hD).trans hχ⟩, fun ⟨hD, hχ⟩ ↦ ⟨hD, (hchar hD).symm.trans hχ⟩⟩

theorem isHyperbolicPlane_span_pair_of_hyperbolic_pair {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] {v w : ι → K}
    (hvv : v ⬝ᵥ v = 0) (hww : w ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 1) :
    IsHyperbolicPlane (Submodule.span K {v, w}) := by
  rw [isHyperbolicPlane_span_pair_iff, hvv, hww, hvw]; simp

theorem quadraticChar_conicDiscr_of_isHyperbolicPlane {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] {v w : ι → K}
    (hhyp : IsHyperbolicPlane (Submodule.span K {v, w})) :
    FiniteField.conicDiscr (v ⬝ᵥ v) (2 * (v ⬝ᵥ w)) (w ⬝ᵥ w) ≠ 0 ∧
      quadraticChar K (FiniteField.conicDiscr (v ⬝ᵥ v) (2 * (v ⬝ᵥ w)) (w ⬝ᵥ w)) = 1 := by
  obtain ⟨hD, hχ⟩ := (isHyperbolicPlane_span_pair_iff v w).mp hhyp
  have hdisc : FiniteField.conicDiscr (v ⬝ᵥ v) (2 * (v ⬝ᵥ w)) (w ⬝ᵥ w) =
      (2 : K) ^ 2 * (-1 : K) * ((v ⬝ᵥ v) * (w ⬝ᵥ w) - (v ⬝ᵥ w) ^ 2) := by
    rw [FiniteField.conicDiscr_def]; ring
  have h2ne := two_ne_zero_of_inv K; rw [hdisc]
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2ne) (neg_ne_zero.mpr one_ne_zero)) hD, ?_⟩
  rw [map_mul, map_mul, quadraticChar_sq_one' h2ne, one_mul, hχ, ← sq]
  exact quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)

theorem isHyperbolicPlane_iff_equivalent {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] (P : Submodule K (ι → K)) :
    IsHyperbolicPlane P ↔
      Nonempty (((Submodule.euclideanQuadraticForm K ι).restrict P).IsometryEquiv
        (TauCeti.hyperbolicPlane K)) := by
  let Q₁ := (Submodule.euclideanQuadraticForm K ι).restrict P
  let Q₂ := TauCeti.hyperbolicPlane K
  constructor
  · intro hP
    have hQ₁ := Submodule.nondegenerate_restrict_euclideanQuadraticForm_iff.mpr
      hP.isRegularPlane.isLCD
    exact (QuadraticForm.equivalent_iff_finrank_eq_and_detSquareClass_eq Q₁ hQ₁ Q₂
      TauCeti.nondegenerate_hyperbolicPlane).mpr
      ⟨by rw [hP.isRegularPlane.finrank_eq, Module.finrank_fin_fun],
       by rw [← Submodule.euclideanSquareClass_of_isLCD hP.isRegularPlane.isLCD,
         hP.euclideanSquareClass_eq, QuadraticForm.detSquareClass_hyperbolicPlane]⟩
  · rintro ⟨iso⟩
    have hLCD := Submodule.nondegenerate_restrict_euclideanQuadraticForm_iff.mp
      (iso.nondegenerate_iff.mpr TauCeti.nondegenerate_hyperbolicPlane)
    exact ⟨⟨hLCD, by rw [iso.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]⟩,
      by rw [Submodule.euclideanSquareClass_of_isLCD hLCD,
        QuadraticForm.Equivalent.detSquareClass_eq ⟨iso⟩,
        QuadraticForm.detSquareClass_hyperbolicPlane]⟩

private lemma disjoint_euclideanHull_of_isLCD_of_le {K ι : Type*} [Field K] [Fintype ι]
    {P C : Submodule K (ι → K)} (hP : P.IsLCD) (hPC : P ≤ C) :
    Disjoint P C.euclideanHull := by
  rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxP, hxH⟩
  exact (Submodule.mem_bot K).mpr (hP.eq_zero_of_mem_of_mem_euclideanDual hxP
    (Submodule.euclideanDual_antitone hPC (Submodule.mem_euclideanHull.mp hxH).2))

private lemma exists_nonzero_isotropic_of_isLCD_of_three_le_finrank {K ι : Type*} [Field K]
    [Finite K] [Invertible (2 : K)] [Fintype ι] {T : Submodule K (ι → K)}
    (hT : T.IsLCD) (hfin : 3 ≤ Module.finrank K T) :
    ∃ v ∈ T, v ≠ 0 ∧ v ⬝ᵥ v = 0 := by
  cases nonempty_fintype K; classical
  let Q := (Submodule.euclideanQuadraticForm K ι).restrict T
  have hQ := Submodule.nondegenerate_restrict_euclideanQuadraticForm_iff.mpr hT
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hpos : 0 < Nat.card {v : T // v ≠ 0 ∧ Q v = 0} := by
    by_cases hodd : Odd (Module.finrank K T)
    · rw [QuadraticForm.natCard_ne_zero_isotropic_of_odd Q hQ hodd]
      have hpow : 3 ^ 2 ≤ Nat.card K ^ (Module.finrank K T - 1) :=
        le_trans (Nat.pow_le_pow_left hq3 2) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    · obtain ⟨r, hr_eq⟩ := Nat.not_odd_iff_even.mp hodd
      have hcard := QuadraticForm.natCard_ne_zero_isotropic_of_even Q hQ (by omega : _ = 2 * r)
        (by omega)
      set σ : ℤ := QuadraticForm.detSquareClass Q * quadraticChar K (-1) ^ r
      have h1 : QuadraticForm.detSquareClass Q = 1 ∨ QuadraticForm.detSquareClass Q = -1 :=
        QuadraticForm.detSquareClass_eq_one_or_neg_one hQ
      have hσ_bound : -1 ≤ σ ∧ σ ≤ 1 := by
        dsimp only [σ]
        rcases h1 with h1 | h1 <;>
          rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) with h2 | h2
          <;> rcases neg_one_pow_eq_or ℤ r with hp | hp <;> simp [h1, h2, hp]
      have hqr1 : (3 : ℤ) ≤ (Nat.card K : ℤ) ^ (r - 1) := by
        exact_mod_cast le_trans (Nat.pow_le_pow_left hq3 1)
          (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ r - 1))
      have hqr : (9 : ℤ) ≤ (Nat.card K : ℤ) ^ r := by
        exact_mod_cast le_trans (Nat.pow_le_pow_left hq3 2)
          (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ r))
      exact_mod_cast (by rw [hcard]; nlinarith [hσ_bound.1, hσ_bound.2] :
        (0 : ℤ) < Nat.card {v : T // v ≠ 0 ∧ Q v = 0})
  obtain ⟨⟨⟨v, hvT⟩, hv_ne, hvQ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨v, hvT, fun h0 ↦ hv_ne (Subtype.ext h0), by simpa [Q] using hvQ⟩

private lemma exists_hyperbolic_partner_of_isLCD {K ι : Type*} [Field K] [Invertible (2 : K)]
    [Fintype ι] {T : Submodule K (ι → K)} (hT : T.IsLCD) {v : ι → K}
    (hvT : v ∈ T) (hv0 : v ≠ 0) (hvv : v ⬝ᵥ v = 0) :
    ∃ w ∈ T, w ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 1 := by
  have hy_ex : ∃ y ∈ T, v ⬝ᵥ y ≠ 0 := by
    by_contra! hall
    exact hv0 (hT.eq_zero_of_mem_of_mem_euclideanDual hvT (Submodule.mem_euclideanDual'.mpr hall))
  obtain ⟨y₀, hy₀T, hvy₀⟩ := hy_ex; let y : ι → K := (v ⬝ᵥ y₀)⁻¹ • y₀
  have hvy : v ⬝ᵥ y = 1 := by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hvy₀]
  let c : K := -(⅟(2 : K) * (y ⬝ᵥ y))
  refine ⟨y + c • v, T.add_mem (T.smul_mem _ hy₀T) (T.smul_mem c hvT), ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hvv, mul_zero, add_zero, hvy, dotProduct_comm y v, mul_one]
    dsimp [c]; linear_combination -(y ⬝ᵥ y) * mul_invOf_self (2 : K)
  · rw [dotProduct_add, hvy, dotProduct_smul, hvv, smul_zero, add_zero]

/-- **Isotropic criterion for hyperbolic planes (`prop:plane:hyper`)**. -/
theorem prop_plane_hyper {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    [Fintype ι] {P : Submodule K (ι → K)} (hP : IsRegularPlane P) :
    (∃ v ∈ P, v ≠ 0 ∧ v ⬝ᵥ v = 0) ↔ IsHyperbolicPlane P := by
  constructor
  · rintro ⟨v, hvP, hv0, hvv⟩
    obtain ⟨w, hwP, hww, hvw⟩ := exists_hyperbolic_partner_of_isLCD hP.isLCD hvP hv0 hvv
    have hS_le : Submodule.span K {v, w} ≤ P :=
      Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hvP, Set.singleton_subset_iff.mpr hwP⟩)
    have hS_hyp := isHyperbolicPlane_span_pair_of_hyperbolic_pair hvv hww hvw
    rwa [← Submodule.eq_of_le_of_finrank_eq hS_le
      (hS_hyp.isRegularPlane.finrank_eq.trans hP.finrank_eq.symm)]
  · intro hhyp
    let Q := (Submodule.euclideanQuadraticForm K ι).restrict P
    have hQ := Submodule.nondegenerate_restrict_euclideanQuadraticForm_iff.mpr
      hhyp.isRegularPlane.isLCD
    have hcard := QuadraticForm.natCard_ne_zero_isotropic_of_even Q hQ
      (r := 1) (by simpa using hhyp.isRegularPlane.finrank_eq) le_rfl
    have hdet : QuadraticForm.detSquareClass Q = quadraticChar K (-1) := by
      rw [← Submodule.euclideanSquareClass_of_isLCD hhyp.isRegularPlane.isLCD,
        hhyp.euclideanSquareClass_eq]
    have hε2 : quadraticChar K (-1) * quadraticChar K (-1) = 1 := by
      rw [← sq]; exact quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
    have hq3 := FiniteField.three_le_natCard (K := K)
    have hpos : 0 < Nat.card {v : P // v ≠ 0 ∧ Q v = 0} := by
      exact_mod_cast (by rw [hcard, hdet, pow_one, pow_one, pow_zero, hε2]; omega :
        (0 : ℤ) < Nat.card {v : P // v ≠ 0 ∧ Q v = 0})
    obtain ⟨⟨⟨v, hvP⟩, hv_ne, hvQ⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨v, hvP, fun h0 ↦ hv_ne (Subtype.ext h0), by simpa [Q] using hvQ⟩

/-- **Existence of regular and hyperbolic subplanes (`lem:hollow:plane`)**. -/
theorem lem_hollow_plane {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    [Fintype ι] (C : Submodule K (ι → K)) :
    ((∃ P ≤ C, IsRegularPlane P) ↔
        2 ≤ Module.finrank K C - Module.finrank K C.euclideanHull) ∧
      ((∃ P ≤ C, IsHyperbolicPlane P) ↔
        3 ≤ Module.finrank K C - Module.finrank K C.euclideanHull ∨
          (Module.finrank K C - Module.finrank K C.euclideanHull = 2 ∧
            C.euclideanSquareClass = quadraticChar K (-1))) := by
  have hex_hyp : ∀ {T : Submodule K (ι → K)}, T.IsLCD → 3 ≤ Module.finrank K T →
      ∃ P ≤ T, IsHyperbolicPlane P := fun {T} hT hfin ↦ by
    obtain ⟨v, hvT, hv0, hvv⟩ := exists_nonzero_isotropic_of_isLCD_of_three_le_finrank hT hfin
    obtain ⟨w, hwT, hww, hvw⟩ := exists_hyperbolic_partner_of_isLCD hT hvT hv0 hvv
    exact ⟨Submodule.span K {v, w},
      Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hvT, Set.singleton_subset_iff.mpr hwT⟩),
      isHyperbolicPlane_span_pair_of_hyperbolic_pair hvv hww hvw⟩
  have hfin_le : ∀ {P : Submodule K (ι → K)}, P ≤ C → P.IsLCD →
      Module.finrank K P ≤ Module.finrank K C - Module.finrank K C.euclideanHull :=
    fun {P} hPC hPlcd ↦ by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq P C.euclideanHull
      rw [disjoint_iff.mp (disjoint_euclideanHull_of_isLCD_of_le hPlcd hPC), finrank_bot,
        add_zero] at hsum
      have hsup := Submodule.finrank_mono (sup_le hPC C.euclideanHull_le_self); omega
  refine ⟨⟨fun ⟨P, hPC, hP⟩ ↦ by simpa [hP.finrank_eq] using hfin_le hPC hP.isLCD, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hcodim; obtain ⟨T, hT⟩ := Submodule.exists_isLCDComplement C; have hTdim := hT.finrank_eq
    by_cases ht2 : Module.finrank K T = 2
    · exact ⟨T, hT.le, (isRegularPlane_iff T).mpr ⟨hT.isLCD, ht2⟩⟩
    · obtain ⟨P, hPT, hPhyp⟩ := hex_hyp hT.isLCD (by omega)
      exact ⟨P, hPT.trans hT.le, hPhyp.isRegularPlane⟩
  · rintro ⟨P, hPC, hP⟩; have h2 := hfin_le hPC hP.isRegularPlane.isLCD
    rw [hP.isRegularPlane.finrank_eq] at h2
    by_cases h3 : 3 ≤ Module.finrank K C - Module.finrank K C.euclideanHull
    · exact Or.inl h3
    · right; refine ⟨by omega, ?_⟩
      have hdisj := disjoint_euclideanHull_of_isLCD_of_le hP.isRegularPlane.isLCD hPC
      have hsup_dim : Module.finrank K ↥(C.euclideanHull ⊔ P) = Module.finrank K C := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq C.euclideanHull P
        rw [disjoint_iff.mp hdisj.symm, finrank_bot, add_zero, hP.isRegularPlane.finrank_eq]
          at hsum
        have hle := C.finrank_euclideanHull_le_finrank; omega
      have hcomp : C.IsLCDComplement P := Submodule.isLCDComplement_def.mpr ⟨hPC, hdisj.symm,
        Submodule.eq_of_le_of_finrank_eq (sup_le C.euclideanHull_le_self hPC) hsup_dim⟩
      rw [← hcomp.detSquareClass_eq, ← Submodule.euclideanSquareClass_of_isLCD
        hP.isRegularPlane.isLCD, hP.euclideanSquareClass_eq]
  · rintro (h3 | ⟨h2, hχ⟩) <;> obtain ⟨T, hT⟩ := Submodule.exists_isLCDComplement C
    · obtain ⟨P, hPT, hPhyp⟩ := hex_hyp hT.isLCD (by rw [hT.finrank_eq]; exact h3)
      exact ⟨P, hPT.trans hT.le, hPhyp⟩
    · refine ⟨T, hT.le, (isHyperbolicPlane_iff T).mpr
        ⟨(isRegularPlane_iff T).mpr ⟨hT.isLCD, hT.finrank_eq.trans h2⟩, ?_⟩⟩
      rw [Submodule.euclideanSquareClass_of_isLCD hT.isLCD, hT.detSquareClass_eq, hχ]

end RegularAndHyperbolicPlanes

/-! ### 5. Plane-Finding Algorithms (`FindPlane`, `FindPlaneH`) -/

section FindPlaneAlgorithms

private def pairPerm {k : ℕ} (a b i j : Fin k) : Equiv.Perm (Fin k) :=
  Equiv.swap i a * Equiv.swap j (Equiv.swap i a b)

private lemma row_submatrix_pairPerm {α β : Type*} {k : ℕ} (M : Matrix (Fin k) β α)
    {a b i j : Fin k} (hab : a ≠ b) (hij : i ≠ j) :
    (M.submatrix (pairPerm a b i j) id).row i = M.row a ∧
      (M.submatrix (pairPerm a b i j) id).row j = M.row b := by
  have h1 : pairPerm a b i j i = a := by
    have hne : Equiv.swap i a b ≠ i := fun h ↦ hab (by simpa using congrArg (Equiv.swap i a) h.symm)
    change Equiv.swap i a (Equiv.swap j (Equiv.swap i a b) i) = a
    rw [Equiv.swap_apply_of_ne_of_ne hij hne.symm, Equiv.swap_apply_left]
  have h2 : pairPerm a b i j j = b := by
    change Equiv.swap i a (Equiv.swap j (Equiv.swap i a b) j) = b
    rw [Equiv.swap_apply_left]; exact (Equiv.swap i a).symm_apply_apply b
  exact ⟨congrArg M.row h1, congrArg M.row h2⟩

private lemma rank_submatrix_perm_left {K : Type*} [Field K] {k m : ℕ}
    (M : Matrix (Fin k) (Fin m) K) (σ : Equiv.Perm (Fin k)) : (M.submatrix σ id).rank = M.rank := by
  rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_submatrix_rows_eq_of_surjective M σ
    σ.surjective, Matrix.finrank_generatedBy]

private lemma rank_mul_transpose_submatrix_perm {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (σ : Equiv.Perm (Fin k)) :
    ((A.submatrix σ id) * (A.submatrix σ id)ᵀ).rank = (A * Aᵀ).rank := by
  have h : (A.submatrix σ id) * (A.submatrix σ id)ᵀ = (A * Aᵀ).submatrix σ σ := by
    ext i j; simp [Matrix.mul_apply]
  rw [h, show (A * Aᵀ).submatrix σ σ = ((A * Aᵀ).submatrix σ id).submatrix id σ from rfl,
    ← Matrix.rank_transpose, Matrix.transpose_submatrix, rank_submatrix_perm_left,
    Matrix.rank_transpose, rank_submatrix_perm_left]

private lemma rank_mul_left_isUnit {K : Type*} [Field K] {k m : ℕ} {L : Matrix (Fin k) (Fin k) K}
    (hL : IsUnit L) (M : Matrix (Fin k) (Fin m) K) : (L * M).rank = M.rank := by
  rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_mul_eq_of_isUnit L M hL,
    Matrix.finrank_generatedBy]

private lemma rank_mul_transpose_mul_left_isUnit {K : Type*} [Field K] {k n : ℕ}
    {L : Matrix (Fin k) (Fin k) K} (hL : IsUnit L) (A : Matrix (Fin k) (Fin n) K) :
    ((L * A) * (L * A)ᵀ).rank = (A * Aᵀ).rank := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc L A, rank_mul_left_isUnit hL,
    ← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc,
    rank_mul_left_isUnit hL]

private lemma pos_of_two_le_rank_mul_transpose {K : Type*} [Field K] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hrank : 2 ≤ (A * Aᵀ).rank) : 0 < k := by
  have hle : (A * Aᵀ).rank ≤ k := by simpa using Matrix.rank_le_card_height (A * Aᵀ)
  omega

private lemma exists_ne_zero_of_two_le_rank {K : Type*} [Field K] {k : ℕ}
    {G : Matrix (Fin k) (Fin k) K} (hrank : 2 ≤ G.rank) : ∃ p : Fin k × Fin k, G p.1 p.2 ≠ 0 := by
  by_contra! hall
  have h0 : G = 0 := Matrix.ext fun i j ↦ hall (i, j)
  rw [h0, Matrix.rank_zero] at hrank; omega

private lemma exists_off_diag_ne_zero_of_two_le_rank {K : Type*} [Field K] {k : ℕ}
    {G : Matrix (Fin k) (Fin k) K} (hrank : 2 ≤ G.rank) (r0 : Fin k)
    (horth : ∀ j : Fin k, j ≠ r0 → G j r0 = 0) :
    ∃ p : Fin k × Fin k, p.1 ≠ r0 ∧ p.2 ≠ r0 ∧ G p.1 p.2 ≠ 0 := by
  by_contra! hall
  have hle : G.generatedBy ≤ Submodule.span K {G.row r0} := Matrix.generatedBy_le_iff.mpr fun r ↦ by
    by_cases hr : r = r0
    · exact hr ▸ Submodule.subset_span (Set.mem_singleton _)
    · have hrow0 : G.row r = 0 := funext fun j ↦ by
        by_cases hj : j = r0 <;> [exact hj ▸ horth r hr; exact hall (r, j) hr hj]
      exact hrow0 ▸ Submodule.zero_mem _
  have h1 : Module.finrank K (Submodule.span K {G.row r0}) ≤ 1 := by
    by_cases h0 : G.row r0 = 0
    · have hb : Submodule.span K ({G.row r0} : Set (Fin k → K)) = ⊥ :=
        Submodule.span_eq_bot.mpr fun _ hx ↦ hx ▸ h0
      rw [hb, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton h0).le
  have hfin : G.rank ≤ 1 := by
    rw [← Matrix.finrank_generatedBy]; exact (Submodule.finrank_mono hle).trans h1
  omega

private def orthoShearMat {K : Type*} [Ring K] {k : ℕ} (r0 : Fin k) (c : Fin k → K) :
    Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = r0 then c i else 0

private lemma orthoShearMat_mul_neg {K : Type*} [Ring K] {k : ℕ} (r0 : Fin k)
    (c : Fin k → K) (hc0 : c r0 = 0) : orthoShearMat r0 c * orthoShearMat r0 (-c) = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hir : i = r0
  · subst hir; rw [Finset.sum_eq_single i]
    · by_cases hj : i = j
      · subst hj; simp [orthoShearMat]
      · simp [orthoShearMat, Ne.symm hj]
    · intro m _ hm; simp [orthoShearMat, hm, hm.symm]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_eq_single r0]
    · by_cases hij : i = j
      · subst hij; simp [orthoShearMat, hir, Ne.symm hir]
      · by_cases hjr : j = r0
        · subst hjr; simp [orthoShearMat, hir]
        · simp [orthoShearMat, hir, hij, hjr, Ne.symm hjr]
    · intro m hm hmr; simp [orthoShearMat, (Finset.mem_erase.mp hm).1.symm, hmr]
    · intro hm; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hir, Finset.mem_univ r0⟩) hm

private def orthoShear {K : Type*} [Field K] {k n : ℕ} (hk : 0 < k)
    (A : Matrix (Fin k) (Fin n) K) : Matrix (Fin k) (Fin k) K :=
  orthoShearMat ⟨0, hk⟩ fun i ↦
    if i = ⟨0, hk⟩ then 0 else -((A.row ⟨0, hk⟩ ⬝ᵥ A.row i) / (A.row ⟨0, hk⟩ ⬝ᵥ A.row ⟨0, hk⟩))

private lemma isUnit_orthoShear {K : Type*} [Field K] {k n : ℕ} (hk : 0 < k)
    (A : Matrix (Fin k) (Fin n) K) : IsUnit (orthoShear hk A) := by
  let c : Fin k → K := fun i ↦
    if i = ⟨0, hk⟩ then 0 else -((A.row ⟨0, hk⟩ ⬝ᵥ A.row i) / (A.row ⟨0, hk⟩ ⬝ᵥ A.row ⟨0, hk⟩))
  have hc0 : c ⟨0, hk⟩ = 0 := by simp [c]
  have hRL := orthoShearMat_mul_neg ⟨0, hk⟩ (-c) (by simp [hc0]); rw [neg_neg] at hRL
  exact ⟨⟨orthoShear hk A, orthoShearMat ⟨0, hk⟩ (-c),
    orthoShearMat_mul_neg ⟨0, hk⟩ c hc0, hRL⟩, rfl⟩

private lemma orthoShear_mul_row_zero {K : Type*} [Field K] {k n : ℕ} (hk : 0 < k)
    (A : Matrix (Fin k) (Fin n) K) : (orthoShear hk A * A).row ⟨0, hk⟩ = A.row ⟨0, hk⟩ := by
  ext c; rw [Matrix.row_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hk⟩]
  · simp [orthoShear, orthoShearMat]
  · intro m _ hm; simp [orthoShear, orthoShearMat, hm, hm.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma orthoShear_mul_row_ne {K : Type*} [Field K] {k n : ℕ} (hk : 0 < k)
    (A : Matrix (Fin k) (Fin n) K) {i : Fin k} (hir : i ≠ ⟨0, hk⟩) :
    (orthoShear hk A * A).row i =
      A.row i - ((A.row ⟨0, hk⟩ ⬝ᵥ A.row i) / (A.row ⟨0, hk⟩ ⬝ᵥ A.row ⟨0, hk⟩)) •
        A.row ⟨0, hk⟩ := by
  ext c
  rw [Matrix.row_apply, Matrix.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_eq_single ⟨0, hk⟩]
  · simp [orthoShear, orthoShearMat, hir, Matrix.row_apply]; ring
  · intro m hm hmr; simp [orthoShear, orthoShearMat, (Finset.mem_erase.mp hm).1.symm, hmr]
  · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hir.symm, Finset.mem_univ _⟩) hm

private lemma orthoShear_mul_orthogonal {K : Type*} [Field K] {k n : ℕ} (hk : 0 < k)
    {A : Matrix (Fin k) (Fin n) K} (h0 : A.row ⟨0, hk⟩ ⬝ᵥ A.row ⟨0, hk⟩ ≠ 0)
    {j : Fin k} (hj : j ≠ ⟨0, hk⟩) :
    (orthoShear hk A * A).row ⟨0, hk⟩ ⬝ᵥ (orthoShear hk A * A).row j = 0 := by
  rw [orthoShear_mul_row_zero, orthoShear_mul_row_ne hk A hj, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, div_mul_cancel₀ _ h0, sub_self]

private def findPlaneStep2 {K : Type*} [Field K] {k n : ℕ} (hk : 0 < k)
    (A : Matrix (Fin k) (Fin n) K) (hdiag : ¬ ∀ i : Fin k, (A * Aᵀ) i i = 0) :
    { A₂ : Matrix (Fin k) (Fin n) K //
      A₂.generatedBy = A.generatedBy ∧ (A₂ * A₂ᵀ).rank = (A * Aᵀ).rank ∧
      A₂.row ⟨0, hk⟩ ⬝ᵥ A₂.row ⟨0, hk⟩ ≠ 0 ∧
      ∀ j : Fin k, j ≠ ⟨0, hk⟩ → A₂.row ⟨0, hk⟩ ⬝ᵥ A₂.row j = 0 } :=
  let i0 := Classical.choose (not_forall.mp hdiag)
  let A₁ := A.submatrix (Equiv.swap ⟨0, hk⟩ i0) id
  have hA1 : A₁.row ⟨0, hk⟩ ⬝ᵥ A₁.row ⟨0, hk⟩ ≠ 0 := by
    have hrow : A₁.row ⟨0, hk⟩ = A.row i0 := by ext m; simp [A₁]
    have hi0 : (A * Aᵀ) i0 i0 ≠ 0 := Classical.choose_spec (not_forall.mp hdiag)
    change A.row i0 ⬝ᵥ A.row i0 ≠ 0 at hi0; rwa [hrow]
  ⟨orthoShear hk A₁ * A₁,
    by rw [Matrix.generatedBy_mul_eq_of_isUnit _ _ (isUnit_orthoShear hk A₁),
      Matrix.generatedBy_submatrix_rows_eq_of_surjective A _ (Equiv.surjective _)],
    by rw [rank_mul_transpose_mul_left_isUnit (isUnit_orthoShear hk A₁),
      rank_mul_transpose_submatrix_perm],
    by simpa [orthoShear_mul_row_zero hk A₁] using hA1,
    fun _ hj ↦ orthoShear_mul_orthogonal hk hA1 hj⟩

/-- Deterministic regular-plane finding algorithm `FindPlane(A, i*, j*)`
(`def:algo:findplane`, `fig:algo:findplane`, `hollow.py:34-81`). -/
def findPlane {K : Type*} [Field K] [DecidableEq K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (iStar jStar : Fin k) (_hij : iStar ≠ jStar) (hrank : 2 ≤ (A * Aᵀ).rank) :
    Matrix (Fin k) (Fin n) K :=
  if hdiag : ∀ i : Fin k, (A * Aᵀ) i i = 0 then
    let p := Classical.choose (exists_ne_zero_of_two_le_rank hrank)
    A.submatrix (pairPerm p.1 p.2 iStar jStar) id
  else
    let hk := pos_of_two_le_rank_mul_transpose hrank; let r0 : Fin k := ⟨0, hk⟩
    let s2 := findPlaneStep2 hk A hdiag
    if hdiag2 : ∃ j : Fin k, j ≠ r0 ∧ (s2.1 * s2.1ᵀ) j j ≠ 0 then
      s2.1.submatrix (pairPerm r0 (Classical.choose hdiag2) iStar jStar) id
    else
      let hne2 := exists_off_diag_ne_zero_of_two_le_rank (s2.2.2.1.symm ▸ hrank) r0 fun j hj ↦
        (dotProduct_comm _ _).trans (s2.2.2.2.2 j hj)
      let p := Classical.choose hne2; s2.1.submatrix (pairPerm p.1 p.2 iStar jStar) id

theorem findPlane_generatedBy {K : Type*} [Field K] [DecidableEq K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (iStar jStar : Fin k) (hij : iStar ≠ jStar)
    (hrank : 2 ≤ (A * Aᵀ).rank) :
    (findPlane A iStar jStar hij hrank).generatedBy = A.generatedBy := by
  rw [findPlane.eq_def]; dsimp only; split_ifs with hdiag hdiag2
  · exact Matrix.generatedBy_submatrix_rows_eq_of_surjective A _ (Equiv.surjective _)
  all_goals
    rw [Matrix.generatedBy_submatrix_rows_eq_of_surjective _ _ (Equiv.surjective _)]
    exact (findPlaneStep2 _ A hdiag).2.1

theorem linearIndependent_findPlane_row {K : Type*} [Field K] [DecidableEq K] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K A.row)
    (iStar jStar : Fin k) (hij : iStar ≠ jStar) (hrank : 2 ≤ (A * Aᵀ).rank) :
    LinearIndependent K (findPlane A iStar jStar hij hrank).row :=
  linearIndependent_row_of_generatedBy_eq hli (findPlane_generatedBy A iStar jStar hij hrank)

theorem isRegularPlane_findPlane_span_pair {K : Type*} [Field K] [DecidableEq K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (iStar jStar : Fin k) (hij : iStar ≠ jStar)
    (hrank : 2 ≤ (A * Aᵀ).rank) :
    IsRegularPlane
      (Submodule.span K
        {(findPlane A iStar jStar hij hrank).row iStar,
         (findPlane A iStar jStar hij hrank).row jStar}) := by
  rw [isRegularPlane_span_pair_iff, findPlane.eq_def]; dsimp only; split_ifs with hdiag hdiag2
  · set hne := exists_ne_zero_of_two_le_rank hrank; set p := Classical.choose hne
    have hp_spec : A.row p.1 ⬝ᵥ A.row p.2 ≠ 0 := Classical.choose_spec hne
    have hp_ne : p.1 ≠ p.2 := fun heq ↦ hp_spec (by rw [← heq]; exact hdiag p.1)
    obtain ⟨hri, hrj⟩ := row_submatrix_pairPerm A hp_ne hij
    have hp1 : A.row p.1 ⬝ᵥ A.row p.1 = 0 := hdiag p.1
    have hp2 : A.row p.2 ⬝ᵥ A.row p.2 = 0 := hdiag p.2
    rw [hri, hrj, hp1, hp2, zero_mul, zero_sub, neg_ne_zero]; exact pow_ne_zero 2 hp_spec
  · set hk := pos_of_two_le_rank_mul_transpose hrank; set s2 := findPlaneStep2 hk A hdiag
    set j1 := Classical.choose hdiag2; have hj1_spec := Classical.choose_spec hdiag2
    obtain ⟨hri, hrj⟩ := row_submatrix_pairPerm s2.1 hj1_spec.1.symm hij
    rw [hri, hrj, s2.2.2.2.2 j1 hj1_spec.1, zero_pow two_ne_zero, sub_zero]
    exact mul_ne_zero s2.2.2.2.1 hj1_spec.2
  · set hk := pos_of_two_le_rank_mul_transpose hrank; set r0 : Fin k := ⟨0, hk⟩
    set s2 := findPlaneStep2 hk A hdiag
    set hne2 := exists_off_diag_ne_zero_of_two_le_rank (s2.2.2.1.symm ▸ hrank) r0
      fun j hj ↦ (dotProduct_comm _ _).trans (s2.2.2.2.2 j hj)
    set p := Classical.choose hne2; have hp_spec := Classical.choose_spec hne2
    have hdz : ∀ j : Fin k, j ≠ r0 → s2.1.row j ⬝ᵥ s2.1.row j = 0 :=
      fun j hj ↦ by_contra fun hne ↦ hdiag2 ⟨j, hj, hne⟩
    have hp_dot : s2.1.row p.1 ⬝ᵥ s2.1.row p.2 ≠ 0 := hp_spec.2.2
    have hp_ne : p.1 ≠ p.2 := fun heq ↦ hp_dot (by rw [← heq]; exact hdz p.1 hp_spec.1)
    obtain ⟨hri, hrj⟩ := row_submatrix_pairPerm s2.1 hp_ne hij
    rw [hri, hrj, hdz p.1 hp_spec.1, hdz p.2 hp_spec.2.1, zero_mul, zero_sub, neg_ne_zero]
    exact pow_ne_zero 2 hp_dot

/-- **Correctness of `FindPlane` (`lem:algo:findplane`)**. -/
theorem lem_algo_findplane {K : Type*} [Field K] [DecidableEq K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (iStar jStar : Fin k) (hij : iStar ≠ jStar)
    (hli : LinearIndependent K A.row) (hrank : 2 ≤ (A * Aᵀ).rank) :
    let B := findPlane A iStar jStar hij hrank
    B.generatedBy = A.generatedBy ∧ LinearIndependent K B.row ∧
      IsRegularPlane (Submodule.span K {B.row iStar, B.row jStar}) ∧
      (B.row iStar ⬝ᵥ B.row iStar) * (B.row jStar ⬝ᵥ B.row jStar) -
        (B.row iStar ⬝ᵥ B.row jStar) ^ 2 ≠ 0 := by
  have hreg := isRegularPlane_findPlane_span_pair A iStar jStar hij hrank
  exact ⟨findPlane_generatedBy A iStar jStar hij hrank,
    linearIndependent_findPlane_row hli iStar jStar hij hrank,
    hreg, (isRegularPlane_span_pair_iff _ _).mp hreg⟩

private lemma hull_codim_eq_rank_mul_transpose {K : Type*} [Field K] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K A.row) :
    Module.finrank K A.generatedBy - A.generatedBy.hullDim = (A * Aᵀ).rank :=
  (Matrix.rank_mul_transpose_eq_sub_hullDim_generatedBy hli).symm

private lemma hull_codim_add_hullDim_eq {K : Type*} [Field K] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K A.row) :
    (Module.finrank K A.generatedBy - A.generatedBy.hullDim) + A.generatedBy.hullDim = k := by
  have hfin : Module.finrank K A.generatedBy = k := by
    rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
  have hle := A.generatedBy.hullDim_le_finrank; omega

private def stackDehullAndPermute {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (T_mat : Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K)
    (a b : Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim))
    (iStar jStar : Fin k) : Matrix (Fin k) (Fin n) K :=
  let e : Fin k ≃
      Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim) ⊕
        Fin A.generatedBy.hullDim :=
    (finSumFinEquiv.trans (Fin.castOrderIso (hull_codim_add_hullDim_eq hli)).toEquiv).symm
  ((Matrix.fromRows T_mat (algoDehull A).2).submatrix e id).submatrix
    (pairPerm (e.symm (Sum.inl a)) (e.symm (Sum.inl b)) iStar jStar) id

private lemma stackDehullAndPermute_props {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (T_mat : Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K)
    (hT_gen : T_mat.generatedBy = (algoDehull A).1.generatedBy)
    {a b : Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)} (hab : a ≠ b)
    {iStar jStar : Fin k} (hij : iStar ≠ jStar) :
    let B := stackDehullAndPermute A hli T_mat a b iStar jStar
    B.generatedBy = A.generatedBy ∧ LinearIndependent K B.row ∧
      B.row iStar = T_mat.row a ∧ B.row jStar = T_mat.row b := by
  let e : Fin k ≃
      Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim) ⊕
        Fin A.generatedBy.hullDim :=
    (finSumFinEquiv.trans (Fin.castOrderIso (hull_codim_add_hullDim_eq hli)).toEquiv).symm
  have he_ne : e.symm (Sum.inl a) ≠ e.symm (Sum.inl b) :=
    fun h ↦ hab (Sum.inl.inj (e.symm.injective h))
  have hgen : (stackDehullAndPermute A hli T_mat a b iStar jStar).generatedBy = A.generatedBy := by
    rw [stackDehullAndPermute,
      Matrix.generatedBy_submatrix_rows_eq_of_surjective _ _ (Equiv.surjective _),
      Matrix.generatedBy_submatrix_rows_eq_of_surjective _ e e.surjective,
      Matrix.generatedBy_fromRows, hT_gen, ← Matrix.generatedBy_fromRows,
      generatedBy_fromRows_algoDehull]
  obtain ⟨hri, hrj⟩ := row_submatrix_pairPerm
    ((Matrix.fromRows T_mat (algoDehull A).2).submatrix e id) he_ne hij
  refine ⟨hgen, linearIndependent_row_of_generatedBy_eq hli hgen, ?_, ?_⟩
  · dsimp only [stackDehullAndPermute]; rw [hri]
    change (Matrix.fromRows T_mat _).row (e (e.symm (Sum.inl a))) = T_mat.row a
    rw [e.apply_symm_apply]; rfl
  · dsimp only [stackDehullAndPermute]; rw [hrj]
    change (Matrix.fromRows T_mat _).row (e (e.symm (Sum.inl b))) = T_mat.row b
    rw [e.apply_symm_apply]; rfl

private lemma algoDehull_fst_rank {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) :
    ((algoDehull A).1 * (algoDehull A).1ᵀ).rank =
      Module.finrank K A.generatedBy - A.generatedBy.hullDim := by
  have h := Matrix.rank_mul_transpose_eq_sub_hullDim_generatedBy
    (linearIndependent_algoDehull_fst_row A)
  rw [(isLCD_algoDehull_fst A).hullDim_eq_zero, Nat.sub_zero,
    (algoDehull A).1.generatedBy_eq_span_rows,
    finrank_span_eq_card (linearIndependent_algoDehull_fst_row A), Fintype.card_fin] at h
  exact h

private lemma conic_vecMul_expand {K : Type*} [Field K] {t n : ℕ} (ht3 : 3 ≤ t)
    (T' : Matrix (Fin t) (Fin n) K) (x y : K) :
    let t1 : Fin t := ⟨t - 2, by omega⟩
    let t2 : Fin t := ⟨t - 1, by omega⟩
    let c_vec : Fin t → K := fun i ↦ if i.1 < t - 2 then 1 else if i = t1 then x else y
    let u₀ : Fin n → K := ∑ i : Fin t, if i.1 < t - 2 then T'.row i else 0
    c_vec ᵥ* T' = u₀ + x • T'.row t1 + y • T'.row t2 := by
  intro t1 t2 c_vec u₀
  have h12 : t1 ≠ t2 := fun h ↦ by have := congrArg Fin.val h; dsimp [t1, t2] at this; omega
  have hpt : ∀ i : Fin t, c_vec i • T'.row i =
      (if i.1 < t - 2 then T'.row i else 0) +
        (if i = t1 then x • T'.row t1 else 0) + (if i = t2 then y • T'.row t2 else 0) := fun i ↦ by
    by_cases hlt : i.1 < t - 2
    · have h1 : i ≠ t1 := fun h ↦ by have := congrArg Fin.val h; dsimp [t1] at this; omega
      have h2 : i ≠ t2 := fun h ↦ by have := congrArg Fin.val h; dsimp [t2] at this; omega
      simp [c_vec, hlt, h1, h2]
    · by_cases hi1 : i = t1
      · simp [c_vec, hi1, show ¬ t1.1 < t - 2 by dsimp [t1]; omega, h12]
      · have hi2 : i = t2 := Fin.ext (by have := Fin.ext_iff.not.mp hi1; dsimp [t1, t2] at *; omega)
        simp [c_vec, hi2, show ¬ t2.1 < t - 2 by dsimp [t2]; omega, h12.symm]
  rw [Matrix.vecMul_eq_sum]
  change ∑ i : Fin t, c_vec i • T'.row i = u₀ + x • T'.row t1 + y • T'.row t2
  simp_rw [hpt, Finset.sum_add_distrib]; simp [u₀]

private lemma dotProduct_three_eq_conicEval {K : Type*} [CommRing K] {n : ℕ}
    (u₀ v₁ v₂ : Fin n → K) (x y : K) :
    (u₀ + x • v₁ + y • v₂) ⬝ᵥ (u₀ + x • v₁ + y • v₂) =
      FiniteField.conicEval (v₁ ⬝ᵥ v₁) (2 * (v₁ ⬝ᵥ v₂)) (v₂ ⬝ᵥ v₂)
        (2 * (u₀ ⬝ᵥ v₁)) (2 * (u₀ ⬝ᵥ v₂)) (u₀ ⬝ᵥ u₀) (x, y) := by
  rw [FiniteField.conicEval_apply]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v₁ u₀, dotProduct_comm v₂ u₀, dotProduct_comm v₂ v₁]; ring

private lemma vecMul_dotProduct_vecMul_mul_transpose {K : Type*} [CommRing K] {t n : ℕ}
    (c y : Fin t → K) (T : Matrix (Fin t) (Fin n) K) :
    (c ᵥ* T) ⬝ᵥ (y ᵥ* T) = (c ᵥ* (T * Tᵀ)) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ m : Fin n, (∑ i : Fin t, c i * T i m) * (∑ j : Fin t, y j * T j m)
      = ∑ m : Fin n, ∑ j : Fin t, (∑ i : Fin t, c i * T i m) * (y j * T j m) :=
        Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : Fin t, ∑ m : Fin n, (∑ i : Fin t, c i * T i m) * (y j * T j m) := Finset.sum_comm
    _ = ∑ j : Fin t, (∑ i : Fin t, c i * ∑ m : Fin n, T i m * T j m) * y j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private def findPlaneHT' {K : Type*} [Field K] [DecidableEq K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K)
    (ht2 : 2 ≤ Module.finrank K A.generatedBy - A.generatedBy.hullDim) :
    { T' : Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K //
      T'.generatedBy = (algoDehull A).1.generatedBy ∧ LinearIndependent K T'.row ∧
      IsRegularPlane (Submodule.span K
        {T'.row ⟨Module.finrank K A.generatedBy - A.generatedBy.hullDim - 2, by omega⟩,
         T'.row ⟨Module.finrank K A.generatedBy - A.generatedBy.hullDim - 1, by omega⟩}) } :=
  let t := Module.finrank K A.generatedBy - A.generatedBy.hullDim
  let t1 : Fin t := ⟨t - 2, by omega⟩; let t2 : Fin t := ⟨t - 1, by omega⟩
  have ht12 : t1 ≠ t2 := fun h ↦ by have := congrArg Fin.val h; dsimp [t1, t2] at this; omega
  have hrankT : 2 ≤ ((algoDehull A).1 * (algoDehull A).1ᵀ).rank := by
    rw [algoDehull_fst_rank A]; exact ht2
  ⟨findPlane (algoDehull A).1 t1 t2 ht12 hrankT,
    findPlane_generatedBy _ t1 t2 ht12 hrankT,
    linearIndependent_findPlane_row (linearIndependent_algoDehull_fst_row A) t1 t2 ht12 hrankT,
    isRegularPlane_findPlane_span_pair _ t1 t2 ht12 hrankT⟩

private lemma findPlaneH_three_le_of_not_hyp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (ht2 : 2 ≤ Module.finrank K A.generatedBy - A.generatedBy.hullDim)
    (hfail : ¬ (Module.finrank K A.generatedBy - A.generatedBy.hullDim = 2 ∧
      quadraticChar K ((algoDehull A).1 * (algoDehull A).1ᵀ).det ≠ quadraticChar K (-1)))
    {T' : Matrix (Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)) (Fin n) K}
    (hT'_gen : T'.generatedBy = (algoDehull A).1.generatedBy)
    {t1 t2 : Fin (Module.finrank K A.generatedBy - A.generatedBy.hullDim)}
    (hreg : IsRegularPlane (Submodule.span K {T'.row t1, T'.row t2}))
    (hhyp : quadraticChar K
      ((Matrix.of ![T'.row t1, T'.row t2]) * (Matrix.of ![T'.row t1, T'.row t2])ᵀ).det ≠
      quadraticChar K (-1)) :
    3 ≤ Module.finrank K A.generatedBy - A.generatedBy.hullDim := by
  by_contra! hlt
  let P2 : Matrix (Fin 2) (Fin n) K := Matrix.of ![T'.row t1, T'.row t2]
  have hT_dim : Module.finrank K (algoDehull A).1.generatedBy =
      Module.finrank K A.generatedBy - A.generatedBy.hullDim := by
    rw [(algoDehull A).1.generatedBy_eq_span_rows,
      finrank_span_eq_card (linearIndependent_algoDehull_fst_row A), Fintype.card_fin]
  have hP2_le : P2.generatedBy ≤ (algoDehull A).1.generatedBy := by
    rw [pairMatrix_generatedBy, ← hT'_gen]
    exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨T'.row_mem_generatedBy _, Set.singleton_subset_iff.mpr (T'.row_mem_generatedBy _)⟩)
  have hP2_reg : IsRegularPlane P2.generatedBy := by rwa [pairMatrix_generatedBy]
  have hP2_eq := Submodule.eq_of_le_of_finrank_eq hP2_le (hP2_reg.finrank_eq.trans (by omega))
  have hP2_li : LinearIndependent K P2.row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin 2) = Module.finrank K (Submodule.span K (Set.range P2.row))
    rw [← P2.generatedBy_eq_span_rows, hP2_reg.finrank_eq, Fintype.card_fin]
  have hTLCD := isLCD_algoDehull_fst A
  have h1 := Submodule.quadraticChar_det_mul_transpose_eq_euclideanSquareClass hTLCD hP2_eq hP2_li
  have h2 := Submodule.quadraticChar_det_mul_transpose_eq_euclideanSquareClass hTLCD rfl
    (linearIndependent_algoDehull_fst_row A)
  exact hfail ⟨by omega, by rw [h2, ← h1]; exact hhyp⟩

private def findPlaneHHypPair {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {t n : ℕ} (ht3 : 3 ≤ t) (T' : Matrix (Fin t) (Fin n) K)
    (hT'_li : LinearIndependent K T'.row) (hT'_lcd : T'.generatedBy.IsLCD)
    (hreg : IsRegularPlane (Submodule.span K
      {T'.row ⟨t - 2, by omega⟩, T'.row ⟨t - 1, by omega⟩})) :
    { vw : (Fin n → K) × (Fin n → K) //
      vw.1 ∈ T'.generatedBy ∧ vw.2 ∈ T'.generatedBy ∧
      vw.1 ⬝ᵥ vw.1 = 0 ∧ vw.2 ⬝ᵥ vw.2 = 0 ∧ vw.1 ⬝ᵥ vw.2 = 1 } :=
  let t1 : Fin t := ⟨t - 2, by omega⟩; let t2 : Fin t := ⟨t - 1, by omega⟩
  let u₀ : Fin n → K := ∑ i : Fin t, if i.1 < t - 2 then T'.row i else 0
  have hD : FiniteField.conicDiscr (T'.row t1 ⬝ᵥ T'.row t1) (2 * (T'.row t1 ⬝ᵥ T'.row t2))
      (T'.row t2 ⬝ᵥ T'.row t2) ≠ 0 := by
    have hdet := (isRegularPlane_span_pair_iff (T'.row t1) (T'.row t2)).mp hreg
    have hdisc : FiniteField.conicDiscr (T'.row t1 ⬝ᵥ T'.row t1) (2 * (T'.row t1 ⬝ᵥ T'.row t2))
        (T'.row t2 ⬝ᵥ T'.row t2) =
        -(4 : K) * ((T'.row t1 ⬝ᵥ T'.row t1) * (T'.row t2 ⬝ᵥ T'.row t2) -
          (T'.row t1 ⬝ᵥ T'.row t2) ^ 2) := by rw [FiniteField.conicDiscr_def]; ring
    rw [hdisc]; exact mul_ne_zero (neg_ne_zero.mpr (four_ne_zero_of_inv K)) hdet
  let p := (FiniteField.conic_nonempty (T'.row t1 ⬝ᵥ T'.row t1)
    (2 * (T'.row t1 ⬝ᵥ T'.row t2)) (T'.row t2 ⬝ᵥ T'.row t2) (2 * (u₀ ⬝ᵥ T'.row t1))
    (2 * (u₀ ⬝ᵥ T'.row t2)) (u₀ ⬝ᵥ u₀) hD).some
  let c_vec : Fin t → K := fun i ↦ if i.1 < t - 2 then 1 else if i = t1 then p.1.1 else p.1.2
  have hc_ne : c_vec ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 ⟨0, by omega⟩
    simp [c_vec, show (⟨0, by omega⟩ : Fin t).1 < t - 2 by dsimp; omega] at hval
  have hunit_G' := (Matrix.generatedBy_isLCD_iff_isUnit_mul_transpose hT'_li).mp hT'_lcd
  have hex_j : ∃ j : Fin t, (c_vec ᵥ* (T' * T'ᵀ)) j ≠ 0 := by
    by_contra! hall
    exact hc_ne ((Matrix.vecMul_injective_iff_isUnit.mpr hunit_G')
      ((funext hall).trans (Matrix.zero_vecMul _).symm))
  let j0 := Classical.choose hex_j
  let y_vec : Fin t → K := Pi.single j0 ((c_vec ᵥ* (T' * T'ᵀ)) j0)⁻¹
  let z_vec : Fin t → K := y_vec - (⅟(2 : K) * ((y_vec ᵥ* T') ⬝ᵥ (y_vec ᵥ* T'))) • c_vec
  have hvv : (c_vec ᵥ* T') ⬝ᵥ (c_vec ᵥ* T') = 0 := by
    rw [conic_vecMul_expand ht3 T' p.1.1 p.1.2, dotProduct_three_eq_conicEval]; convert p.2
  have hvy : (c_vec ᵥ* T') ⬝ᵥ (y_vec ᵥ* T') = 1 := by
    rw [vecMul_dotProduct_vecMul_mul_transpose]; dsimp only [y_vec]
    rw [dotProduct_single, mul_inv_cancel₀ (Classical.choose_spec hex_j)]
  have hvw : (c_vec ᵥ* T') ⬝ᵥ (z_vec ᵥ* T') = 1 := by
    dsimp [z_vec]
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, dotProduct_sub, dotProduct_smul, hvy, hvv,
      smul_zero, sub_zero]
  have hww : (z_vec ᵥ* T') ⬝ᵥ (z_vec ᵥ* T') = 0 := by
    simp only [z_vec, Matrix.sub_vecMul, Matrix.smul_vecMul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hvv,
      dotProduct_comm (y_vec ᵥ* T') (c_vec ᵥ* T'), hvy]
    linear_combination -((y_vec ᵥ* T') ⬝ᵥ (y_vec ᵥ* T')) * mul_invOf_self (2 : K)
  ⟨(c_vec ᵥ* T', z_vec ᵥ* T'), Matrix.mem_generatedBy_iff.mpr ⟨c_vec, rfl⟩,
    Matrix.mem_generatedBy_iff.mpr ⟨z_vec, rfl⟩, hvv, hww, hvw⟩

private lemma finrank_compl_span_pair {K ι : Type*} [Field K]
    {S : Submodule K (ι → K)} {t : ℕ} (ht2 : 2 ≤ t) (hS_dim : Module.finrank K S = t)
    {v w : ι → K} (hv : v ∈ S) (hw : w ∈ S) (hli : LinearIndependent K ![v, w]) :
    Module.finrank K ↥(Submodule.exists_isCompl
      ((Submodule.span K {v, w}).comap S.subtype)).choose = t - 2 := by
  have hfinS : Module.Finite K S := Module.finite_of_finrank_pos (hS_dim ▸ by omega)
  set P2_sub : Submodule K S := (Submodule.span K {v, w}).comap S.subtype
  set Q_sub : Submodule K S := (Submodule.exists_isCompl P2_sub).choose
  have hCompl := (Submodule.exists_isCompl P2_sub).choose_spec
  have hP2_map : P2_sub.map S.subtype = Submodule.span K {v, w} := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hv, Set.singleton_subset_iff.mpr hw⟩))]
  have hP2_dim : Module.finrank K P2_sub = 2 := by
    rw [(Submodule.equivMapOfInjective S.subtype S.injective_subtype P2_sub).finrank_eq,
      hP2_map, ← pairMatrix_generatedBy, (Matrix.of ![v, w]).generatedBy_eq_span_rows]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin 2)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P2_sub Q_sub
  rw [codisjoint_iff.mp hCompl.codisjoint, disjoint_iff.mp hCompl.disjoint, finrank_top,
    finrank_bot, add_zero, hP2_dim, hS_dim] at hsum; omega

private def findPlaneHComplete {K : Type*} [Field K] {t n : ℕ} (ht2 : 2 ≤ t)
    (S : Submodule K (Fin n → K)) (hS_dim : Module.finrank K S = t)
    (v w : Fin n → K) (hv : v ∈ S) (hw : w ∈ S) (hli : LinearIndependent K ![v, w]) :
    { T'' : Matrix (Fin t) (Fin n) K //
      T''.generatedBy = S ∧ LinearIndependent K T''.row ∧
      T''.row ⟨0, by omega⟩ = v ∧ T''.row ⟨1, by omega⟩ = w } :=
  let P2_sub : Submodule K S := (Submodule.span K {v, w}).comap S.subtype
  let Q_sub : Submodule K S := (Submodule.exists_isCompl P2_sub).choose
  have _ : Module.Free K Q_sub := Module.Free.of_divisionRing K Q_sub
  let bQ := Module.finBasisOfFinrankEq K Q_sub (finrank_compl_span_pair ht2 hS_dim hv hw hli)
  let M2 : Matrix (Fin 2) (Fin n) K := Matrix.of ![v, w]
  let BQ : Matrix (Fin (t - 2)) (Fin n) K := Matrix.of fun r ↦ ((bQ r : S) : Fin n → K)
  let e : Fin t ≃ Fin 2 ⊕ Fin (t - 2) :=
    (finSumFinEquiv.trans (Fin.castOrderIso (by omega : 2 + (t - 2) = t)).toEquiv).symm
  let T'' : Matrix (Fin t) (Fin n) K := (Matrix.fromRows M2 BQ).submatrix e id
  have hM2_le : M2.generatedBy ≤ S :=
    Matrix.generatedBy_le_iff.mpr fun i ↦ by fin_cases i <;> assumption
  have hBQ_le : BQ.generatedBy ≤ S := Matrix.generatedBy_le_iff.mpr fun r ↦ (bQ r).1.2
  have hdisj : Disjoint M2.generatedBy BQ.generatedBy := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxM, hxB⟩
    have hxS : x ∈ S := hM2_le hxM
    have hxP : (⟨x, hxS⟩ : S) ∈ P2_sub := by
      rw [Submodule.mem_comap, Submodule.coe_subtype, ← pairMatrix_generatedBy]; exact hxM
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hxB
    have hxQ : (⟨x, hxS⟩ : S) ∈ Q_sub := by
      have heq : (⟨x, hxS⟩ : S) = ∑ r : Fin (t - 2), c r • (bQ r : S) := Subtype.ext <| by
        change x = ↑(∑ r : Fin (t - 2), c r • (bQ r : S))
        rw [← hc, Matrix.vecMul_eq_sum]; ext m; simp [BQ]
      exact heq ▸ Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (bQ r).2
    exact congrArg Subtype.val ((Submodule.mem_bot K).mp
      ((Submodule.exists_isCompl P2_sub).choose_spec.disjoint.le_bot ⟨hxP, hxQ⟩))
  have hBQ_li : LinearIndependent K BQ.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hQ0 : ∑ r : Fin (t - 2), c r • bQ r = 0 :=
      Q_sub.injective_subtype (Subtype.ext (by simpa [BQ, map_sum, map_smul] using hc))
    exact Fintype.linearIndependent_iff.mp bQ.linearIndependent c hQ0
  have hT''_li : LinearIndependent K T''.row :=
    (linearIndependent_fromRows_of_disjoint (by exact hli) hBQ_li hdisj).comp e e.injective
  have hT''_gen : T''.generatedBy = S := by
    rw [Matrix.generatedBy_submatrix_rows_eq_of_surjective _ e e.surjective]
    refine Submodule.eq_of_le_of_finrank_eq
      (by rw [Matrix.generatedBy_fromRows]; exact sup_le hM2_le hBQ_le) ?_
    rw [← Matrix.generatedBy_submatrix_rows_eq_of_surjective _ e e.surjective,
      T''.generatedBy_eq_span_rows, finrank_span_eq_card hT''_li, Fintype.card_fin, hS_dim]
  ⟨T'', hT''_gen, hT''_li,
    by have h : e ⟨0, by omega⟩ = Sum.inl 0 := e.eq_symm_apply.mp (Fin.ext rfl)
       change (Matrix.fromRows M2 BQ).row (e ⟨0, by omega⟩) = v; rw [h]; rfl,
    by have h : e ⟨1, by omega⟩ = Sum.inl 1 := e.eq_symm_apply.mp (Fin.ext rfl)
       change (Matrix.fromRows M2 BQ).row (e ⟨1, by omega⟩) = w; rw [h]; rfl⟩

private def findPlaneHInner {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    {t n : ℕ} (ht3 : 3 ≤ t) (T' : Matrix (Fin t) (Fin n) K)
    (hT'_li : LinearIndependent K T'.row) (hT'_lcd : T'.generatedBy.IsLCD)
    (hreg : IsRegularPlane (Submodule.span K
      {T'.row ⟨t - 2, by omega⟩, T'.row ⟨t - 1, by omega⟩})) :
    { T'' : Matrix (Fin t) (Fin n) K // T''.generatedBy = T'.generatedBy ∧
      IsHyperbolicPlane (Submodule.span K {T''.row ⟨0, by omega⟩, T''.row ⟨1, by omega⟩}) } :=
  let vw := findPlaneHHypPair ht3 T' hT'_li hT'_lcd hreg
  have hS_dim : Module.finrank K T'.generatedBy = t := by
    rw [T'.generatedBy_eq_span_rows, finrank_span_eq_card hT'_li, Fintype.card_fin]
  have hvw_li : LinearIndependent K ![vw.1.1, vw.1.2] := by
    have hD := (isRegularPlane_span_pair_iff vw.1.1 vw.1.2).mp
      (isHyperbolicPlane_span_pair_of_hyperbolic_pair vw.2.2.2.1 vw.2.2.2.2.1
        vw.2.2.2.2.2).isRegularPlane
    rw [← pairMatrix_det_mul_transpose] at hD
    exact (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD
      (Matrix.of ![vw.1.1, vw.1.2])).mp hD |>.1
  let c := findPlaneHComplete (by omega) T'.generatedBy hS_dim vw.1.1 vw.1.2 vw.2.1 vw.2.2.1 hvw_li
  ⟨c.1, c.2.1, by
    rw [c.2.2.2.1, c.2.2.2.2]
    exact isHyperbolicPlane_span_pair_of_hyperbolic_pair vw.2.2.2.1 vw.2.2.2.2.1 vw.2.2.2.2.2⟩

/-- Deterministic hyperbolic-plane finding algorithm `FindPlaneH(A, i*, j*)`
(`def:algo:findplane:hyper`, `fig:algo:findplane:hyper`, `hollow.py:84-133`). -/
def findPlaneH {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (iStar jStar : Fin k) (_hij : iStar ≠ jStar)
    (hli : LinearIndependent K A.row) (hrank : 2 ≤ (A * Aᵀ).rank) :
    Option (Matrix (Fin k) (Fin n) K) :=
  let t := Module.finrank K A.generatedBy - A.generatedBy.hullDim
  have ht2 : 2 ≤ t := by dsimp [t]; rw [hull_codim_eq_rank_mul_transpose hli]; exact hrank
  if hfail : t = 2 ∧
      quadraticChar K ((algoDehull A).1 * (algoDehull A).1ᵀ).det ≠ quadraticChar K (-1) then
    none
  else
    let s := findPlaneHT' A ht2
    let P2 : Matrix (Fin 2) (Fin n) K :=
      Matrix.of ![s.1.row ⟨t - 2, by omega⟩, s.1.row ⟨t - 1, by omega⟩]
    if hhyp : quadraticChar K (P2 * P2ᵀ).det = quadraticChar K (-1) then
      some (stackDehullAndPermute A hli s.1 ⟨t - 2, by omega⟩ ⟨t - 1, by omega⟩ iStar jStar)
    else
      have ht3 := findPlaneH_three_le_of_not_hyp A ht2 hfail s.2.1 s.2.2.2 hhyp
      let T'' := findPlaneHInner ht3 s.1 s.2.2.1 (s.2.1.symm ▸ isLCD_algoDehull_fst A) s.2.2.2
      some (stackDehullAndPermute A hli T''.1 ⟨0, by omega⟩ ⟨1, by omega⟩ iStar jStar)

theorem findPlaneH_isNone_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (iStar jStar : Fin k)
    (hij : iStar ≠ jStar) (hli : LinearIndependent K A.row) (hrank : 2 ≤ (A * Aᵀ).rank) :
    (findPlaneH A iStar jStar hij hli hrank).isNone ↔
      Module.finrank K A.generatedBy - Module.finrank K A.generatedBy.euclideanHull = 2 ∧
        A.generatedBy.euclideanSquareClass ≠ quadraticChar K (-1) := by
  rw [findPlaneH.eq_def]; dsimp only
  have heq :
      (Module.finrank K A.generatedBy - A.generatedBy.hullDim = 2 ∧
        quadraticChar K ((algoDehull A).1 * (algoDehull A).1ᵀ).det ≠ quadraticChar K (-1)) ↔
      (Module.finrank K A.generatedBy - Module.finrank K A.generatedBy.euclideanHull = 2 ∧
        A.generatedBy.euclideanSquareClass ≠ quadraticChar K (-1)) := by
    rw [← Submodule.hullDim_def, quadraticChar_det_algoDehull_fst]
  split_ifs with hfail hhyp
  · simp only [Option.isNone_none, true_iff]; exact heq.mp hfail
  all_goals simp only [Option.isNone_some, Bool.false_eq_true, false_iff]; exact mt heq.mpr hfail

/-- **Correctness of `FindPlaneH` (`lem:algo:findplane:hyper`)**. -/
theorem lem_algo_findplane_hyper {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (iStar jStar : Fin k)
    (hij : iStar ≠ jStar) (hli : LinearIndependent K A.row) (hrank : 2 ≤ (A * Aᵀ).rank) :
    ((findPlaneH A iStar jStar hij hli hrank).isNone ↔
      Module.finrank K A.generatedBy - Module.finrank K A.generatedBy.euclideanHull = 2 ∧
        A.generatedBy.euclideanSquareClass ≠ quadraticChar K (-1)) ∧
    (∀ B : Matrix (Fin k) (Fin n) K, findPlaneH A iStar jStar hij hli hrank = some B →
      B.generatedBy = A.generatedBy ∧ LinearIndependent K B.row ∧
        IsHyperbolicPlane (Submodule.span K {B.row iStar, B.row jStar}) ∧
        FiniteField.conicDiscr (B.row iStar ⬝ᵥ B.row iStar) (2 * (B.row iStar ⬝ᵥ B.row jStar))
          (B.row jStar ⬝ᵥ B.row jStar) ≠ 0 ∧
        quadraticChar K
          (FiniteField.conicDiscr (B.row iStar ⬝ᵥ B.row iStar)
            (2 * (B.row iStar ⬝ᵥ B.row jStar)) (B.row jStar ⬝ᵥ B.row jStar)) = 1) := by
  refine ⟨findPlaneH_isNone_iff A iStar jStar hij hli hrank, fun B hB ↦ ?_⟩
  rw [findPlaneH.eq_def] at hB; dsimp only at hB
  let t := Module.finrank K A.generatedBy - A.generatedBy.hullDim
  have ht2 : 2 ≤ t := by dsimp [t]; rw [hull_codim_eq_rank_mul_transpose hli]; exact hrank
  let s := findPlaneHT' A ht2
  split_ifs at hB with hfail hhyp
  · obtain rfl := Option.some.inj hB
    let t1 : Fin t := ⟨t - 2, by omega⟩; let t2 : Fin t := ⟨t - 1, by omega⟩
    have ht12 : t1 ≠ t2 := fun h ↦ by have := congrArg Fin.val h; dsimp [t1, t2] at this; omega
    obtain ⟨hgen, hliB, hri, hrj⟩ := stackDehullAndPermute_props A hli s.1 s.2.1 ht12 hij
    have hD := (isRegularPlane_span_pair_iff (s.1.row t1) (s.1.row t2)).mp s.2.2.2
    have hhyp' : IsHyperbolicPlane (Submodule.span K {s.1.row t1, s.1.row t2}) := by
      rw [isHyperbolicPlane_span_pair_iff, ← pairMatrix_det_mul_transpose]
      exact ⟨by rw [pairMatrix_det_mul_transpose]; exact hD, hhyp⟩
    rw [← hri, ← hrj] at hhyp'
    obtain ⟨hd1, hd2⟩ := quadraticChar_conicDiscr_of_isHyperbolicPlane hhyp'
    exact ⟨hgen, hliB, hhyp', hd1, hd2⟩
  · obtain rfl := Option.some.inj hB
    have ht3 := findPlaneH_three_le_of_not_hyp A ht2 hfail s.2.1 s.2.2.2 hhyp
    let T'' := findPlaneHInner ht3 s.1 s.2.2.1 (s.2.1.symm ▸ isLCD_algoDehull_fst A) s.2.2.2
    have ht01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨hgen, hliB, hri, hrj⟩ := stackDehullAndPermute_props A hli T''.1
      (T''.2.1.trans s.2.1) ht01 hij
    have hhyp' := T''.2.2; rw [← hri, ← hrj] at hhyp'
    obtain ⟨hd1, hd2⟩ := quadraticChar_conicDiscr_of_isHyperbolicPlane hhyp'
    exact ⟨hgen, hliB, hhyp', hd1, hd2⟩

end FindPlaneAlgorithms

/-! ### 6. Concrete Non-Vacuity Witnesses over `ZMod 3` and `ZMod 5` -/

section ConcreteWitnesses

private lemma linearIndependent_one_row (k : ℕ) (K : Type*) [Field K] :
    LinearIndependent K (1 : Matrix (Fin k) (Fin k) K).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  simpa [Matrix.row_apply, Matrix.one_apply] using congrFun hc i

theorem witness_findPlaneH_none_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
    IsRegularPlane A.generatedBy ∧ ¬ IsHyperbolicPlane A.generatedBy ∧
      ∀ (hli : LinearIndependent (ZMod 3) A.row) (hrank : 2 ≤ (A * Aᵀ).rank),
        findPlaneH A 0 1 (by decide) hli hrank = none := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩; dsimp only
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
  have hli := linearIndependent_one_row 2 (ZMod 3)
  have hLCD : A.generatedBy.IsLCD :=
    (Matrix.generatedBy_isLCD_iff_isUnit_mul_transpose hli).mpr (by simp)
  have hdim : Module.finrank (ZMod 3) A.generatedBy = 2 := by
    rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
  have hne : A.generatedBy.euclideanSquareClass ≠ quadraticChar (ZMod 3) (-1) := by
    rw [← Submodule.quadraticChar_det_mul_transpose_eq_euclideanSquareClass hLCD rfl hli]; decide
  have hcodim2 : Module.finrank (ZMod 3) A.generatedBy -
      Module.finrank (ZMod 3) A.generatedBy.euclideanHull = 2 := by
    rw [hLCD.euclideanHull_eq_bot, finrank_bot, hdim]
  refine ⟨(isRegularPlane_iff _).mpr ⟨hLCD, hdim⟩, fun h ↦ hne h.euclideanSquareClass_eq, fun _ _ ↦
    by rw [← Option.isNone_iff_eq_none, findPlaneH_isNone_iff]; exact ⟨hcodim2, hne⟩⟩

theorem witness_findPlaneH_some_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let A : Matrix (Fin 3) (Fin 3) (ZMod 3) := 1
    ∃ (hli : LinearIndependent (ZMod 3) A.row) (hrank : 2 ≤ (A * Aᵀ).rank)
      (B : Matrix (Fin 3) (Fin 3) (ZMod 3)),
      findPlaneH A 0 1 (by decide) hli hrank = some B ∧
      B.generatedBy = A.generatedBy ∧ LinearIndependent (ZMod 3) B.row ∧
      IsHyperbolicPlane (Submodule.span (ZMod 3) {B.row 0, B.row 1}) ∧
      quadraticChar (ZMod 3)
        (FiniteField.conicDiscr (B.row 0 ⬝ᵥ B.row 0) (2 * (B.row 0 ⬝ᵥ B.row 1))
          (B.row 1 ⬝ᵥ B.row 1)) = 1 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩; dsimp only
  let A : Matrix (Fin 3) (Fin 3) (ZMod 3) := 1
  have hli := linearIndependent_one_row 3 (ZMod 3)
  have hrank : 2 ≤ (A * Aᵀ).rank := by simp [A, Matrix.rank_one, Fintype.card_fin]
  have hlem := lem_algo_findplane_hyper A 0 1 (by decide) hli hrank
  have hnot_none : ¬ (findPlaneH A 0 1 (by decide) hli hrank).isNone := by
    rw [hlem.1]; intro h
    have hLCD : A.generatedBy.IsLCD :=
      (Matrix.generatedBy_isLCD_iff_isUnit_mul_transpose hli).mpr (by simp)
    have hc := h.1
    rw [hLCD.euclideanHull_eq_bot, finrank_bot, A.generatedBy_eq_span_rows,
      finrank_span_eq_card hli, Fintype.card_fin] at hc; omega
  obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp (mt Option.isNone_iff_eq_none.mpr hnot_none)
  obtain ⟨hgen, hliB, hhyp, _, hchi⟩ := hlem.2 B hB
  exact ⟨hli, hrank, B, hB, hgen, hliB, hhyp, hchi⟩

theorem witness_findPlane_and_findPlaneH_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    let A : Matrix (Fin 2) (Fin 3) (ZMod 5) := ![![1, 2, 0], ![1, 3, 0]]
    ∃ (hli : LinearIndependent (ZMod 5) A.row) (hrank : 2 ≤ (A * Aᵀ).rank)
      (B : Matrix (Fin 2) (Fin 3) (ZMod 5)),
      IsRegularPlane
        (Submodule.span (ZMod 5)
          {(findPlane A 0 1 (by decide) hrank).row 0,
           (findPlane A 0 1 (by decide) hrank).row 1}) ∧
      findPlaneH A 0 1 (by decide) hli hrank = some B ∧
      IsHyperbolicPlane (Submodule.span (ZMod 5) {B.row 0, B.row 1}) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩; dsimp only
  let A : Matrix (Fin 2) (Fin 3) (ZMod 5) := ![![1, 2, 0], ![1, 3, 0]]
  have hG : A * Aᵀ = ![![0, 2], ![2, 0]] := by ext i j; fin_cases i <;> fin_cases j <;> decide
  obtain ⟨hli, hLCD⟩ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD A).mp
    (by rw [hG]; decide)
  have hrank : 2 ≤ (A * Aᵀ).rank := by
    rw [Matrix.rank_mul_transpose_eq_sub_hullDim_generatedBy hli, hLCD.hullDim_eq_zero,
      Nat.sub_zero, A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
  have hlem := lem_algo_findplane_hyper A 0 1 (by decide) hli hrank
  have hchi : A.generatedBy.euclideanSquareClass = 1 := by
    rw [← Submodule.quadraticChar_det_mul_transpose_eq_euclideanSquareClass hLCD rfl hli, hG]
    decide
  have hnot_none : ¬ (findPlaneH A 0 1 (by decide) hli hrank).isNone := by
    rw [hlem.1]; exact fun h ↦ h.2 (hchi.trans (by decide : (1 : ℤ) = quadraticChar (ZMod 5) (-1)))
  obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.mp (mt Option.isNone_iff_eq_none.mpr hnot_none)
  exact ⟨hli, hrank, B, isRegularPlane_findPlane_span_pair A 0 1 (by decide) hrank, hB,
    (hlem.2 B hB).2.2.1⟩

end ConcreteWitnesses

end Papers.arxiv_2610_08664

end
