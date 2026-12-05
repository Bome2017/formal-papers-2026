module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.MaxProfileTheorem
public import Papers.arxiv_2610_13271.RankOneRigidity
public import PaperLib.Analysis.Matrix.SchattenNorm
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix Max-Phase Classification, Concrete Four Forms, and Consequences

This module formalizes the finite-dimensional and matrix max-phase classification theorems
(`thm:matrix-classification`, `thm:concrete`, `thm:intro-main`), the scalar case $n = 1$
(`rem:scalar-case`), singular-value and rank invariance (`cor:singular-values`), the diagonal
failure of the ordinary line test (`ex:line-test`), and explicit non-vacuity witnesses on
$M_2(\mathbb{C})$ for $p = 1/2$, in Lean with standard Lean axioms.

## Main declarations

* `matrixMaxPhaseKernel`, `IsEvenSignFun`, and `exists_evenSignFun_eq_at_zero`: the matrix
  max-phase kernel, even sign functions taking values in `{-1, 1}`, and arbitrary reassignment at
  `0`.
* `exists_standardSchattenIsometry_of_isMaxPhaseIsometry`,
  `isMaxPhaseIsometry_of_evenSign_linearSurj`,
  `hilbert_finiteDim_maxPhase_classification_iff`, and `matrix_maxPhase_classification_iff`:
  **Theorem 3.1** (`thm:matrix-classification`).
* `coordConjEquiv`, `antiComp_coordConjEquiv_toEuclideanCLM`,
  `standardSchattenIsometry_matrix_fourForms`, `fourForms_isStandardSchattenIsometry`,
  `surjective_realLinear_matrix_schattenIsometry_fourForms`,
  `matrix_concrete_classification_iff`, and `matrix_intro_main_classification_iff`:
  **Theorem 3.2** (`thm:concrete`) and **Theorem 1.1** (`thm:intro-main`).
* `schattenNorm_fin_one`, `linearIsometryEquiv_complex_eq_matrix_mul_or_conj`,
  `matrix_fourForms_induce_linearIsometryEquiv_complex`, and `scalar_case_matrix_maxPhase_iff`:
  **Remark 3.3** (`rem:scalar-case`) for $n = 1$.
* `singularValues_eq_and_rank_eq_of_matrix_maxPhase`: **Corollary 4.1** (`cor:singular-values`).
* `lineTestX`, `lineTestY`, `lineTest_lp_two_norm_and_max_lt_one`, and
  `lineTest_matrix_schattenNorm_and_maxPhase_lt_one`: **Example 4.4** (`ex:line-test`).
* `nonlinearMaxPhaseExample` and `nonlinearMaxPhaseExample_is_surjective_maxPhase_and_nonlinear`:
  explicit nonlinear surjective max-phase isometry witness on $M_2(\mathbb{C})$ at $p = 1/2$.

## Source correspondence

* Theorem 1.1 (`thm:intro-main`, `eq:maxidentity-intro`, `eq:main-form-intro`):
  `matrix_intro_main_classification_iff`.
* Theorem 3.1 (`thm:matrix-classification`, `eq:abstract-classification`):
  `exists_standardSchattenIsometry_of_isMaxPhaseIsometry`,
  `isMaxPhaseIsometry_of_evenSign_linearSurj`,
  `hilbert_finiteDim_maxPhase_classification_iff`, `matrix_maxPhase_classification_iff`.
* Theorem 3.2 (`thm:concrete`, `eq:fourforms`):
  `standardSchattenIsometry_matrix_fourForms`,
  `surjective_realLinear_matrix_schattenIsometry_fourForms`,
  `matrix_concrete_classification_iff`.
* Remark 3.3 (`rem:scalar-case`):
  `linearIsometryEquiv_complex_eq_matrix_mul_or_conj`, `scalar_case_matrix_maxPhase_iff`.
* Corollary 4.1 (`cor:singular-values`):
  `singularValues_eq_and_rank_eq_of_matrix_maxPhase`.
* Example 4.4 (`ex:line-test`):
  `lineTest_lp_two_norm_and_max_lt_one`, `lineTest_matrix_schattenNorm_and_maxPhase_lt_one`.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace Matrix

namespace Papers.arxiv_2610_13271

/-! ### Section 1: Matrix Max-Phase Kernel and Even Sign Functions -/

section KernelAndSigns

/-- The **max-phase kernel**
`\mathfrak{M}_p(A, B) = \max\{\|A + B\|_p, \|A - B\|_p\}` on square complex matrices. -/
def matrixMaxPhaseKernel (p : ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  max (Matrix.schattenNorm p (A + B)) (Matrix.schattenNorm p (A - B))

/-- Definitional unfolding of `matrixMaxPhaseKernel`. -/
theorem matrixMaxPhaseKernel_def (p : ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixMaxPhaseKernel p A B =
      max (Matrix.schattenNorm p (A + B)) (Matrix.schattenNorm p (A - B)) := by
  rw [matrixMaxPhaseKernel]

theorem matrixMaxPhaseKernel_nonneg (p : ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ matrixMaxPhaseKernel p A B := by
  rw [matrixMaxPhaseKernel_def]
  exact le_max_of_le_left (Matrix.schattenNorm_nonneg p (A + B))

theorem matrixMaxPhaseKernel_symm (p : ℝ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixMaxPhaseKernel p A B = matrixMaxPhaseKernel p B A := by
  rw [matrixMaxPhaseKernel_def, matrixMaxPhaseKernel_def, add_comm]
  congr 1
  let u : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨-1, by rw [Matrix.mem_unitaryGroup_iff]; simp⟩
  have hsub : A - B = (u : Matrix (Fin n) (Fin n) ℂ) * (B - A) := by
    simp [u, sub_eq_add_neg]
  rw [hsub, Matrix.schattenNorm_unitary_mul]

/-- Bridge equating `matrixMaxPhaseKernel` with `maxPhaseKernel` via `matrixToSchatten`. -/
theorem matrixMaxPhaseKernel_eq_maxPhaseKernel {p : ℝ} (hp : 0 < p) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixMaxPhaseKernel p A B =
      maxPhaseKernel p (matrixToSchatten hp A) (matrixToSchatten hp B) := by
  rw [matrixMaxPhaseKernel_def, maxPhaseKernel_matrixToSchatten]

/-- Predicate expressing that `ε : α → ℝ` is an even sign function taking values in `{-1, 1}`. -/
def IsEvenSignFun {α : Type*} [Neg α] (ε : α → ℝ) : Prop :=
  (∀ x, ε x = 1 ∨ ε x = -1) ∧ (∀ x, ε (-x) = ε x)

/-- Definitional unfolding of `IsEvenSignFun`. -/
theorem isEvenSignFun_def {α : Type*} [Neg α] (ε : α → ℝ) :
    IsEvenSignFun ε ↔ (∀ x, ε x = 1 ∨ ε x = -1) ∧ (∀ x, ε (-x) = ε x) := by
  rw [IsEvenSignFun]

@[simp]
theorem isEvenSignFun_iff {α : Type*} [Neg α] {ε : α → ℝ} :
    IsEvenSignFun ε ↔ (∀ x, ε x = 1 ∨ ε x = -1) ∧ (∀ x, ε (-x) = ε x) :=
  isEvenSignFun_def ε

theorem IsEvenSignFun.val {α : Type*} [Neg α] {ε : α → ℝ} (hε : IsEvenSignFun ε) (x : α) :
    ε x = 1 ∨ ε x = -1 :=
  (isEvenSignFun_iff.mp hε).1 x

theorem IsEvenSignFun.neg {α : Type*} [Neg α] {ε : α → ℝ} (hε : IsEvenSignFun ε) (x : α) :
    ε (-x) = ε x :=
  (isEvenSignFun_iff.mp hε).2 x

/-- An even sign function may be prescribed arbitrarily at `0` in `{-1, 1}` while remaining even
and unchanged away from `0`. -/
theorem exists_evenSignFun_eq_at_zero {α : Type*} [AddGroup α]
    {ε : α → ℝ} (hε : IsEvenSignFun ε) {c₀ : ℝ} (hc₀ : c₀ = 1 ∨ c₀ = -1) :
    ∃ ε' : α → ℝ, IsEvenSignFun ε' ∧ ε' 0 = c₀ ∧ ∀ x, x ≠ 0 → ε' x = ε x := by
  classical
  let ε' : α → ℝ := fun x ↦ if x = 0 then c₀ else ε x
  refine ⟨ε', isEvenSignFun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simpa [ε', hx] using hc₀
    · simpa [ε', hx] using hε.val x
  · intro x
    by_cases hx : x = 0
    · simp [ε', hx]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      simp [ε', hx, hnx, hε.neg x]
  · simp [ε']
  · intro x hx
    simp [ε', hx]

end KernelAndSigns

/-! ### Section 2: Abstract Classification Theorem (`thm:matrix-classification`) -/

section AbstractClassification

/-- **Theorem 3.1 (forward direction, Hilbert-space form)** (`thm:matrix-classification`): for
`0 < p < 1` and finite-dimensional `H` with `2 ≤ Module.finrank ℂ H`, every surjective max-phase
isometry `f : SchattenClass p H → SchattenClass p H` factors as `f A = ε A • T A` for a standard
real-linear Schatten isometry `T` and an even sign function `ε`. -/
theorem exists_standardSchattenIsometry_of_isMaxPhaseIsometry {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (hdim : 2 ≤ Module.finrank ℂ H)
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) :
    ∃ T : SchattenClass p H → SchattenClass p H,
      IsStandardSchattenIsometry T ∧
      ∃ ε : SchattenClass p H → ℝ,
        IsEvenSignFun ε ∧ ∀ A : SchattenClass p H, f A = ε A • T A := by
  classical
  have hrank : 2 ≤ Module.rank ℂ H := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdim
  obtain ⟨T, hT_std, _, hT_act⟩ :=
    prop_rankone_rigidity_ofHasFiniteRange hp0 hp1 hrank hf hsurj
  let Tequiv : SchattenClass p H ≃ₗ[ℝ] SchattenClass p H := hT_std.linearEquiv
  have hT_pm : ∀ A : SchattenClass p H, f A = T A ∨ f A = -T A := by
    intro A
    let B : SchattenClass p H := Tequiv.symm (f A)
    have hTB : T B = f A := by
      simpa [Tequiv, B, hT_std.coe_linearEquiv] using Tequiv.apply_symm_apply (f A)
    have hprof : ∀ (t : ℝ) (e : SchattenClass p H), e.op ∈ Umin H →
        maxPhaseKernel p A (t • e) = maxPhaseKernel p B (t • e) := by
      intro t e he
      have hte : (t : ℂ) • e = t • e := SchattenClass.ext (by simp)
      have hact_te : f (t • e) = T (t • e) ∨ f (t • e) = -T (t • e) := by
        simpa only [hte] using hT_act (t : ℂ) e he
      have hfA_eq : maxPhaseKernel p A (t • e) = maxPhaseKernel p (f A) (f (t • e)) :=
        (isMaxPhaseIsometry_iff.mp hf A (t • e)).symm
      have hT_iso : maxPhaseKernel p B (t • e) = maxPhaseKernel p (T B) (T (t • e)) :=
        (isMaxPhaseIsometry_iff.mp hT_std.isMaxPhaseIsometry B (t • e)).symm
      rw [hfA_eq, hT_iso, hTB]
      rcases hact_te with h | h
      · rw [h]
      · rw [h, maxPhaseKernel_neg_right]
    rcases eq_or_eq_neg_of_maxPhaseKernel_Umin_eq hp0 hp1 hprof with hBA | hBA
    · left
      rw [← hTB, hBA]
    · right
      rw [← hTB, hBA, hT_std.map_neg]
  let ε : SchattenClass p H → ℝ := fun A ↦ if f A = T A then 1 else -1
  have hε_val (A : SchattenClass p H) : ε A = 1 ∨ ε A = -1 := by
    dsimp [ε]
    split_ifs <;> simp
  have hf_eq (A : SchattenClass p H) : f A = ε A • T A := by
    dsimp [ε]
    split_ifs with h
    · simpa using h
    · rcases hT_pm A with h' | h'
      · exact (h h').elim
      · simp [h']
  have hε_even (A : SchattenClass p H) : ε (-A) = ε A := by
    by_cases hA0 : A = 0
    · subst hA0
      simp
    by_contra hne
    have hTA0 : T A ≠ 0 := by
      intro h0
      exact hA0 (hT_std.bijective.injective (h0.trans hT_std.map_zero.symm))
    have hneg_val : ε (-A) = -ε A := by
      rcases hε_val (-A) with h1 | h1 <;> rcases hε_val A with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · linarith
      · linarith
      · exact (hne (h1.trans h2.symm)).elim
    have hf_neg_eq : f (-A) = f A := by
      rw [hf_eq (-A), hf_eq A, hT_std.map_neg, hneg_val, neg_smul, smul_neg, neg_neg]
    obtain ⟨X, hX⟩ := hsurj (-f A)
    have hTX_eq : T X = T A ∨ T X = T (-A) := by
      rcases hT_pm X with hXt | hXt <;> rcases hε_val A with hA1 | hA1
      · right
        rw [← hXt, hX, hf_eq A, hA1, one_smul, hT_std.map_neg]
      · left
        rw [← hXt, hX, hf_eq A, hA1, neg_one_smul, neg_neg]
      · left
        have h' : -T X = -T A := by simpa [hf_eq A, hA1] using hXt.symm.trans hX
        exact neg_inj.mp h'
      · right
        have h' : -T X = T A := by simpa [hf_eq A, hA1] using hXt.symm.trans hX
        rw [hT_std.map_neg]
        exact neg_eq_iff_eq_neg.mp h'
    have hX_eq : X = A ∨ X = -A :=
      hTX_eq.imp (fun h ↦ hT_std.bijective.injective h)
        (fun h ↦ hT_std.bijective.injective h)
    have hfX_eq : f X = f A := by
      rcases hX_eq with rfl | rfl
      · rfl
      · exact hf_neg_eq
    have hfA_zero : f A = 0 := by
      have h2 : (2 : ℝ) • f A = 0 := by
        calc (2 : ℝ) • f A = f A + f A := two_smul ℝ (f A)
          _ = f A + f X := by rw [hfX_eq]
          _ = f A + -f A := by rw [hX]
          _ = 0 := add_neg_cancel (f A)
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hTA_zero : T A = 0 := by
      rw [hf_eq A] at hfA_zero
      rcases hε_val A with h1 | h1
      · simpa [h1] using hfA_zero
      · simpa [h1] using hfA_zero
    exact hTA0 hTA_zero
  exact ⟨T, hT_std, ε, isEvenSignFun_iff.mpr ⟨hε_val, hε_even⟩, hf_eq⟩

/-- **Theorem 3.1 (converse direction)**: for any surjective `ℝ`-linear `schattenQuasiNorm`-isometry
`T` and any even sign function `ε`, every map `f` satisfying `f A = ε A • T A` is a surjective
max-phase isometry. -/
theorem isMaxPhaseIsometry_of_evenSign_linearSurj {p : ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : SchattenClass p H →ₗ[ℝ] SchattenClass p H}
    (hT_surj : Function.Surjective T)
    (hT_norm : ∀ A, schattenQuasiNorm (T A) = schattenQuasiNorm A)
    {ε : SchattenClass p H → ℝ} (hε : IsEvenSignFun ε)
    {f : SchattenClass p H → SchattenClass p H} (hf : ∀ A, f A = ε A • T A) :
    IsMaxPhaseIsometry p f ∧ Function.Surjective f := by
  refine ⟨isMaxPhaseIsometry_iff.mpr fun A B ↦ ?_, fun C ↦ ?_⟩
  · rw [maxPhaseKernel_def, maxPhaseKernel_def, hf A, hf B]
    rcases hε.val A with hA | hA <;> rcases hε.val B with hB | hB
    · simp only [hA, hB, one_smul, ← map_add, ← map_sub, hT_norm]
    · simp only [hA, hB, one_smul, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg,
        ← map_add, ← map_sub, hT_norm, max_comm]
    · simp only [hA, hB, one_smul, neg_one_smul]
      rw [show -T A + T B = -(T (A - B)) by rw [map_sub]; abel,
        show -T A - T B = -(T (A + B)) by rw [map_add]; abel,
        schattenQuasiNorm_neg, schattenQuasiNorm_neg, hT_norm, hT_norm, max_comm]
    · simp only [hA, hB, neg_one_smul]
      rw [show -T A + -T B = -(T (A + B)) by rw [map_add]; abel,
        show -T A - -T B = -(T (A - B)) by rw [map_sub]; abel,
        schattenQuasiNorm_neg, schattenQuasiNorm_neg, hT_norm, hT_norm]
  · obtain ⟨A, hTA⟩ := hT_surj C
    rcases hε.val A with hA | hA
    · exact ⟨A, by rw [hf A, hA, one_smul, hTA]⟩
    · exact ⟨-A, by rw [hf (-A), hε.neg A, hA, neg_one_smul, map_neg, neg_neg, hTA]⟩

/-- **Theorem 3.1 (Hilbert-space `iff` form)** (`thm:matrix-classification`): for `0 < p < 1` and
finite-dimensional `H` with `2 ≤ Module.finrank ℂ H`, `f` is a surjective max-phase isometry if
and only if `f A = ε A • T A` for a surjective `ℝ`-linear Schatten isometry `T` and an even sign
function `ε`. -/
theorem hilbert_finiteDim_maxPhase_classification_iff {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (hdim : 2 ≤ Module.finrank ℂ H)
    (f : SchattenClass p H → SchattenClass p H) :
    (IsMaxPhaseIsometry p f ∧ Function.Surjective f) ↔
      ∃ T : SchattenClass p H →ₗ[ℝ] SchattenClass p H,
        Function.Surjective T ∧
        (∀ A, schattenQuasiNorm (T A) = schattenQuasiNorm A) ∧
        ∃ ε : SchattenClass p H → ℝ,
          IsEvenSignFun ε ∧ ∀ A, f A = ε A • T A := by
  constructor
  · rintro ⟨hf, hsurj⟩
    obtain ⟨T₀, hT₀_std, ε, hε, hf_eq⟩ :=
      exists_standardSchattenIsometry_of_isMaxPhaseIsometry hp0 hp1 hdim hf hsurj
    let T : SchattenClass p H →ₗ[ℝ] SchattenClass p H := hT₀_std.linearEquiv.toLinearMap
    refine ⟨T, ?_, ?_, ε, hε, ?_⟩
    · intro Y
      obtain ⟨X, hX⟩ := hT₀_std.bijective.surjective Y
      exact ⟨X, by simpa [T, hT₀_std.coe_linearEquiv] using hX⟩
    · intro A
      simpa [T, hT₀_std.coe_linearEquiv] using hT₀_std.norm_map A
    · intro A
      simpa [T, hT₀_std.coe_linearEquiv] using hf_eq A
  · rintro ⟨T, hT_surj, hT_norm, ε, hε, hf_eq⟩
    exact isMaxPhaseIsometry_of_evenSign_linearSurj hT_surj hT_norm hε hf_eq

/-- **Theorem 3.1 (matrix `iff` form)** (`thm:matrix-classification`): for `0 < p < 1` and
`2 ≤ n`, a map `f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ` is a surjective
max-phase isometry if and only if `f A = ε A • T A` for a surjective `ℝ`-linear
`Matrix.schattenNorm p`-isometry `T` and an even sign function `ε`. -/
theorem matrix_maxPhase_classification_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 2 ≤ n) (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :
    (Function.Surjective f ∧
      ∀ A B, matrixMaxPhaseKernel p (f A) (f B) = matrixMaxPhaseKernel p A B) ↔
      ∃ T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ,
        Function.Surjective T ∧
        (∀ A, Matrix.schattenNorm p (T A) = Matrix.schattenNorm p A) ∧
        ∃ ε : Matrix (Fin n) (Fin n) ℂ → ℝ,
          IsEvenSignFun ε ∧ ∀ A, f A = ε A • T A := by
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] SchattenClass p (EuclideanSpace ℂ (Fin n)) :=
    (matrixToSchattenEquiv hp0 (n := n)).restrictScalars ℝ
  have he_app (M : Matrix (Fin n) (Fin n) ℂ) : e M = matrixToSchatten hp0 M := by
    simp [e]
  have he_symm_app (X : SchattenClass p (EuclideanSpace ℂ (Fin n))) :
      e.symm X = (matrixToSchattenEquiv hp0).symm X := rfl
  have hx_coe (X : SchattenClass p (EuclideanSpace ℂ (Fin n))) :
      matrixToSchatten hp0 (e.symm X) = X := by
    rw [← he_app, e.apply_symm_apply]
  have hnorm_symm (Y : SchattenClass p (EuclideanSpace ℂ (Fin n))) :
      Matrix.schattenNorm p (e.symm Y) = schattenQuasiNorm Y := by
    rw [← schattenQuasiNorm_matrixToSchatten hp0, hx_coe]
  let g : SchattenClass p (EuclideanSpace ℂ (Fin n)) →
      SchattenClass p (EuclideanSpace ℂ (Fin n)) := fun X ↦ e (f (e.symm X))
  have hg_iso : IsMaxPhaseIsometry p g ↔
      ∀ A B, matrixMaxPhaseKernel p (f A) (f B) = matrixMaxPhaseKernel p A B := by
    rw [isMaxPhaseIsometry_iff]
    refine ⟨fun h A B ↦ ?_, fun h X Y ↦ ?_⟩
    · have h' := h (e A) (e B)
      have hgA : g (e A) = matrixToSchatten hp0 (f A) := by
        dsimp only [g]
        rw [e.symm_apply_apply, he_app]
      have hgB : g (e B) = matrixToSchatten hp0 (f B) := by
        dsimp only [g]
        rw [e.symm_apply_apply, he_app]
      rw [matrixMaxPhaseKernel_eq_maxPhaseKernel hp0, matrixMaxPhaseKernel_eq_maxPhaseKernel hp0,
        ← hgA, ← hgB, ← he_app A, ← he_app B]
      exact h'
    · have h' := h (e.symm X) (e.symm Y)
      rw [matrixMaxPhaseKernel_eq_maxPhaseKernel hp0, matrixMaxPhaseKernel_eq_maxPhaseKernel hp0,
        hx_coe X, hx_coe Y, ← he_app (f (e.symm X)), ← he_app (f (e.symm Y))] at h'
      exact h'
  have hg_surj : Function.Surjective g ↔ Function.Surjective f := by
    refine ⟨fun hg Y ↦ ?_, fun hf Y ↦ ?_⟩
    · obtain ⟨X, hX⟩ := hg (e Y)
      exact ⟨e.symm X, e.injective (by simpa [g] using hX)⟩
    · obtain ⟨A, hA⟩ := hf (e.symm Y)
      exact ⟨e A, by simp [g, hA]⟩
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  have hclass : (Function.Surjective g ∧ IsMaxPhaseIsometry p g) ↔
      ∃ T : SchattenClass p (EuclideanSpace ℂ (Fin n)) →ₗ[ℝ]
          SchattenClass p (EuclideanSpace ℂ (Fin n)),
        Function.Surjective T ∧
        (∀ A, schattenQuasiNorm (T A) = schattenQuasiNorm A) ∧
        ∃ ε : SchattenClass p (EuclideanSpace ℂ (Fin n)) → ℝ,
          IsEvenSignFun ε ∧ ∀ A, g A = ε A • T A := by
    rw [and_comm]
    exact hilbert_finiteDim_maxPhase_classification_iff hp0 hp1 hdim g
  rw [hg_surj, hg_iso] at hclass
  refine hclass.trans ⟨?_, ?_⟩
  · rintro ⟨T_S, hT_surj, hT_norm, ε_S, hε_S, hg_eq⟩
    let T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      e.symm.toLinearMap ∘ₗ T_S ∘ₗ e.toLinearMap
    let ε : Matrix (Fin n) (Fin n) ℂ → ℝ := fun A ↦ ε_S (e A)
    refine ⟨T, fun B ↦ ?_, fun A ↦ ?_, ε,
      isEvenSignFun_iff.mpr
        ⟨fun A ↦ hε_S.val (e A), fun A ↦ by simpa [ε, map_neg] using hε_S.neg (e A)⟩,
      fun A ↦ ?_⟩
    · obtain ⟨X, hX⟩ := hT_surj (e B)
      exact ⟨e.symm X, by simp [T, hX]⟩
    · change Matrix.schattenNorm p (e.symm (T_S (e A))) = Matrix.schattenNorm p A
      rw [hnorm_symm, hT_norm (e A), he_app, schattenQuasiNorm_matrixToSchatten]
    · have h' := congrArg e.symm (hg_eq (e A))
      simpa [g, T, ε] using h'
  · rintro ⟨T, hT_surj, hT_norm, ε, hε, hf_eq⟩
    let T_S : SchattenClass p (EuclideanSpace ℂ (Fin n)) →ₗ[ℝ]
        SchattenClass p (EuclideanSpace ℂ (Fin n)) :=
      e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap
    let ε_S : SchattenClass p (EuclideanSpace ℂ (Fin n)) → ℝ := fun X ↦ ε (e.symm X)
    refine ⟨T_S, fun Y ↦ ?_, fun X ↦ ?_, ε_S,
      isEvenSignFun_iff.mpr ⟨fun X ↦ hε.val (e.symm X), fun X ↦ by
        simpa [ε_S, map_neg] using hε.neg (e.symm X)⟩,
      fun X ↦ ?_⟩
    · obtain ⟨A, hA⟩ := hT_surj (e.symm Y)
      exact ⟨e A, by simp [T_S, hA]⟩
    · change schattenQuasiNorm (e (T (e.symm X))) = schattenQuasiNorm X
      rw [he_app, schattenQuasiNorm_matrixToSchatten, hT_norm, hnorm_symm]
    · simp only [g, T_S, ε_S, LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_smul, hf_eq]

end AbstractClassification

/-! ### Section 3: Concrete Four-Form Classification (`thm:concrete`, `thm:intro-main`) -/

section ConcreteFourForms

/-- Coordinatewise complex conjugation as an antiunitary equivalence on
`EuclideanSpace ℂ (Fin n)`. -/
def coordConjEquiv (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 (star x.ofLp)
  invFun x := WithLp.toLp 2 (star x.ofLp)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp

/-- Definitional expansion of `coordConjEquiv`. -/
theorem coordConjEquiv_def (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    coordConjEquiv n x = WithLp.toLp 2 (star x.ofLp) := by
  rw [coordConjEquiv]
  rfl

@[simp]
theorem coordConjEquiv_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    coordConjEquiv n x = WithLp.toLp 2 (star x.ofLp) :=
  coordConjEquiv_def n x

@[simp]
theorem coordConjEquiv_symm_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    (coordConjEquiv n).symm x = WithLp.toLp 2 (star x.ofLp) := by
  rw [coordConjEquiv]
  rfl

/-- Conjugating `Matrix.toEuclideanCLM A` by `coordConjEquiv n` yields `Matrix.toEuclideanCLM`
of the entrywise conjugate matrix `A.map star`. -/
theorem antiComp_coordConjEquiv_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    antiComp (coordConjEquiv n) (coordConjEquiv n) (Matrix.toEuclideanCLM (𝕜 := ℂ) A) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map star) := by
  ext x i
  rw [antiComp_apply, coordConjEquiv_apply, PiLp.toLp_apply, Pi.star_apply,
    Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [star_mul, mul_comm]

/-- Entrywise conjugation of the conjugate transpose equals the transpose. -/
theorem conjTranspose_map_star {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (Aᴴ).map star = Aᵀ := by
  ext i j
  simp

private lemma toCLM_unitaryGroup_toLinearIsometryEquiv {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (Matrix.UnitaryGroup.toLinearIsometryEquiv U :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change Matrix.UnitaryGroup.toLinearIsometryEquiv U x =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ) x
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rfl

private lemma toCLM_unitaryGroup_toLinearIsometryEquiv_symm {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).symm :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change (Matrix.UnitaryGroup.toLinearIsometryEquiv U).symm x =
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) x
  rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply]
  rfl

private lemma linearIsometryEquiv_toCLM_eq_unitary {n : ℕ}
    (U_eq : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      (U_eq : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ) ∧
      (U_eq.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨U, hU⟩ :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin n) (𝕜 := ℂ) U_eq
  refine ⟨U, ?_, ?_⟩
  · rw [← hU]
    exact toCLM_unitaryGroup_toLinearIsometryEquiv U
  · rw [← hU]
    exact toCLM_unitaryGroup_toLinearIsometryEquiv_symm U

private def unitaryPartOfAntiunitary {n : ℕ}
    (U_anti : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := U_anti (coordConjEquiv n x)
  invFun x := coordConjEquiv n (U_anti.symm x)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' c x := by
    rw [map_smulₛₗ, map_smulₛₗ]
    simp
  norm_map' x := by
    dsimp
    rw [U_anti.norm_map, (coordConjEquiv n).norm_map]

private def antiunitaryOfUnitary {n : ℕ}
    (W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := W (coordConjEquiv n x)
  invFun x := coordConjEquiv n (W.symm x)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' c x := by
    rw [(coordConjEquiv n).map_smulₛₗ, W.map_smul]
  norm_map' x := by
    dsimp
    rw [W.norm_map, (coordConjEquiv n).norm_map]

private lemma antiComp_antiunitary_eq {n : ℕ}
    (U_anti V_anti : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n))
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    antiComp U_anti V_anti B =
      (unitaryPartOfAntiunitary U_anti :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
        antiComp (coordConjEquiv n) (coordConjEquiv n) B ∘L
        ((unitaryPartOfAntiunitary V_anti).symm :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [antiComp_apply, ContinuousLinearMap.comp_apply]
  change U_anti (B (V_anti.symm x)) =
    U_anti (coordConjEquiv n (coordConjEquiv n
      (B ((coordConjEquiv n).symm (coordConjEquiv n (V_anti.symm x))))))
  simp

private lemma antiComp_antiunitaryOfUnitary_eq {n : ℕ}
    (U_eq V_eq : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    antiComp (antiunitaryOfUnitary U_eq) (antiunitaryOfUnitary V_eq) B =
      (U_eq : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
        antiComp (coordConjEquiv n) (coordConjEquiv n) B ∘L
        (V_eq.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rfl

private lemma neg_mem_unitaryGroup {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    -(U : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp

/-- Every standard real-linear Schatten isometry on `SchattenClass p (EuclideanSpace ℂ (Fin n))`
(`0 < p`) transports via `matrixToSchattenEquiv` to one of the four concrete matrix forms. -/
theorem standardSchattenIsometry_matrix_fourForms {p : ℝ} (hp0 : 0 < p) {n : ℕ}
    {T : SchattenClass p (EuclideanSpace ℂ (Fin n)) →
      SchattenClass p (EuclideanSpace ℂ (Fin n))}
    (hT : IsStandardSchattenIsometry T) :
    let Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
      fun A ↦ (matrixToSchattenEquiv hp0).symm (T (matrixToSchatten hp0 A))
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, Φ A = (U : Matrix _ _ ℂ) * A * (V : Matrix _ _ ℂ)) ∨
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) ∨
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, Φ A = (U : Matrix _ _ ℂ) * A.map star * (V : Matrix _ _ ℂ)) ∨
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᴴ * (V : Matrix _ _ ℂ)) := by
  intro Φ
  have hΦ_eq {A B : Matrix (Fin n) (Fin n) ℂ}
      (h : (T (matrixToSchatten hp0 A)).op = Matrix.toEuclideanCLM (𝕜 := ℂ) B) : Φ A = B := by
    simp [Φ, matrixToSchattenEquiv_symm_apply, h]
  rcases isStandardSchattenIsometry_iff.mp hT with
    ⟨U_eq, V_eq, rfl⟩ | ⟨U_a, V_a, rfl⟩ | ⟨U_a, V_a, rfl⟩ | ⟨U_eq, V_eq, rfl⟩
  · obtain ⟨U, hU, _⟩ := linearIsometryEquiv_toCLM_eq_unitary U_eq
    obtain ⟨V₀, _, hV⟩ := linearIsometryEquiv_toCLM_eq_unitary V_eq
    refine Or.inl ⟨U, V₀⁻¹, fun A ↦ hΦ_eq ?_⟩
    rw [op_stdUnitaryMap, op_matrixToSchatten, hU, hV,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc]
  · obtain ⟨U, hU, _⟩ := linearIsometryEquiv_toCLM_eq_unitary (unitaryPartOfAntiunitary U_a)
    obtain ⟨V₀, _, hV⟩ := linearIsometryEquiv_toCLM_eq_unitary (unitaryPartOfAntiunitary V_a)
    refine Or.inr (Or.inl ⟨U, V₀⁻¹, fun A ↦ hΦ_eq ?_⟩)
    rw [op_stdAntiunitaryAdjMap, op_matrixToSchatten, Matrix.adjoint_toEuclideanCLM,
      antiComp_antiunitary_eq, antiComp_coordConjEquiv_toEuclideanCLM, conjTranspose_map_star,
      hU, hV, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc]
  · obtain ⟨U, hU, _⟩ := linearIsometryEquiv_toCLM_eq_unitary (unitaryPartOfAntiunitary U_a)
    obtain ⟨V₀, _, hV⟩ := linearIsometryEquiv_toCLM_eq_unitary (unitaryPartOfAntiunitary V_a)
    refine Or.inr (Or.inr (Or.inl ⟨U, V₀⁻¹, fun A ↦ hΦ_eq ?_⟩))
    rw [op_stdAntiunitaryMap, op_matrixToSchatten, antiComp_antiunitary_eq,
      antiComp_coordConjEquiv_toEuclideanCLM, hU, hV,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc]
  · obtain ⟨U, hU, _⟩ := linearIsometryEquiv_toCLM_eq_unitary U_eq
    obtain ⟨V₀, _, hV⟩ := linearIsometryEquiv_toCLM_eq_unitary V_eq
    refine Or.inr (Or.inr (Or.inr ⟨U, V₀⁻¹, fun A ↦ hΦ_eq ?_⟩))
    rw [op_stdUnitaryAdjMap, op_matrixToSchatten, Matrix.adjoint_toEuclideanCLM, hU, hV,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc]

/-- Each of the four concrete matrix forms lifts across `matrixToSchattenEquiv` to a standard
real-linear Schatten isometry on `SchattenClass p (EuclideanSpace ℂ (Fin n))`. -/
theorem fourForms_isStandardSchattenIsometry {p : ℝ} (hp0 : 0 < p) {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hΦ : (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * A * (V : Matrix _ _ ℂ)) ∨
      (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) ∨
      (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * A.map star * (V : Matrix _ _ ℂ)) ∨
      (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᴴ * (V : Matrix _ _ ℂ))) :
    IsStandardSchattenIsometry
      (fun X : SchattenClass p (EuclideanSpace ℂ (Fin n)) ↦
        matrixToSchatten hp0 (Φ ((matrixToSchattenEquiv hp0).symm X))) := by
  have toStd {T : SchattenClass p (EuclideanSpace ℂ (Fin n)) →
      SchattenClass p (EuclideanSpace ℂ (Fin n))} (hT : IsStandardSchattenIsometry T)
      (hmatch : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        (T (matrixToSchatten hp0 A)).op = Matrix.toEuclideanCLM (𝕜 := ℂ) (Φ A)) :
      IsStandardSchattenIsometry
        (fun X : SchattenClass p (EuclideanSpace ℂ (Fin n)) ↦
          matrixToSchatten hp0 (Φ ((matrixToSchattenEquiv hp0).symm X))) := by
    have hfun : (fun X : SchattenClass p (EuclideanSpace ℂ (Fin n)) ↦
        matrixToSchatten hp0 (Φ ((matrixToSchattenEquiv hp0).symm X))) = T := by
      funext X
      apply SchattenClass.ext
      rw [op_matrixToSchatten, ← hmatch, ← matrixToSchattenEquiv_apply hp0,
        (matrixToSchattenEquiv hp0).apply_symm_apply]
    rwa [hfun]
  rcases hΦ with ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩
  · let U_eq := Matrix.UnitaryGroup.toLinearIsometryEquiv U
    let V_eq := Matrix.UnitaryGroup.toLinearIsometryEquiv V⁻¹
    refine toStd (isStandardSchattenIsometry_iff.mpr (Or.inl ⟨U_eq, V_eq, rfl⟩)) fun A ↦ ?_
    rw [op_stdUnitaryMap, op_matrixToSchatten, toCLM_unitaryGroup_toLinearIsometryEquiv,
      toCLM_unitaryGroup_toLinearIsometryEquiv_symm, inv_inv,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc, hΦ A]
  · let U_a := antiunitaryOfUnitary (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
    let V_a := antiunitaryOfUnitary (Matrix.UnitaryGroup.toLinearIsometryEquiv V⁻¹)
    refine toStd (isStandardSchattenIsometry_iff.mpr (Or.inr (Or.inl ⟨U_a, V_a, rfl⟩)))
      fun A ↦ ?_
    rw [op_stdAntiunitaryAdjMap, op_matrixToSchatten, Matrix.adjoint_toEuclideanCLM,
      antiComp_antiunitaryOfUnitary_eq, antiComp_coordConjEquiv_toEuclideanCLM,
      conjTranspose_map_star, toCLM_unitaryGroup_toLinearIsometryEquiv,
      toCLM_unitaryGroup_toLinearIsometryEquiv_symm, inv_inv,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc, hΦ A]
  · let U_a := antiunitaryOfUnitary (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
    let V_a := antiunitaryOfUnitary (Matrix.UnitaryGroup.toLinearIsometryEquiv V⁻¹)
    refine toStd
      (isStandardSchattenIsometry_iff.mpr (Or.inr (Or.inr (Or.inl ⟨U_a, V_a, rfl⟩)))) fun A ↦ ?_
    rw [op_stdAntiunitaryMap, op_matrixToSchatten, antiComp_antiunitaryOfUnitary_eq,
      antiComp_coordConjEquiv_toEuclideanCLM, toCLM_unitaryGroup_toLinearIsometryEquiv,
      toCLM_unitaryGroup_toLinearIsometryEquiv_symm, inv_inv,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc, hΦ A]
  · let U_eq := Matrix.UnitaryGroup.toLinearIsometryEquiv U
    let V_eq := Matrix.UnitaryGroup.toLinearIsometryEquiv V⁻¹
    refine toStd
      (isStandardSchattenIsometry_iff.mpr (Or.inr (Or.inr (Or.inr ⟨U_eq, V_eq, rfl⟩))))
      fun A ↦ ?_
    rw [op_stdUnitaryAdjMap, op_matrixToSchatten, Matrix.adjoint_toEuclideanCLM,
      toCLM_unitaryGroup_toLinearIsometryEquiv,
      toCLM_unitaryGroup_toLinearIsometryEquiv_symm, inv_inv,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, ← Matrix.mul_assoc, hΦ A]

private lemma sign_const_of_add_linear {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Module ℝ β] {T Φ : α → β} {ε : α → ℝ} (hε : IsEvenSignFun ε)
    (hT_eq : ∀ A, T A = ε A • Φ A) (hT_add : ∀ A B, T (A + B) = T A + T B)
    (hΦ_add : ∀ A B, Φ (A + B) = Φ A + Φ B) (hΦ_zero : ∀ A, Φ A = 0 ↔ A = 0) :
    ∀ A B : α, A ≠ 0 → B ≠ 0 → ε A = ε B := by
  intro A B hA0 hB0
  by_cases hAB0 : A + B = 0
  · rw [eq_neg_of_add_eq_zero_right hAB0, hε.neg A]
  · have htwo_zero (M : β) (hM : M + M = 0) : M = 0 :=
      (smul_eq_zero.mp (by rw [two_smul, hM] : (2 : ℝ) • M = 0)).resolve_left (by norm_num)
    have hsum : ε (A + B) • (Φ A + Φ B) = ε A • Φ A + ε B • Φ B := by
      calc ε (A + B) • (Φ A + Φ B)
          = ε (A + B) • Φ (A + B) := by rw [hΦ_add]
        _ = T (A + B) := (hT_eq (A + B)).symm
        _ = T A + T B := hT_add A B
        _ = ε A • Φ A + ε B • Φ B := by rw [hT_eq A, hT_eq B]
    rcases hε.val (A + B) with h1 | h1 <;>
      rcases hε.val A with h2 | h2 <;> rcases hε.val B with h3 | h3
    · exact h2.trans h3.symm
    · exfalso
      rw [h1, h2, h3, one_smul, one_smul, neg_one_smul] at hsum
      exact hB0 ((hΦ_zero B).mp (htwo_zero _ (by
        calc Φ B + Φ B = (Φ A + Φ B) - (Φ A + -Φ B) := by abel
          _ = 0 := by rw [hsum, sub_self])))
    · exfalso
      rw [h1, h2, h3, one_smul, neg_one_smul, one_smul] at hsum
      exact hA0 ((hΦ_zero A).mp (htwo_zero _ (by
        calc Φ A + Φ A = (Φ A + Φ B) - (-Φ A + Φ B) := by abel
          _ = 0 := by rw [hsum, sub_self])))
    · exfalso
      rw [h1, h2, h3, one_smul, neg_one_smul, neg_one_smul] at hsum
      exact hAB0 ((hΦ_zero (A + B)).mp (htwo_zero _ (by
        calc Φ (A + B) + Φ (A + B) = (Φ A + Φ B) - (-Φ A + -Φ B) := by rw [hΦ_add]; abel
          _ = 0 := by rw [hsum, sub_self])))
    · exfalso
      rw [h1, h2, h3, neg_one_smul, one_smul, one_smul] at hsum
      exact hAB0 ((hΦ_zero (A + B)).mp (htwo_zero _ (by
        calc Φ (A + B) + Φ (A + B) = (Φ A + Φ B) - -(Φ A + Φ B) := by rw [hΦ_add]; abel
          _ = 0 := by rw [hsum, sub_self])))
    · exfalso
      rw [h1, h2, h3, neg_one_smul, one_smul, neg_one_smul] at hsum
      exact hA0 ((hΦ_zero A).mp (htwo_zero _ (by
        calc Φ A + Φ A = (Φ A + -Φ B) - -(Φ A + Φ B) := by abel
          _ = 0 := by rw [hsum, sub_self])))
    · exfalso
      rw [h1, h2, h3, neg_one_smul, neg_one_smul, one_smul] at hsum
      exact hB0 ((hΦ_zero B).mp (htwo_zero _ (by
        calc Φ B + Φ B = (-Φ A + Φ B) - -(Φ A + Φ B) := by abel
          _ = 0 := by rw [hsum, sub_self])))
    · exact h2.trans h3.symm

/-- For `0 < p < 1` and `2 ≤ n`, every surjective `ℝ`-linear `Matrix.schattenNorm p`-isometry
on `Matrix (Fin n) (Fin n) ℂ` is itself one of the four concrete matrix forms (`eq:fourforms`). -/
theorem surjective_realLinear_matrix_schattenIsometry_fourForms
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 2 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hT_surj : Function.Surjective T)
    (hT_norm : ∀ A, Matrix.schattenNorm p (T A) = Matrix.schattenNorm p A) :
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, T A = (U : Matrix _ _ ℂ) * A * (V : Matrix _ _ ℂ)) ∨
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, T A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) ∨
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, T A = (U : Matrix _ _ ℂ) * A.map star * (V : Matrix _ _ ℂ)) ∨
    (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ A, T A = (U : Matrix _ _ ℂ) * Aᴴ * (V : Matrix _ _ ℂ)) := by
  let e := matrixToSchattenEquiv hp0 (n := n)
  let f_S : SchattenClass p (EuclideanSpace ℂ (Fin n)) →
      SchattenClass p (EuclideanSpace ℂ (Fin n)) := fun X ↦ e (T (e.symm X))
  have he_app (M : Matrix (Fin n) (Fin n) ℂ) : e M = matrixToSchatten hp0 M := by simp [e]
  have hf_S_iso : IsMaxPhaseIsometry p f_S := by
    rw [isMaxPhaseIsometry_iff]
    intro X Y
    have hnorm (M : Matrix (Fin n) (Fin n) ℂ) :
        schattenQuasiNorm (e M) = Matrix.schattenNorm p M := by
      rw [he_app, schattenQuasiNorm_matrixToSchatten]
    rw [maxPhaseKernel_def, maxPhaseKernel_def]
    have hadd : f_S X + f_S Y = e (T (e.symm (X + Y))) := by simp [f_S]
    have hsub : f_S X - f_S Y = e (T (e.symm (X - Y))) := by simp [f_S]
    rw [hadd, hsub, hnorm, hnorm, hT_norm, hT_norm]
    conv_rhs => rw [← e.apply_symm_apply X, ← e.apply_symm_apply Y,
      ← map_add, ← map_sub, hnorm, hnorm, ← map_add, ← map_sub]
  have hf_S_surj : Function.Surjective f_S := fun Y ↦ by
    obtain ⟨A, hA⟩ := hT_surj (e.symm Y)
    exact ⟨e A, by simp [f_S, hA]⟩
  have hdim : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  obtain ⟨S, hS_std, ε_S, hε_S, hf_eq⟩ :=
    exists_standardSchattenIsometry_of_isMaxPhaseIsometry hp0 hp1 hdim hf_S_iso hf_S_surj
  let Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun A ↦ e.symm (S (e A))
  let ε : Matrix (Fin n) (Fin n) ℂ → ℝ := fun A ↦ ε_S (e A)
  have hΦ_std (A : Matrix (Fin n) (Fin n) ℂ) :
      (matrixToSchattenEquiv hp0).symm (S (matrixToSchatten hp0 A)) = Φ A := by
    dsimp only [Φ, e]
    rw [he_app]
  have hΦ_forms := standardSchattenIsometry_matrix_fourForms hp0 hS_std
  have hε : IsEvenSignFun ε := isEvenSignFun_iff.mpr
    ⟨fun A ↦ hε_S.val (e A), fun A ↦ by simpa [ε, map_neg] using hε_S.neg (e A)⟩
  have hT_eq (A : Matrix (Fin n) (Fin n) ℂ) : T A = ε A • Φ A := by
    have h := congrArg e.symm (hf_eq (e A))
    have hL : e.symm (f_S (e A)) = T A := by simp [f_S]
    have hR : e.symm (ε_S (e A) • S (e A)) = ε A • Φ A := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    exact hL.symm.trans (h.trans hR)
  have hΦ_add (A B : Matrix (Fin n) (Fin n) ℂ) : Φ (A + B) = Φ A + Φ B := by
    simp only [Φ, map_add, hS_std.map_add]
  have hΦ_zero : Φ 0 = 0 := by simp only [Φ, map_zero, hS_std.map_zero]
  have hΦ_inj : Function.Injective Φ := fun A B hAB ↦
    e.injective (hS_std.bijective.injective (e.symm.injective hAB))
  have hΦ_eq_zero (A : Matrix (Fin n) (Fin n) ℂ) : Φ A = 0 ↔ A = 0 :=
    ⟨fun h ↦ hΦ_inj (h.trans hΦ_zero.symm), fun h ↦ h ▸ hΦ_zero⟩
  have hε_const := sign_const_of_add_linear hε hT_eq T.map_add hΦ_add hΦ_eq_zero
  have : NeZero n := ⟨by omega⟩
  have h1_ne : (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M 0 0) h0
    simp at h00
  set δ := ε (1 : Matrix (Fin n) (Fin n) ℂ)
  have hT_const (A : Matrix (Fin n) (Fin n) ℂ) : T A = δ • Φ A := by
    by_cases hA : A = 0
    · subst hA; simp [hΦ_zero]
    · rw [hT_eq A, hε_const A 1 hA h1_ne]
  rcases hε.val (1 : Matrix (Fin n) (Fin n) ℂ) with hδ | hδ
  · have hT_eq_Φ (A : Matrix (Fin n) (Fin n) ℂ) : T A = Φ A := by
      rw [hT_const A, show δ = 1 from hδ, one_smul]
    rcases hΦ_forms with ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩
    · exact Or.inl ⟨U, V, fun A ↦ by dsimp only at hΦ; rw [hT_eq_Φ A, ← hΦ_std A, hΦ A]⟩
    · exact Or.inr (Or.inl ⟨U, V, fun A ↦ by
        dsimp only at hΦ; rw [hT_eq_Φ A, ← hΦ_std A, hΦ A]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨U, V, fun A ↦ by
        dsimp only at hΦ; rw [hT_eq_Φ A, ← hΦ_std A, hΦ A]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨U, V, fun A ↦ by
        dsimp only at hΦ; rw [hT_eq_Φ A, ← hΦ_std A, hΦ A]⟩))
  · have hT_eq_negΦ (A : Matrix (Fin n) (Fin n) ℂ) : T A = -Φ A := by
      rw [hT_const A, show δ = -1 from hδ, neg_one_smul]
    let negU (U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix.unitaryGroup (Fin n) ℂ :=
      ⟨-(U : Matrix (Fin n) (Fin n) ℂ), neg_mem_unitaryGroup U⟩
    have hnegU (U : Matrix.unitaryGroup (Fin n) ℂ) (X V : Matrix (Fin n) (Fin n) ℂ) :
        (negU U : Matrix (Fin n) (Fin n) ℂ) * X * V =
          -((U : Matrix (Fin n) (Fin n) ℂ) * X * V) := by
      change (-(U : Matrix (Fin n) (Fin n) ℂ)) * X * V =
        -((U : Matrix (Fin n) (Fin n) ℂ) * X * V)
      rw [Matrix.neg_mul, Matrix.neg_mul]
    rcases hΦ_forms with ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩ | ⟨U, V, hΦ⟩
    · exact Or.inl ⟨negU U, V, fun A ↦ by
        dsimp only at hΦ; rw [hT_eq_negΦ A, ← hΦ_std A, hΦ A, hnegU]⟩
    · exact Or.inr (Or.inl ⟨negU U, V, fun A ↦ by
        dsimp only at hΦ; rw [hT_eq_negΦ A, ← hΦ_std A, hΦ A, hnegU]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨negU U, V, fun A ↦ by
        dsimp only at hΦ; rw [hT_eq_negΦ A, ← hΦ_std A, hΦ A, hnegU]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨negU U, V, fun A ↦ by
        dsimp only at hΦ; rw [hT_eq_negΦ A, ← hΦ_std A, hΦ A, hnegU]⟩))

/-- **Theorem 3.2** (`thm:concrete`, `eq:fourforms`): for `0 < p < 1` and `2 ≤ n`, a map
`f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ` is a surjective max-phase isometry
if and only if `f A = ε A • Φ A` for an even sign function `ε` and one of the four concrete
matrix maps `Φ`. -/
theorem matrix_concrete_classification_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 2 ≤ n) (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :
    (Function.Surjective f ∧
      ∀ A B, matrixMaxPhaseKernel p (f A) (f B) = matrixMaxPhaseKernel p A B) ↔
      ∃ (ε : Matrix (Fin n) (Fin n) ℂ → ℝ)
        (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ),
        IsEvenSignFun ε ∧ (∀ A, f A = ε A • Φ A) ∧
        ((∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * A * (V : Matrix _ _ ℂ)) ∨
          (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) ∨
          (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * A.map star * (V : Matrix _ _ ℂ)) ∨
          (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᴴ * (V : Matrix _ _ ℂ))) := by
  constructor
  · intro hf
    obtain ⟨T, hT_surj, hT_norm, ε, hε, hf_eq⟩ :=
      (matrix_maxPhase_classification_iff hp0 hp1 hn f).mp hf
    exact ⟨ε, T, hε, hf_eq,
      surjective_realLinear_matrix_schattenIsometry_fourForms hp0 hp1 hn hT_surj hT_norm⟩
  · rintro ⟨ε, Φ, hε, hf_eq, hΦ⟩
    have hS := fourForms_isStandardSchattenIsometry hp0 hΦ
    let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] SchattenClass p (EuclideanSpace ℂ (Fin n)) :=
      (matrixToSchattenEquiv hp0 (n := n)).restrictScalars ℝ
    have he_app (M : Matrix (Fin n) (Fin n) ℂ) : e M = matrixToSchatten hp0 M := by simp [e]
    let S : SchattenClass p (EuclideanSpace ℂ (Fin n)) →
        SchattenClass p (EuclideanSpace ℂ (Fin n)) :=
      fun X ↦ matrixToSchatten hp0 (Φ ((matrixToSchattenEquiv hp0).symm X))
    let T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      e.symm.toLinearMap ∘ₗ hS.linearEquiv.toLinearMap ∘ₗ e.toLinearMap
    have hSA (A : Matrix (Fin n) (Fin n) ℂ) : S (e A) = e (Φ A) := by
      change matrixToSchatten hp0 (Φ ((matrixToSchattenEquiv hp0).symm (e A))) = e (Φ A)
      simp [e]
    have hT_apply (A : Matrix (Fin n) (Fin n) ℂ) : T A = Φ A := by
      change e.symm (hS.linearEquiv (e A)) = Φ A
      rw [hS.coe_linearEquiv]
      change e.symm (S (e A)) = Φ A
      rw [hSA, e.symm_apply_apply]
    have hT_surj : Function.Surjective T := fun B ↦ by
      obtain ⟨X, hX⟩ := hS.bijective.surjective (e B)
      dsimp only at hX
      refine ⟨e.symm X, ?_⟩
      change e.symm (hS.linearEquiv (e (e.symm X))) = B
      rw [e.apply_symm_apply, hS.coe_linearEquiv, hX, e.symm_apply_apply]
    have hT_norm (A : Matrix (Fin n) (Fin n) ℂ) :
        Matrix.schattenNorm p (T A) = Matrix.schattenNorm p A := by
      have h1 : schattenQuasiNorm (S (e A)) = schattenQuasiNorm (e A) := hS.norm_map (e A)
      rw [hSA, he_app, he_app, schattenQuasiNorm_matrixToSchatten,
        schattenQuasiNorm_matrixToSchatten] at h1
      rw [hT_apply A, h1]
    refine (matrix_maxPhase_classification_iff hp0 hp1 hn f).mpr ⟨T, hT_surj, hT_norm, ε, hε, ?_⟩
    intro A
    rw [hT_apply A, hf_eq A]

/-- **Theorem 1.1** (`thm:intro-main`, `eq:maxidentity-intro`, `eq:main-form-intro`):
surjective maps on $M_n(\mathbb{C})$ ($n \ge 2$, $0 < p < 1$) preserving
$\max\{\|A + B\|_p, \|A - B\|_p\}$ are precisely those of the form $f(A) = \varepsilon(A)\Phi(A)$
where $\Phi$ is one of the four concrete maps and $\varepsilon$ is an even sign function whose
value $\varepsilon(0) \in \{-1, 1\}$ may be chosen arbitrarily. -/
theorem matrix_intro_main_classification_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 2 ≤ n) (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) :
    (Function.Surjective f ∧
      ∀ A B, max (Matrix.schattenNorm p (f A + f B)) (Matrix.schattenNorm p (f A - f B)) =
        max (Matrix.schattenNorm p (A + B)) (Matrix.schattenNorm p (A - B))) ↔
      ∀ c₀ : ℝ, c₀ = 1 ∨ c₀ = -1 →
        ∃ (ε : Matrix (Fin n) (Fin n) ℂ → ℝ)
          (Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ),
          IsEvenSignFun ε ∧ ε 0 = c₀ ∧ (∀ A, f A = ε A • Φ A) ∧
          ((∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
              ∀ A, Φ A = (U : Matrix _ _ ℂ) * A * (V : Matrix _ _ ℂ)) ∨
            (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
              ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) ∨
            (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
              ∀ A, Φ A = (U : Matrix _ _ ℂ) * A.map star * (V : Matrix _ _ ℂ)) ∨
            (∃ U V : Matrix.unitaryGroup (Fin n) ℂ,
              ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᴴ * (V : Matrix _ _ ℂ))) := by
  have hker : (∀ A B, max (Matrix.schattenNorm p (f A + f B))
        (Matrix.schattenNorm p (f A - f B)) =
        max (Matrix.schattenNorm p (A + B)) (Matrix.schattenNorm p (A - B))) ↔
      (∀ A B, matrixMaxPhaseKernel p (f A) (f B) = matrixMaxPhaseKernel p A B) := by
    simp only [matrixMaxPhaseKernel_def]
  rw [hker]
  constructor
  · intro hf c₀ hc₀
    obtain ⟨ε, Φ, hε, hf_eq, hΦ⟩ := (matrix_concrete_classification_iff hp0 hp1 hn f).mp hf
    obtain ⟨ε', hε', hε'0, hε'_nz⟩ := exists_evenSignFun_eq_at_zero hε hc₀
    have hΦ0 : Φ 0 = 0 := by
      rcases hΦ with ⟨U, V, h⟩ | ⟨U, V, h⟩ | ⟨U, V, h⟩ | ⟨U, V, h⟩ <;> simp [h]
    refine ⟨ε', Φ, hε', hε'0, fun A ↦ ?_, hΦ⟩
    by_cases hA : A = 0
    · subst hA; rw [hf_eq 0, hΦ0, smul_zero, smul_zero]
    · rw [hf_eq A, hε'_nz A hA]
  · intro h
    obtain ⟨ε, Φ, hε, _, hf_eq, hΦ⟩ := h 1 (Or.inl rfl)
    exact (matrix_concrete_classification_iff hp0 hp1 hn f).mpr ⟨ε, Φ, hε, hf_eq, hΦ⟩

end ConcreteFourForms

/-! ### Section 4: The Scalar Case $n = 1$ (`rem:scalar-case`) -/

section ScalarCase

/-- For $0 < p$ and a $1 \times 1$ complex matrix $A$, $\|A\|_p = |A_{0,0}|$. -/
theorem schattenNorm_fin_one {p : ℝ} (hp0 : 0 < p) (A : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.schattenNorm p A = ‖A 0 0‖ := by
  rw [Matrix.schattenNorm_def, Fintype.card_fin, Fin.sum_univ_one]
  have hA : A = Matrix.diagonal fun _ : Fin 1 ↦ A 0 0 := by
    ext i j; fin_cases i; fin_cases j; simp
  have hsv : A.toEuclideanLin.singularValues (0 : Fin 1) = ‖A 0 0‖ := by
    rw [hA, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have hanti :
        Antitone fun k : Fin 1 ↦ ‖(fun _ : Fin 1 ↦ A 0 0) (Equiv.refl (Fin 1) k)‖ := by
      intro i j _; fin_cases i; fin_cases j; rfl
    simpa using Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 1) ℂ)
      (fun _ : Fin 1 ↦ A 0 0) (Equiv.refl (Fin 1)) hanti 0
  rw [hsv, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Every `ℝ`-linear isometry equivalence `R : ℂ ≃ₗᵢ[ℝ] ℂ` agrees with either
`z ↦ ((U : Matrix _ _ ℂ) * diagonal (fun _ ↦ z) * (V : Matrix _ _ ℂ)) 0 0` or
`z ↦ ((U : Matrix _ _ ℂ) * (diagonal (fun _ ↦ z)).map star * (V : Matrix _ _ ℂ)) 0 0`
for unitary `1 × 1` matrices `U, V`. -/
theorem linearIsometryEquiv_complex_eq_matrix_mul_or_conj (R : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
      (∀ z : ℂ, R z =
        ((U : Matrix (Fin 1) (Fin 1) ℂ) * Matrix.diagonal (fun _ : Fin 1 ↦ z) *
          (V : Matrix (Fin 1) (Fin 1) ℂ)) 0 0) ∨
      (∀ z : ℂ, R z =
        ((U : Matrix (Fin 1) (Fin 1) ℂ) * (Matrix.diagonal (fun _ : Fin 1 ↦ z)).map star *
          (V : Matrix (Fin 1) (Fin 1) ℂ)) 0 0) := by
  let u : ℂ := R 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_mul_conj : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
      Complex.ofReal_one]
  have hconj_mul_u : star u * u = 1 := by rw [mul_comm, hu_mul_conj]
  let U_mat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ ↦ u
  have hU_mem : U_mat ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i; fin_cases j
    simpa [U_mat, Complex.star_def] using hu_mul_conj
  let U : Matrix.unitaryGroup (Fin 1) ℂ := ⟨U_mat, hU_mem⟩
  let V : Matrix.unitaryGroup (Fin 1) ℂ := 1
  let R' : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ star u * R z
      map_add' := fun x y ↦ by rw [map_add, mul_add]
      map_smul' := fun r z ↦ by
        rw [map_smul, Complex.real_smul, Complex.real_smul, RingHom.id_apply]; ring }
  have hR'1 : R' 1 = 1 := by simpa [R', u] using hconj_mul_u
  have hR'_norm (z : ℂ) : ‖R' z‖ = ‖z‖ := by
    change ‖star u * R z‖ = ‖z‖
    rw [norm_mul, norm_star, hu_norm, one_mul, R.norm_map]
  have hR'I_norm : ‖R' Complex.I‖ = 1 := by simpa using hR'_norm Complex.I
  have hR'I_re : (R' Complex.I).re = 0 := by
    have hsum : ‖R' (1 + Complex.I)‖ ^ 2 = 2 := by
      rw [hR'_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    rw [map_add, hR'1, norm_add_sq_real, norm_one, hR'I_norm] at hsum
    have hinner1 : ⟪(1 : ℂ), R' Complex.I⟫_ℝ = (R' Complex.I).re := by simp [Complex.inner]
    linarith
  have hR'I_im_sq : (R' Complex.I).im ^ 2 = 1 := by
    have h1 : Complex.normSq (R' Complex.I) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hR'I_norm, one_pow]
    rw [Complex.normSq_apply, hR'I_re, mul_zero, zero_add, ← sq] at h1
    exact h1
  have hR'I_cases : R' Complex.I = Complex.I ∨ R' Complex.I = -Complex.I := by
    rcases sq_eq_one_iff.mp hR'I_im_sq with him | him
    · exact Or.inl (Complex.ext (by simp [hR'I_re]) (by simp [him]))
    · exact Or.inr (Complex.ext (by simp [hR'I_re]) (by simp [him]))
  have hdecomp (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have hR_factor (z : ℂ) : R z = u * R' z := by
    change R z = u * (star u * R z)
    rw [← mul_assoc, hu_mul_conj, one_mul]
  refine ⟨U, V, ?_⟩
  rcases hR'I_cases with hI | hI
  · refine Or.inl fun z ↦ ?_
    have hR'z : R' z = z := by
      conv_lhs => rw [hdecomp z]
      rw [map_add, map_smul, map_smul, hR'1, hI, ← hdecomp z]
    rw [hR_factor z, hR'z]
    simp [U, U_mat, V, Matrix.mul_apply]
  · refine Or.inr fun z ↦ ?_
    have hR'z : R' z = star z := by
      conv_lhs => rw [hdecomp z]
      rw [map_add, map_smul, map_smul, hR'1, hI]
      apply Complex.ext <;> simp
    rw [hR_factor z, hR'z]
    simp [U, U_mat, V, Matrix.mul_apply]

/-- Every map on `Matrix (Fin 1) (Fin 1) ℂ` of one of the four concrete matrix forms induces an
`ℝ`-linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] ℂ`. -/
theorem matrix_fourForms_induce_linearIsometryEquiv_complex
    {Φ : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ}
    (hΦ : (∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * A * (V : Matrix _ _ ℂ)) ∨
      (∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) ∨
      (∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * A.map star * (V : Matrix _ _ ℂ)) ∨
      (∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᴴ * (V : Matrix _ _ ℂ))) :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ,
      ∀ z : ℂ, Φ (Matrix.diagonal fun _ ↦ z) 0 0 = R z := by
  have hS := fourForms_isStandardSchattenIsometry (p := 1 / 2) (by norm_num) hΦ
  let e : Matrix (Fin 1) (Fin 1) ℂ ≃ₗ[ℝ] SchattenClass (1 / 2) (EuclideanSpace ℂ (Fin 1)) :=
    (matrixToSchattenEquiv (by norm_num : (0 : ℝ) < 1 / 2) (n := 1)).restrictScalars ℝ
  let S_fn : SchattenClass (1 / 2) (EuclideanSpace ℂ (Fin 1)) →
      SchattenClass (1 / 2) (EuclideanSpace ℂ (Fin 1)) :=
    fun X ↦ matrixToSchatten (by norm_num : (0 : ℝ) < 1 / 2)
      (Φ ((matrixToSchattenEquiv (by norm_num : (0 : ℝ) < 1 / 2)).symm X))
  have hS_app (A : Matrix (Fin 1) (Fin 1) ℂ) : S_fn (e A) = e (Φ A) := by
    change matrixToSchatten _ (Φ ((matrixToSchattenEquiv _).symm (e A))) = e (Φ A)
    simp [e]
  let d : ℂ ≃ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun z ↦ Matrix.diagonal fun _ ↦ z
      map_add' := fun z w ↦ by ext i j; fin_cases i; fin_cases j; simp
      map_smul' := fun r z ↦ by ext i j; fin_cases i; fin_cases j; simp
      invFun := fun A ↦ A 0 0
      left_inv := fun z ↦ by simp
      right_inv := fun A ↦ by ext i j; fin_cases i; fin_cases j; simp }
  let Rlin : ℂ ≃ₗ[ℝ] ℂ :=
    d.trans (e.trans (hS.linearEquiv.trans (e.symm.trans d.symm)))
  have hRlin_apply (z : ℂ) : Rlin z = Φ (Matrix.diagonal fun _ ↦ z) 0 0 := by
    have h1 : Rlin z = d.symm (e.symm (hS.linearEquiv (e (d z)))) := rfl
    rw [h1, hS.coe_linearEquiv]
    have h2 : matrixToSchatten (by norm_num : (0 : ℝ) < 1 / 2)
        (Φ ((matrixToSchattenEquiv (by norm_num : (0 : ℝ) < 1 / 2)).symm (e (d z)))) =
        e (Φ (d z)) := by
      change S_fn (e (d z)) = e (Φ (d z))
      exact hS_app (d z)
    rw [h2, e.symm_apply_apply]
    rfl
  have hRlin_norm (z : ℂ) : ‖Rlin z‖ = ‖z‖ := by
    have hnorm : schattenQuasiNorm (S_fn (e (d z))) = schattenQuasiNorm (e (d z)) :=
      hS.norm_map (e (d z))
    rw [hS_app] at hnorm
    have hL : schattenQuasiNorm (e (Φ (d z))) = ‖Φ (d z) 0 0‖ := by
      simpa [e, schattenQuasiNorm_matrixToSchatten] using
        schattenNorm_fin_one (by norm_num : (0 : ℝ) < 1 / 2) (Φ (d z))
    have hR' : schattenQuasiNorm (e (d z)) = ‖z‖ := by
      have hd : (d z) 0 0 = z := by simp [d]
      simpa [e, schattenQuasiNorm_matrixToSchatten, hd] using
        schattenNorm_fin_one (by norm_num : (0 : ℝ) < 1 / 2) (d z)
    calc ‖Rlin z‖ = ‖Φ (d z) 0 0‖ := by rw [hRlin_apply]; rfl
      _ = schattenQuasiNorm (e (Φ (d z))) := hL.symm
      _ = schattenQuasiNorm (e (d z)) := hnorm
      _ = ‖z‖ := hR'
  refine ⟨⟨Rlin, fun z ↦ hRlin_norm z⟩, fun z ↦ (hRlin_apply z).symm⟩

/-- **Remark 3.3** (`rem:scalar-case`): for $n = 1$ and $0 < p < 1$, a surjective map
$f : M_1(\mathbb{C}) \to M_1(\mathbb{C})$ is a max-phase isometry if and only if
$f(A) = \varepsilon(A)\Phi(A)$ for an even sign function $\varepsilon$ and one of the four
concrete matrix forms $\Phi$. -/
theorem scalar_case_matrix_maxPhase_iff {p : ℝ} (hp0 : 0 < p) (_hp1 : p < 1)
    (f : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ) :
    (Function.Surjective f ∧
      ∀ A B, matrixMaxPhaseKernel p (f A) (f B) = matrixMaxPhaseKernel p A B) ↔
      ∃ (ε : Matrix (Fin 1) (Fin 1) ℂ → ℝ)
        (Φ : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ),
        IsEvenSignFun ε ∧ (∀ A, f A = ε A • Φ A) ∧
        ((∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * A * (V : Matrix _ _ ℂ)) ∨
          (∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) ∨
          (∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * A.map star * (V : Matrix _ _ ℂ)) ∨
          (∃ U V : Matrix.unitaryGroup (Fin 1) ℂ,
            ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᴴ * (V : Matrix _ _ ℂ))) := by
  let diag1 : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun z ↦ Matrix.diagonal fun _ ↦ z
  have hdiag1_eq (A : Matrix (Fin 1) (Fin 1) ℂ) : diag1 (A 0 0) = A := by
    ext i j; fin_cases i; fin_cases j; simp [diag1]
  have hdiag1_00 (z : ℂ) : (diag1 z) 0 0 = z := by simp [diag1]
  constructor
  · rintro ⟨hsurj, hmax⟩
    let φ : ℂ → ℂ := fun z ↦ f (diag1 z) 0 0
    have hφ_surj : Function.Surjective φ := fun w ↦ by
      obtain ⟨A, hA⟩ := hsurj (diag1 w)
      exact ⟨A 0 0, by simp [φ, hdiag1_eq A, hA, hdiag1_00]⟩
    have hφ_max : ∀ z w : ℂ, max ‖φ z + φ w‖ ‖φ z - φ w‖ = max ‖z + w‖ ‖z - w‖ := by
      intro z w
      have hm := hmax (diag1 z) (diag1 w)
      rw [matrixMaxPhaseKernel_def, matrixMaxPhaseKernel_def,
        schattenNorm_fin_one hp0, schattenNorm_fin_one hp0,
        schattenNorm_fin_one hp0, schattenNorm_fin_one hp0] at hm
      simpa [φ, hdiag1_00] using hm
    obtain ⟨R, δ, hδ_val, hδ_even, hφ_eq⟩ :=
      exists_even_sign_mul_linearIsometryEquiv_of_complex_maxPhase hφ_surj hφ_max
    obtain ⟨U, V, hR_cases⟩ := linearIsometryEquiv_complex_eq_matrix_mul_or_conj R
    let ε : Matrix (Fin 1) (Fin 1) ℂ → ℝ := fun A ↦ δ (A 0 0)
    have hε : IsEvenSignFun ε :=
      isEvenSignFun_iff.mpr ⟨fun A ↦ hδ_val (A 0 0), fun A ↦ by simpa [ε] using hδ_even (A 0 0)⟩
    rcases hR_cases with hR | hR
    · let Φ : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ :=
        fun A ↦ (U : Matrix (Fin 1) (Fin 1) ℂ) * A * (V : Matrix (Fin 1) (Fin 1) ℂ)
      refine ⟨ε, Φ, hε, fun A ↦ ?_, Or.inl ⟨U, V, fun _ ↦ rfl⟩⟩
      ext i j; fin_cases i; fin_cases j
      have h1 : f A 0 0 = φ (A 0 0) := by simp [φ, hdiag1_eq A]
      have h2 : Φ A 0 0 = R (A 0 0) := by
        simpa [Φ, diag1, hdiag1_eq A] using (hR (A 0 0)).symm
      simp [ε, h1, hφ_eq (A 0 0), h2]
    · let Φ : Matrix (Fin 1) (Fin 1) ℂ → Matrix (Fin 1) (Fin 1) ℂ :=
        fun A ↦ (U : Matrix (Fin 1) (Fin 1) ℂ) * A.map star * (V : Matrix (Fin 1) (Fin 1) ℂ)
      refine ⟨ε, Φ, hε, fun A ↦ ?_, Or.inr (Or.inr (Or.inl ⟨U, V, fun _ ↦ rfl⟩))⟩
      ext i j; fin_cases i; fin_cases j
      have h1 : f A 0 0 = φ (A 0 0) := by simp [φ, hdiag1_eq A]
      have h2 : Φ A 0 0 = R (A 0 0) := by
        simpa [Φ, diag1, hdiag1_eq A] using (hR (A 0 0)).symm
      simp [ε, h1, hφ_eq (A 0 0), h2]
  · rintro ⟨ε, Φ, hε, hf_eq, hΦ⟩
    have hS := fourForms_isStandardSchattenIsometry hp0 hΦ
    let e : Matrix (Fin 1) (Fin 1) ℂ ≃ₗ[ℝ] SchattenClass p (EuclideanSpace ℂ (Fin 1)) :=
      (matrixToSchattenEquiv hp0 (n := 1)).restrictScalars ℝ
    have he_app (M : Matrix (Fin 1) (Fin 1) ℂ) : e M = matrixToSchatten hp0 M := by simp [e]
    let T : SchattenClass p (EuclideanSpace ℂ (Fin 1)) →ₗ[ℝ]
        SchattenClass p (EuclideanSpace ℂ (Fin 1)) := hS.linearEquiv.toLinearMap
    let g : SchattenClass p (EuclideanSpace ℂ (Fin 1)) →
        SchattenClass p (EuclideanSpace ℂ (Fin 1)) := fun X ↦ e (f (e.symm X))
    let ε_S : SchattenClass p (EuclideanSpace ℂ (Fin 1)) → ℝ := fun X ↦ ε (e.symm X)
    have hT_surj : Function.Surjective T := fun Y ↦ by
      obtain ⟨X, hX⟩ := hS.bijective.surjective Y
      exact ⟨X, by simpa [T, hS.coe_linearEquiv] using hX⟩
    have hT_norm (X : SchattenClass p (EuclideanSpace ℂ (Fin 1))) :
        schattenQuasiNorm (T X) = schattenQuasiNorm X := by
      simpa [T, hS.coe_linearEquiv] using hS.norm_map X
    have hε_S : IsEvenSignFun ε_S :=
      isEvenSignFun_iff.mpr ⟨fun X ↦ hε.val (e.symm X), fun X ↦ by
        simpa [ε_S, map_neg] using hε.neg (e.symm X)⟩
    have hg_eq (X : SchattenClass p (EuclideanSpace ℂ (Fin 1))) : g X = ε_S X • T X := by
      have hSX : T X = e (Φ (e.symm X)) := by
        change hS.linearEquiv X = e (Φ (e.symm X))
        rw [hS.coe_linearEquiv, he_app]
        rfl
      have hfX : f (e.symm X) = ε_S X • Φ (e.symm X) := hf_eq (e.symm X)
      simp only [g, hSX, hfX, map_smul]
    obtain ⟨hg_iso, hg_surj⟩ := isMaxPhaseIsometry_of_evenSign_linearSurj hT_surj hT_norm hε_S hg_eq
    refine ⟨fun B ↦ ?_, fun A B ↦ ?_⟩
    · obtain ⟨X, hX⟩ := hg_surj (e B)
      exact ⟨e.symm X, e.injective (by simpa [g] using hX)⟩
    · have h' := (isMaxPhaseIsometry_iff.mp hg_iso) (e A) (e B)
      have hgA : g (e A) = matrixToSchatten hp0 (f A) := by
        dsimp only [g]
        rw [e.symm_apply_apply, he_app]
      have hgB : g (e B) = matrixToSchatten hp0 (f B) := by
        dsimp only [g]
        rw [e.symm_apply_apply, he_app]
      rw [matrixMaxPhaseKernel_eq_maxPhaseKernel hp0, matrixMaxPhaseKernel_eq_maxPhaseKernel hp0,
        ← hgA, ← hgB, ← he_app A, ← he_app B]
      exact h'

end ScalarCase

/-! ### Section 5: Singular Value and Rank Invariance (`cor:singular-values`) -/

section SingularValuesAndRank

/-- **Corollary 4.1** (`cor:singular-values`): under the hypotheses of Theorem 3.1
(`0 < p < 1`, `2 ≤ n`), every surjective max-phase isometry
`f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ` preserves all singular values and the
matrix rank of every matrix `A`. -/
theorem singularValues_eq_and_rank_eq_of_matrix_maxPhase {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 2 ≤ n) {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hsurj : Function.Surjective f)
    (hf : ∀ A B, matrixMaxPhaseKernel p (f A) (f B) = matrixMaxPhaseKernel p A B)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ j : Fin n, (f A).toEuclideanLin.singularValues j = A.toEuclideanLin.singularValues j) ∧
      (f A).rank = A.rank := by
  obtain ⟨ε, Φ, hε, hf_eq, hΦ⟩ :=
    (matrix_concrete_classification_iff hp0 hp1 hn f).mp ⟨hsurj, hf⟩
  have hS := fourForms_isStandardSchattenIsometry hp0 hΦ
  let e := matrixToSchattenEquiv hp0 (n := n)
  let g : SchattenClass p (EuclideanSpace ℂ (Fin n)) →
      SchattenClass p (EuclideanSpace ℂ (Fin n)) := fun X ↦ e (f (e.symm X))
  have he_app (M : Matrix (Fin n) (Fin n) ℂ) : e M = matrixToSchatten hp0 M := by simp [e]
  have hx_coe (X : SchattenClass p (EuclideanSpace ℂ (Fin n))) :
      matrixToSchatten hp0 (e.symm X) = X := by
    rw [← he_app, e.apply_symm_apply]
  have hg_iso : IsMaxPhaseIsometry p g := by
    rw [isMaxPhaseIsometry_iff]
    intro X Y
    have h' := hf (e.symm X) (e.symm Y)
    rw [matrixMaxPhaseKernel_eq_maxPhaseKernel hp0, matrixMaxPhaseKernel_eq_maxPhaseKernel hp0,
      hx_coe X, hx_coe Y, ← he_app (f (e.symm X)), ← he_app (f (e.symm Y))] at h'
    exact h'
  have hg_surj : Function.Surjective g := fun Y ↦ by
    obtain ⟨B, hB⟩ := hsurj (e.symm Y)
    exact ⟨e B, by simp [g, hB]⟩
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hsv_S :
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (Φ A)).singularValue j =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) A).singularValue j := by
      have hop := hS.singularValue_eq (matrixToSchatten hp0 A) j
      have hS_op :
          (matrixToSchatten hp0
              (Φ ((matrixToSchattenEquiv hp0).symm (matrixToSchatten hp0 A)))).op =
            Matrix.toEuclideanCLM (𝕜 := ℂ) (Φ A) := by
        rw [op_matrixToSchatten]
        simp
      simpa [hS_op, op_matrixToSchatten] using hop
    have hsv_ε : (f A).toEuclideanLin.singularValues j = (Φ A).toEuclideanLin.singularValues j := by
      rw [hf_eq A, ← Complex.coe_smul, map_smul, LinearMap.singularValues_smul]
      rcases hε.val A with h1 | h1 <;> simp [h1]
    rw [hsv_ε, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (Φ A),
      ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A,
      ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
      ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues, hsv_S]
  · have hfin : (((matrixToSchatten hp0 A).op :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).HasFiniteRange :=
      Module.Finite.iff_fg.mp inferInstance
    have hfr := hg_iso.finrank_range_eq hp0 hp1 hg_surj hfin
    have hgA : g (matrixToSchatten hp0 A) = matrixToSchatten hp0 (f A) := by
      rw [← he_app A]
      dsimp only [g]
      rw [e.symm_apply_apply, he_app]
    rw [hgA, op_matrixToSchatten, op_matrixToSchatten,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hfr
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin,
      hfr]

end SingularValuesAndRank

/-! ### Section 6: Diagonal Counterexample to the Ordinary Line Test (`ex:line-test`) -/

section LineTestCounterexample

/-- First diagonal test vector $x_p = (2^{-1/p}, 2^{-1/p}) \in \ell_p^2(\mathbb{R})$ from
**Example 4.4** (`ex:line-test`). -/
def lineTestX (p : ℝ) : Fin 2 → ℝ := fun _ ↦ (2 : ℝ) ^ (-1 / p)

theorem lineTestX_def (p : ℝ) : lineTestX p = fun _ ↦ (2 : ℝ) ^ (-1 / p) := by
  funext i
  rw [lineTestX]

@[simp]
theorem lineTestX_apply (p : ℝ) (i : Fin 2) : lineTestX p i = (2 : ℝ) ^ (-1 / p) := by
  rw [lineTestX_def]

/-- Second diagonal test vector $y_p = (2^{-1/p}, -2^{-1/p}) \in \ell_p^2(\mathbb{R})$ from
**Example 4.4** (`ex:line-test`). -/
def lineTestY (p : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (2 : ℝ) ^ (-1 / p) else -(2 : ℝ) ^ (-1 / p)

theorem lineTestY_def (p : ℝ) :
    lineTestY p = fun i ↦ if i = 0 then (2 : ℝ) ^ (-1 / p) else -(2 : ℝ) ^ (-1 / p) := by
  funext i
  rw [lineTestY]

@[simp]
theorem lineTestY_apply (p : ℝ) (i : Fin 2) :
    lineTestY p i = if i = 0 then (2 : ℝ) ^ (-1 / p) else -(2 : ℝ) ^ (-1 / p) := by
  rw [lineTestY_def]

/-- **Example 4.4** (`ex:line-test`, $\ell_p^2$ form): for $0 < p < 1$, `lineTestX p` and
`lineTestY p` are unit vectors in $\ell_p^2(\mathbb{R})$ with
$\max\{\|x_p + y_p\|_p, \|x_p - y_p\|_p\} = 2^{1 - 1/p} < 1$. -/
theorem lineTest_lp_two_norm_and_max_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (|lineTestX p 0| ^ p + |lineTestX p 1| ^ p) ^ (1 / p) = 1 ∧
    (|lineTestY p 0| ^ p + |lineTestY p 1| ^ p) ^ (1 / p) = 1 ∧
    max ((|(lineTestX p + lineTestY p) 0| ^ p + |(lineTestX p + lineTestY p) 1| ^ p) ^ (1 / p))
        ((|(lineTestX p - lineTestY p) 0| ^ p + |(lineTestX p - lineTestY p) 1| ^ p) ^ (1 / p)) =
      (2 : ℝ) ^ (1 - 1 / p) ∧
    (2 : ℝ) ^ (1 - 1 / p) < 1 := by
  have hc_pos : 0 < (2 : ℝ) ^ (-1 / p) := Real.rpow_pos_of_pos zero_lt_two _
  have hc_pow : ((2 : ℝ) ^ (-1 / p)) ^ p = 1 / 2 := by
    rw [← Real.rpow_mul zero_lt_two.le, neg_div, neg_mul, one_div_mul_cancel hp0.ne',
      Real.rpow_neg zero_lt_two.le, Real.rpow_one, one_div]
  have hx_norm : (|lineTestX p 0| ^ p + |lineTestX p 1| ^ p) ^ (1 / p) = 1 := by
    rw [lineTestX_apply, lineTestX_apply, abs_of_pos hc_pos, hc_pow]
    norm_num
  have h1ne : (1 : Fin 2) ≠ 0 := by decide
  have hy_norm : (|lineTestY p 0| ^ p + |lineTestY p 1| ^ p) ^ (1 / p) = 1 := by
    rw [lineTestY_apply, lineTestY_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim), abs_neg, abs_of_pos hc_pos, hc_pow]
    norm_num
  have htwo_c : 2 * (2 : ℝ) ^ (-1 / p) = (2 : ℝ) ^ (1 - 1 / p) := by
    conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add zero_lt_two, neg_div, ← sub_eq_add_neg]
  have hplus :
      (|(lineTestX p + lineTestY p) 0| ^ p + |(lineTestX p + lineTestY p) 1| ^ p) ^ (1 / p) =
        (2 : ℝ) ^ (1 - 1 / p) := by
    rw [Pi.add_apply, Pi.add_apply, lineTestX_apply, lineTestX_apply,
      lineTestY_apply, lineTestY_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim), add_neg_cancel, abs_zero,
      Real.zero_rpow hp0.ne', add_zero, ← two_mul, abs_of_pos (mul_pos two_pos hc_pos),
      ← Real.rpow_mul (mul_pos two_pos hc_pos).le, mul_one_div_cancel hp0.ne', Real.rpow_one,
      htwo_c]
  have hminus :
      (|(lineTestX p - lineTestY p) 0| ^ p + |(lineTestX p - lineTestY p) 1| ^ p) ^ (1 / p) =
        (2 : ℝ) ^ (1 - 1 / p) := by
    rw [Pi.sub_apply, Pi.sub_apply, lineTestX_apply, lineTestX_apply,
      lineTestY_apply, lineTestY_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim), sub_self, abs_zero,
      Real.zero_rpow hp0.ne', zero_add, sub_neg_eq_add, ← two_mul,
      abs_of_pos (mul_pos two_pos hc_pos), ← Real.rpow_mul (mul_pos two_pos hc_pos).le,
      mul_one_div_cancel hp0.ne', Real.rpow_one, htwo_c]
  have hlt_one : (2 : ℝ) ^ (1 - 1 / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr (one_lt_one_div hp0 hp1))
  refine ⟨hx_norm, hy_norm, ?_, hlt_one⟩
  rw [hplus, hminus, max_self]

/-- **Example 4.4** (`ex:line-test`, $2 \times 2$ diagonal matrix form): for $0 < p < 1$, the
unit-norm diagonal matrices $X = \mathrm{diag}(2^{-1/p}, 2^{-1/p})$ and
$Y = \mathrm{diag}(2^{-1/p}, -2^{-1/p})$ satisfy $\mathfrak{M}_p(X, Y) = 2^{1 - 1/p} < 1$,
showing that the ordinary line test $\|X \pm Y\|_p \le 1$ fails when $0 < p < 1$. -/
theorem lineTest_matrix_schattenNorm_and_maxPhase_lt_one
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (lineTestX p i : ℂ)
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (lineTestY p i : ℂ)
    Matrix.schattenNorm p X = 1 ∧ Matrix.schattenNorm p Y = 1 ∧
      matrixMaxPhaseKernel p X Y = (2 : ℝ) ^ (1 - 1 / p) ∧
      matrixMaxPhaseKernel p X Y < 1 := by
  intro X Y
  obtain ⟨hx, hy, hmax, hlt⟩ := lineTest_lp_two_norm_and_max_lt_one hp0 hp1
  have hX_eq : X = Matrix.diagonal ![(lineTestX p 0 : ℂ), (lineTestX p 1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hY_eq : Y = Matrix.diagonal ![(lineTestY p 0 : ℂ), (lineTestY p 1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hXY_add : X + Y =
      Matrix.diagonal ![((lineTestX p + lineTestY p) 0 : ℂ),
        ((lineTestX p + lineTestY p) 1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y]
  have hXY_sub : X - Y =
      Matrix.diagonal ![((lineTestX p - lineTestY p) 0 : ℂ),
        ((lineTestX p - lineTestY p) 1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y]
  have hX_norm : Matrix.schattenNorm p X = 1 := by
    rw [hX_eq, schattenNorm_diagonal_fin_two]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hY_norm : Matrix.schattenNorm p Y = 1 := by
    rw [hY_eq, schattenNorm_diagonal_fin_two]
    simpa [Complex.norm_real, Real.norm_eq_abs] using hy
  have hker : matrixMaxPhaseKernel p X Y = (2 : ℝ) ^ (1 - 1 / p) := by
    rw [matrixMaxPhaseKernel_def, hXY_add, hXY_sub,
      schattenNorm_diagonal_fin_two, schattenNorm_diagonal_fin_two]
    simpa [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_add, ← Complex.ofReal_sub] using
      hmax
  exact ⟨hX_norm, hY_norm, hker, hker ▸ hlt⟩

end LineTestCounterexample

/-! ### Section 7: Non-Vacuity Witness on $M_2(\mathbb{C})$ at $p = 1/2$ -/

section NonVacuityWitness

/-- Explicit nonlinear surjective max-phase isometry on $M_2(\mathbb{C})$ for $p = 1/2$:
$f(A) = A^{\mathsf{T}}$ if $\|A\|_{1/2} \ge 1$ and $f(A) = -A^{\mathsf{T}}$ otherwise. -/
def nonlinearMaxPhaseExample (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if 1 ≤ Matrix.schattenNorm (1 / 2 : ℝ) A then (1 : ℝ) else -1) • Aᵀ

theorem nonlinearMaxPhaseExample_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    nonlinearMaxPhaseExample A =
      (if 1 ≤ Matrix.schattenNorm (1 / 2 : ℝ) A then (1 : ℝ) else -1) • Aᵀ := by
  rw [nonlinearMaxPhaseExample]

@[simp]
theorem nonlinearMaxPhaseExample_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    nonlinearMaxPhaseExample A =
      (if 1 ≤ Matrix.schattenNorm (1 / 2 : ℝ) A then (1 : ℝ) else -1) • Aᵀ :=
  nonlinearMaxPhaseExample_def A

/-- Non-vacuity witness: `nonlinearMaxPhaseExample` is a genuine nonlinear surjective max-phase
isometry on $M_2(\mathbb{C})$ for $p = 1/2$. -/
theorem nonlinearMaxPhaseExample_is_surjective_maxPhase_and_nonlinear :
    Function.Surjective nonlinearMaxPhaseExample ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      matrixMaxPhaseKernel (1 / 2) (nonlinearMaxPhaseExample A) (nonlinearMaxPhaseExample B) =
        matrixMaxPhaseKernel (1 / 2) A B) ∧
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      nonlinearMaxPhaseExample (A + B) ≠
        nonlinearMaxPhaseExample A + nonlinearMaxPhaseExample B := by
  let ε : Matrix (Fin 2) (Fin 2) ℂ → ℝ :=
    fun A ↦ if 1 ≤ Matrix.schattenNorm (1 / 2 : ℝ) A then 1 else -1
  have hε : IsEvenSignFun ε := by
    refine isEvenSignFun_iff.mpr ⟨fun A ↦ by dsimp [ε]; split_ifs <;> simp, fun A ↦ ?_⟩
    have hneg : Matrix.schattenNorm (1 / 2 : ℝ) (-A) = Matrix.schattenNorm (1 / 2 : ℝ) A := by
      rw [show (-A : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • A by simp,
        Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 1 / 2), norm_neg, norm_one, one_mul]
    dsimp [ε]
    rw [hneg]
  let Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun A ↦ Aᵀ
  have hΦ_form :
      (∃ U V : Matrix.unitaryGroup (Fin 2) ℂ,
        ∀ A, Φ A = (U : Matrix _ _ ℂ) * Aᵀ * (V : Matrix _ _ ℂ)) :=
    ⟨1, 1, fun A ↦ by simp [Φ]⟩
  obtain ⟨hsurj, hmax⟩ :=
    (matrix_concrete_classification_iff (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (le_refl 2) nonlinearMaxPhaseExample).mpr
      ⟨ε, Φ, hε, fun A ↦ rfl, Or.inr (Or.inl hΦ_form)⟩
  refine ⟨hsurj, hmax, ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 2 : ℂ), 0]
  have hA_norm : Matrix.schattenNorm (1 / 2 : ℝ) A = 1 / 2 := by
    rw [schattenNorm_diagonal_fin_two]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf, norm_zero, Real.zero_rpow (by norm_num), add_zero,
      ← Real.rpow_mul (by norm_num), show (1 / 2 : ℝ) * (1 / (1 / 2)) = 1 by norm_num,
      Real.rpow_one]
  have hAA_eq : A + A = Matrix.diagonal ![(1 : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hAA_norm : Matrix.schattenNorm (1 / 2 : ℝ) (A + A) = 1 := by
    rw [hAA_eq, schattenNorm_diagonal_fin_two]; simp
  have hA_val : nonlinearMaxPhaseExample A = -A := by
    have hlt : ¬ (1 : ℝ) ≤ Matrix.schattenNorm (1 / 2 : ℝ) A := by rw [hA_norm]; norm_num
    have hAT : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [nonlinearMaxPhaseExample_apply, ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim),
      neg_one_smul, hAT]
  have hAA_val : nonlinearMaxPhaseExample (A + A) = A + A := by
    have hle : (1 : ℝ) ≤ Matrix.schattenNorm (1 / 2 : ℝ) (A + A) := by rw [hAA_norm]
    have hAAT : (A + A)ᵀ = A + A := by rw [hAA_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [nonlinearMaxPhaseExample_apply, ite_eq_left_iff.mpr (fun h ↦ (h hle).elim),
      one_smul, hAAT]
  refine ⟨A, A, fun h ↦ ?_⟩
  rw [hAA_val, hA_val] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp [A] at h00
  norm_num at h00

end NonVacuityWitness

end Papers.arxiv_2610_13271
