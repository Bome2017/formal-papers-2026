module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Townsend, Christopher Wang, "Oblivious
   Subspace Injection Is Not Enough for Relative Error", arXiv:2604.10215 (v2),
   https://arxiv.org/abs/2604.10215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2604_10215.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sketch-and-Solve Least Squares with Oblivious Subspace Injections

This module formalizes Section 3 of Townsend and Wang (`arXiv:2604.10215v2`), establishing both
negative counterexamples showing that `(d, α, ρ)`-OSI does not suffice for relative-error
sketch-and-solve least squares and the positive rescue when injectivity holds on the
`(d + 1)`-dimensional subspace `span(range(A), b)`:

1. **Theorem 3.1 (`exists_ls_counterexample`)**: for every `ρ ∈ (0, 1)`, an explicit
   `(1, 1, ρ)`-OSI on `ℝ^{2 × 2}` incurs a `√2` residual ratio with probability `ρ` and `1`
   with probability `1 - ρ`.
2. **Theorem 3.2 (`exists_ls_stronger_counterexample`)**: for every `ε ∈ (0, 1)` and `L ≥ 1`, an
   explicit globally injective `(1, 1 - ε, 0)`-OSI on `ℝ^{2 × 3}` incurs squared residual at
   least `(1 + L ^ 2 / (1 + L) ^ 2) * ‖A x_⋆ - b‖ ^ 2` with probability at least `ε / (2 * L)`.
3. **Proposition 3.3 (`ls_relative_error_of_subspace_injectivity` and
   `ls_relative_error_of_isOSI`)**: isotropy `𝔼[Ω Ωᵀ] = I_n` together with lower-distortion
   injectivity on `LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}` (in particular, any
   `(d + 1, α, δ)`-OSI) yields the relative-error bound
   `‖A xtilde - b‖ ^ 2 ≤ (1 + (1 - α + α * δ) / (4 * α * η)) * ‖A xstar - b‖ ^ 2`
   with probability at least `1 - δ - η`.

## Main declarations

- `exists_ls_counterexample`
- `exists_ls_stronger_counterexample`
- `ls_relative_error_of_subspace_injectivity`
- `ls_relative_error_of_isOSI`

## Source correspondence

- `OSI.tex` (`arXiv:2604.10215v2`), Section 3:
  - `\label{thm:ls-counterexample}`: `exists_ls_counterexample`.
  - `\label{thm:ls-stronger}`: `exists_ls_stronger_counterexample`.
  - `\label{prop:ls-p-one}`: `ls_relative_error_of_subspace_injectivity`,
    `ls_relative_error_of_isOSI`.
-/

public section

namespace Papers.arxiv_2604_10215

open MeasureTheory
open scoped InnerProductSpace ENNReal Matrix

/-! ### 1. Minimal Counterexample for `(1, 1, ρ)`-OSI (Theorem 3.1) -/

section Counterexample1

private noncomputable def ce1Weight (ρ : ℝ) : Fin 3 → ℝ≥0∞ :=
  ![ENNReal.ofReal (1 - ρ), ENNReal.ofReal (ρ / 2), ENNReal.ofReal (ρ / 2)]

private noncomputable def ce1PMF {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : PMF (Fin 3) := by
  refine PMF.ofFintype (ce1Weight ρ) ?_
  rw [Fin.sum_univ_three]
  simp only [ce1Weight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  exact congrArg ENNReal.ofReal (by ring)

private def ce1A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]

private noncomputable def ce1B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private def ce1Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | 1 => Matrix.of ![![(1 : ℝ), 0], ![1, 0]]
  | 2 => Matrix.of ![![(1 : ℝ), 0], ![-1, 0]]

private lemma ce1A_injective : Function.Injective ce1A.toEuclideanLin := by
  intro x y hxy
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hxy
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, ce1A, Matrix.of_apply, Matrix.cons_val_zero, one_mul] at h0
  ext i; fin_cases i; exact h0

private lemma ce1_opt : ce1A.IsLeastSquaresSol ce1B 0 ∧ ‖ce1A.toEuclideanLin 0 - ce1B‖ = 1 := by
  refine ⟨Matrix.isLeastSquaresSol_iff_normal_mulVec.mpr ?_, ?_⟩
  · ext i; fin_cases i; simp [ce1A, ce1B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hsq : ‖ce1A.toEuclideanLin 0 - ce1B‖ ^ 2 = 1 := by
      rw [map_zero, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ce1B]
    nlinarith [norm_nonneg (ce1A.toEuclideanLin 0 - ce1B)]

private lemma ce1_isOSI {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsOSI (ce1PMF hρ0 hρ1).toMeasure ce1Ω 1 1 ρ := by
  let p := ce1PMF hρ0 hρ1
  have hp : (p 0).toReal = 1 - ρ ∧ (p 1).toReal = ρ / 2 ∧ (p 2).toReal = ρ / 2 := by
    simp only [p, ce1PMF, ce1Weight, PMF.ofFintype_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)⟩
  dsimp only [p] at hp
  rw [isOSI_iff]
  refine ⟨PMF.toMeasure.isProbabilityMeasure p, le_rfl, by omega, by omega, zero_lt_one, le_rfl,
    hρ0.le, hρ1, measurable_of_countable ce1Ω, fun i j ↦ ?_, fun V _ ↦ ?_⟩
  · refine ⟨Integrable.of_finite, ?_⟩
    rw [PMF.integral_eq_sum, Fin.sum_univ_three]
    simp only [smul_eq_mul, hp.1, hp.2.1, hp.2.2]
    fin_cases i <;> fin_cases j <;> simp [ce1Ω, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hmem0 : (0 : Fin 3) ∈
        {ω : Fin 3 | ∀ x ∈ V, 1 * ‖x‖ ^ 2 ≤ ‖(ce1Ω ω).transpose.toEuclideanLin x‖ ^ 2} := by
      intro x _; simp [ce1Ω, Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have h0_eq : p.toMeasure.real ({0} : Set (Fin 3)) = 1 - ρ := by
      rw [measureReal_def, PMF.toMeasure_apply_singleton p 0 (MeasurableSet.singleton 0), hp.1]
    exact h0_eq.symm.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem0))

private lemma ce1_sketch_values {xtilde : Fin 3 → EuclideanSpace ℝ (Fin 1)}
    (hxtilde : ∀ ω, ((ce1Ω ω).transpose * ce1A).IsLeastSquaresSol
      ((ce1Ω ω).transpose.toEuclideanLin ce1B) (xtilde ω)) :
    ‖ce1A.toEuclideanLin (xtilde 0) - ce1B‖ / ‖ce1A.toEuclideanLin 0 - ce1B‖ = 1 ∧
      ‖ce1A.toEuclideanLin (xtilde 1) - ce1B‖ / ‖ce1A.toEuclideanLin 0 - ce1B‖ = Real.sqrt 2 ∧
      ‖ce1A.toEuclideanLin (xtilde 2) - ce1B‖ / ‖ce1A.toEuclideanLin 0 - ce1B‖ = Real.sqrt 2 := by
  have hx (ω : Fin 3) : (xtilde ω).ofLp 0 = (![(0 : ℝ), 1, -1] : Fin 3 → ℝ) ω := by
    have hx_val (k : Fin 3) :=
      congrFun (Matrix.isLeastSquaresSol_iff_normal_mulVec.mp (hxtilde k)) 0
    fin_cases ω
    · have h0 := hx_val 0
      simp only [ce1Ω, ce1A, ce1B, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_zero, mul_one, add_zero, zero_add] at h0
      change (xtilde 0).ofLp 0 = 0; linarith
    · have h0 := hx_val 1
      simp only [ce1Ω, ce1A, ce1B, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, mul_zero, mul_one,
        add_zero, zero_add] at h0
      change (xtilde 1).ofLp 0 = 1; linarith
    · have h0 := hx_val 2
      simp only [ce1Ω, ce1A, ce1B, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, neg_mul, mul_zero,
        mul_one, add_zero, zero_add] at h0
      change (xtilde 2).ofLp 0 = -1; linarith
  have hsq0 : ‖ce1A.toEuclideanLin (xtilde 0) - ce1B‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ce1A, ce1B, hx 0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
  have hsq1 : ‖ce1A.toEuclideanLin (xtilde 1) - ce1B‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ce1A, ce1B, hx 1, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]; norm_num
  have hsq2 : ‖ce1A.toEuclideanLin (xtilde 2) - ce1B‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ce1A, ce1B, hx 2, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]; norm_num
  rw [ce1_opt.2, div_one, div_one, div_one]
  exact ⟨by nlinarith [norm_nonneg (ce1A.toEuclideanLin (xtilde 0) - ce1B)],
    by rw [← Real.sqrt_sq (norm_nonneg _), hsq1],
    by rw [← Real.sqrt_sq (norm_nonneg _), hsq2]⟩

/-- **Theorem 3.1 (`thm:ls-counterexample`).** For every `ρ ∈ (0, 1)`, there exist a full-rank
matrix `A : Matrix (Fin 2) (Fin 1) ℝ`, a vector `b : EuclideanSpace ℝ (Fin 2)`, and a
`(1, 1, ρ)`-OSI `Ω : X → Matrix (Fin 2) (Fin 2) ℝ` on a probability space `(X, P)` such that
every sketch-and-solve estimator `xtilde` satisfies
`‖A xtilde ω - b‖ / ‖A 0 - b‖ = 1` with probability `1 - ρ` and `= √2` with probability `ρ`. -/
theorem exists_ls_counterexample {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P : Measure X)
      (A : Matrix (Fin 2) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (Ω : X → Matrix (Fin 2) (Fin 2) ℝ),
      Function.Injective A.toEuclideanLin ∧ IsOSI P Ω 1 1 ρ ∧
      A.IsLeastSquaresSol b 0 ∧ ‖A.toEuclideanLin 0 - b‖ = 1 ∧
      ∀ xtilde : X → EuclideanSpace ℝ (Fin 1),
        (∀ ω, ((Ω ω).transpose * A).IsLeastSquaresSol
          ((Ω ω).transpose.toEuclideanLin b) (xtilde ω)) →
        P.real {ω : X | ‖A.toEuclideanLin (xtilde ω) - b‖ / ‖A.toEuclideanLin 0 - b‖ = 1} = 1 - ρ ∧
        P.real {ω : X | ‖A.toEuclideanLin (xtilde ω) - b‖ / ‖A.toEuclideanLin 0 - b‖ =
          Real.sqrt 2} = ρ := by
  let p := ce1PMF hρ0 hρ1
  refine ⟨Fin 3, inferInstance, p.toMeasure, ce1A, ce1B, ce1Ω, ce1A_injective,
    ce1_isOSI hρ0 hρ1, ce1_opt.1, ce1_opt.2, fun xtilde hxtilde ↦ ?_⟩
  obtain ⟨hv0, hv1, hv2⟩ := ce1_sketch_values hxtilde
  have hne : (1 : ℝ) ≠ Real.sqrt 2 := by
    intro h; have hsq := congrArg (· ^ 2) h; rw [one_pow, Real.sq_sqrt zero_le_two] at hsq
    norm_num at hsq
  have hset1 : {ω : Fin 3 | ‖ce1A.toEuclideanLin (xtilde ω) - ce1B‖ /
      ‖ce1A.toEuclideanLin 0 - ce1B‖ = 1} = {0} := by
    ext ω; fin_cases ω <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hv0⟩
    · change ‖ce1A.toEuclideanLin (xtilde 1) - ce1B‖ /
          ‖ce1A.toEuclideanLin 0 - ce1B‖ = 1 ↔ (1 : Fin 3) = 0
      rw [hv1]; exact ⟨fun h ↦ absurd h hne.symm, by decide⟩
    · change ‖ce1A.toEuclideanLin (xtilde 2) - ce1B‖ /
          ‖ce1A.toEuclideanLin 0 - ce1B‖ = 1 ↔ (2 : Fin 3) = 0
      rw [hv2]; exact ⟨fun h ↦ absurd h hne.symm, by decide⟩
  have hset2 : {ω : Fin 3 | ‖ce1A.toEuclideanLin (xtilde ω) - ce1B‖ /
      ‖ce1A.toEuclideanLin 0 - ce1B‖ = Real.sqrt 2} = {1, 2} := by
    ext ω; fin_cases ω <;>
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    · change ‖ce1A.toEuclideanLin (xtilde 0) - ce1B‖ /
          ‖ce1A.toEuclideanLin 0 - ce1B‖ = Real.sqrt 2 ↔ (0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2
      rw [hv0]; exact ⟨fun h ↦ absurd h hne, by decide⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hv1⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hv2⟩
  rw [hset1, hset2]
  refine ⟨?_, ?_⟩
  · rw [measureReal_def, PMF.toMeasure_apply_singleton p 0 (MeasurableSet.singleton 0)]
    simp only [p, ce1PMF, ce1Weight, PMF.ofFintype_apply, Matrix.cons_val_zero]
    exact ENNReal.toReal_ofReal (by linarith)
  · have h12 : ({1, 2} : Set (Fin 3)) = (↑({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by ext; simp
    rw [h12, measureReal_def, PMF.toMeasure_apply_finset, Finset.sum_pair (by decide),
      ENNReal.toReal_add (PMF.apply_ne_top p 1) (PMF.apply_ne_top p 2)]
    simp only [p, ce1PMF, ce1Weight, PMF.ofFintype_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [ENNReal.toReal_ofReal (by linarith)]; ring

end Counterexample1

/-! ### 2. Globally Injective Counterexample for `(1, 1 - ε, 0)`-OSI (Theorem 3.2) -/

section Counterexample2

private noncomputable def ce2T (ε L : ℝ) : ℝ := 2 * L / ε

private noncomputable def ce2Weight (ε L : ℝ) : Bool → ℝ≥0∞
  | true => ENNReal.ofReal (1 / ce2T ε L)
  | false => ENNReal.ofReal (1 - 1 / ce2T ε L)

private noncomputable def ce2PMF {ε L : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hL : 1 ≤ L) :
    PMF Bool := by
  have ht2 : 2 < ce2T ε L := by rw [ce2T, lt_div_iff₀ hε0]; linarith
  have h1t0 : 0 < 1 / ce2T ε L := by positivity
  have h1t1 : 1 / ce2T ε L < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine PMF.ofFintype (ce2Weight ε L) ?_
  rw [Fintype.sum_bool]; simp only [ce2Weight]
  rw [← ENNReal.ofReal_add h1t0.le (sub_nonneg.mpr h1t1.le), add_sub_cancel, ENNReal.ofReal_one]

private noncomputable def ce2U (ε L : ℝ) : Bool → Fin 2 → ℝ
  | true => ![Real.sqrt (ce2T ε L / 2), Real.sqrt (ce2T ε L / 2)]
  | false => ![Real.sqrt (ce2T ε L / (2 * (ce2T ε L - 1))),
      -Real.sqrt (ce2T ε L / (2 * (ce2T ε L - 1)))]

private noncomputable def ce2Ω (ε L : ℝ) : Bool → Matrix (Fin 2) (Fin 3) ℝ := fun ω ↦
  Matrix.of ![![Real.sqrt (1 - ε), 0, Real.sqrt ε * ce2U ε L ω 0],
    ![0, Real.sqrt (1 - ε), Real.sqrt ε * ce2U ε L ω 1]]

private lemma ce2_gram_entry {ε L : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ω : Bool) (i j : Fin 2) :
    (ce2Ω ε L ω * (ce2Ω ε L ω).transpose) i j =
      (if i = j then 1 - ε else 0) + ε * (ce2U ε L ω i * ce2U ε L ω j) := by
  have hsqe : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, ce2Ω, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ↓reduceIte]
  · rw [Real.mul_self_sqrt (by linarith)]; ring_nf; rw [hsqe]
  · simp only [Fin.zero_ne_one, ↓reduceIte, zero_add]; ring_nf; rw [hsqe]
  · simp only [Fin.zero_ne_one.symm, ↓reduceIte, zero_add]; ring_nf; rw [hsqe]
  · rw [Real.mul_self_sqrt (by linarith)]; ring_nf; rw [hsqe]

private lemma ce2_isOSI {ε L : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hL : 1 ≤ L) :
    IsOSI (ce2PMF hε0 hε1 hL).toMeasure (ce2Ω ε L) 1 (1 - ε) 0 := by
  let p := ce2PMF hε0 hε1 hL
  let t := ce2T ε L
  have ht2 : 2 < t := by dsimp [t, ce2T]; rw [lt_div_iff₀ hε0]; linarith
  have ht0 : t ≠ 0 := by linarith
  have htm1 : t - 1 ≠ 0 := by linarith
  have h1t1 : 1 / t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hp : (p true).toReal = 1 / t ∧ (p false).toReal = 1 - 1 / t := by
    simp only [p, ce2PMF, ce2Weight, PMF.ofFintype_apply, t]
    exact ⟨ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (sub_nonneg.mpr h1t1.le)⟩
  dsimp only [p] at hp
  have hsq1e : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  rw [isOSI_iff]
  refine ⟨PMF.toMeasure.isProbabilityMeasure p, le_rfl, by omega, by omega, by linarith,
    by linarith, le_rfl, zero_lt_one, measurable_of_countable (ce2Ω ε L), fun i j ↦ ?_,
    fun V _ ↦ ?_⟩
  · refine ⟨Integrable.of_finite, ?_⟩
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [smul_eq_mul, hp.1, hp.2, ce2_gram_entry hε0 hε1]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, ce2U, ↓reduceIte, Matrix.one_apply_eq, Matrix.cons_val_zero]
      change 1 / t * (1 - ε + ε * (Real.sqrt (t / 2) * Real.sqrt (t / 2))) +
        (1 - 1 / t) * (1 - ε +
          ε * (Real.sqrt (t / (2 * (t - 1))) * Real.sqrt (t / (2 * (t - 1))))) = 1
      rw [Real.mul_self_sqrt (by positivity),
        Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))]
      field_simp [ht0, htm1]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, ce2U, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 1 / t * (0 + ε * (Real.sqrt (t / 2) * Real.sqrt (t / 2))) +
        (1 - 1 / t) * (0 +
          ε * (Real.sqrt (t / (2 * (t - 1))) * -Real.sqrt (t / (2 * (t - 1))))) = 0
      rw [mul_neg, Real.mul_self_sqrt (by positivity),
        Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))]
      field_simp [ht0, htm1]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, ce2U, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 1 / t * (0 + ε * (Real.sqrt (t / 2) * Real.sqrt (t / 2))) +
        (1 - 1 / t) * (0 +
          ε * (-Real.sqrt (t / (2 * (t - 1))) * Real.sqrt (t / (2 * (t - 1))))) = 0
      rw [neg_mul, Real.mul_self_sqrt (by positivity),
        Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))]
      field_simp [ht0, htm1]; ring
    · simp only [Fin.mk_one, ce2U, ↓reduceIte, Matrix.one_apply_eq, Matrix.cons_val_one]
      change 1 / t * (1 - ε + ε * (Real.sqrt (t / 2) * Real.sqrt (t / 2))) +
        (1 - 1 / t) * (1 - ε +
          ε * (-Real.sqrt (t / (2 * (t - 1))) * -Real.sqrt (t / (2 * (t - 1))))) = 1
      rw [neg_mul_neg, Real.mul_self_sqrt (by positivity),
        Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))]
      field_simp [ht0, htm1]; ring
  · have huniv : {ω : Bool | ∀ x ∈ V,
        (1 - ε) * ‖x‖ ^ 2 ≤ ‖(ce2Ω ε L ω).transpose.toEuclideanLin x‖ ^ 2} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro x _
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, ce2Ω, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_mul, add_zero,
        zero_add]
      rw [mul_pow, hsq1e, mul_pow, hsq1e]
      nlinarith [sq_nonneg (Real.sqrt ε * ce2U ε L ω 0 * x.ofLp 0 +
        Real.sqrt ε * ce2U ε L ω 1 * x.ofLp 1)]
    rw [huniv, sub_zero, measureReal_def, measure_univ, ENNReal.toReal_one]

private lemma ce2_true_bound {ε L : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hL : 1 ≤ L)
    {xtilde : Bool → EuclideanSpace ℝ (Fin 1)}
    (hxtilde : ∀ ω, ((ce2Ω ε L ω).transpose * ce1A).IsLeastSquaresSol
      ((ce2Ω ε L ω).transpose.toEuclideanLin ce1B) (xtilde ω)) :
    (1 + L ^ 2 / (1 + L) ^ 2) * ‖ce1A.toEuclideanLin 0 - ce1B‖ ^ 2 ≤
      ‖ce1A.toEuclideanLin (xtilde true) - ce1B‖ ^ 2 := by
  rw [ce1_opt.2, one_pow, mul_one]
  have het : ε * (ce2T ε L / 2) = L := by dsimp [ce2T]; field_simp [hε0.ne']
  have hnorm_eq := congrFun (Matrix.isLeastSquaresSol_iff_normal_mulVec.mp (hxtilde true)) 0
  simp only [ce2Ω, ce2U, ce1A, ce1B, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, zero_mul, mul_zero, mul_one, add_zero,
    zero_add] at hnorm_eq
  have hmul_eq : Real.sqrt ε * Real.sqrt (ce2T ε L / 2) *
      (Real.sqrt ε * Real.sqrt (ce2T ε L / 2)) = L := by
    calc Real.sqrt ε * Real.sqrt (ce2T ε L / 2) * (Real.sqrt ε * Real.sqrt (ce2T ε L / 2))
        = (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt (ce2T ε L / 2) * Real.sqrt (ce2T ε L / 2)) := by
            ring
      _ = L := by
          rw [Real.mul_self_sqrt hε0.le, Real.mul_self_sqrt (by dsimp [ce2T]; positivity), het]
  rw [Real.mul_self_sqrt (by linarith), hmul_eq] at hnorm_eq
  have hden_pos : 0 < 1 - ε + L := by linarith
  have hxval : (xtilde true).ofLp 0 = L / (1 - ε + L) :=
    (eq_div_iff hden_pos.ne').mpr ((mul_comm _ _).trans hnorm_eq)
  have hres : ‖ce1A.toEuclideanLin (xtilde true) - ce1B‖ ^ 2 = 1 + L ^ 2 / (1 - ε + L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    suffices (|L| / |1 - ε + L|) ^ 2 + 1 = 1 + L ^ 2 / (1 - ε + L) ^ 2 by
      simpa [ce1A, ce1B, hxval, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct] using this
    rw [div_pow, sq_abs, sq_abs]; ring
  rw [hres]
  refine add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg L) (sq_pos_of_pos hden_pos) ?_) 1
  exact sq_le_sq.mpr (by rw [abs_of_pos hden_pos, abs_of_pos (by linarith)]; linarith)

/-- **Theorem 3.2 (`thm:ls-stronger`).** For every `ε ∈ (0, 1)` and `L ≥ 1`, there exist a full-rank
matrix `A : Matrix (Fin 2) (Fin 1) ℝ`, a vector `b : EuclideanSpace ℝ (Fin 2)`, and a globally
injective `(1, 1 - ε, 0)`-OSI `Ω : X → Matrix (Fin 2) (Fin 3) ℝ` such that every sketch-and-solve
estimator `xtilde` incurs squared residual at least `(1 + L ^ 2 / (1 + L) ^ 2) * ‖A 0 - b‖ ^ 2`
with probability at least `ε / (2 * L)`. -/
theorem exists_ls_stronger_counterexample {ε L : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hL : 1 ≤ L) :
    ∃ (X : Type) (_ : MeasurableSpace X) (P : Measure X)
      (A : Matrix (Fin 2) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (Ω : X → Matrix (Fin 2) (Fin 3) ℝ),
      Function.Injective A.toEuclideanLin ∧
      IsOSI P Ω 1 (1 - ε) 0 ∧
      A.IsLeastSquaresSol b 0 ∧
      ‖A.toEuclideanLin 0 - b‖ ^ 2 = 1 ∧
      ∀ xtilde : X → EuclideanSpace ℝ (Fin 1),
        (∀ ω, ((Ω ω).transpose * A).IsLeastSquaresSol
          ((Ω ω).transpose.toEuclideanLin b) (xtilde ω)) →
        ε / (2 * L) ≤
          P.real {ω : X | (1 + L ^ 2 / (1 + L) ^ 2) * ‖A.toEuclideanLin 0 - b‖ ^ 2 ≤
            ‖A.toEuclideanLin (xtilde ω) - b‖ ^ 2} := by
  let p := ce2PMF hε0 hε1 hL
  refine ⟨Bool, inferInstance, p.toMeasure, ce1A, ce1B, ce2Ω ε L, ce1A_injective,
    ce2_isOSI hε0 hε1 hL, ce1_opt.1, by rw [ce1_opt.2, one_pow], fun xtilde hxtilde ↦ ?_⟩
  have hmem : true ∈ {ω : Bool | (1 + L ^ 2 / (1 + L) ^ 2) * ‖ce1A.toEuclideanLin 0 - ce1B‖ ^ 2 ≤
      ‖ce1A.toEuclideanLin (xtilde ω) - ce1B‖ ^ 2} := ce2_true_bound hε0 hε1 hL hxtilde
  have ht0 : 0 < 1 / ce2T ε L := by dsimp [ce2T]; positivity
  have hptrue : p.toMeasure.real ({true} : Set Bool) = ε / (2 * L) := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton p true (MeasurableSet.singleton true)]
    simp only [p, ce2PMF, ce2Weight, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal ht0.le]; dsimp [ce2T]
    field_simp [hε0.ne', (show L ≠ 0 by linarith)]
  exact hptrue.symm.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hmem))

end Counterexample2

/-! ### 3. Relative-Error Guarantee via `(d + 1)`-Dimensional Injectivity (Proposition 3.3) -/

section PositiveLS

private lemma exists_orthonormal_range_matrix {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : Function.Injective A.toEuclideanLin) :
    ∃ Q : Matrix (Fin n) (Fin d) ℝ,
      (∀ z : EuclideanSpace ℝ (Fin d), ‖Q.toEuclideanLin z‖ = ‖z‖) ∧
      LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  let R_A : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range A.toEuclideanLin
  have hfin : Module.finrank ℝ R_A = d := by
    rw [LinearMap.finrank_range_of_inj hA, finrank_euclideanSpace_fin]
  let e : OrthonormalBasis (Fin d) ℝ R_A := (stdOrthonormalBasis ℝ R_A).reindex (finCongr hfin)
  let Q : Matrix (Fin n) (Fin d) ℝ :=
    Matrix.of fun i j ↦ (e j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hQ_sum (z : EuclideanSpace ℝ (Fin d)) :
      Q.toEuclideanLin z = ∑ j : Fin d, z.ofLp j • (e j : EuclideanSpace ℝ (Fin n)) := by
    ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have horth_e (i j : Fin d) :
      ⟪(e i : EuclideanSpace ℝ (Fin n)), (e j : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal i j
  refine ⟨Q, fun z ↦ ?_, ?_⟩
  · have hsq : ‖Q.toEuclideanLin z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hQ_sum, sum_inner, EuclideanSpace.norm_sq_eq]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, horth_e,
        mul_ite, mul_one, mul_zero]
      simp [Finset.sum_ite_eq, sq]
    nlinarith [norm_nonneg (Q.toEuclideanLin z), norm_nonneg z]
  · change LinearMap.range Q.toEuclideanLin = R_A
    ext w; simp only [LinearMap.mem_range, hQ_sum]
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ Submodule.sum_mem R_A fun j _ ↦ R_A.smul_mem _ (e j).2, fun hw ↦ ?_⟩
    have hz : (WithLp.toLp 2 fun j ↦ ⟪e j, ⟨w, hw⟩⟫_ℝ) = e.repr ⟨w, hw⟩ := by
      ext j; exact (e.repr_apply_apply ⟨w, hw⟩ j).symm
    have hrepr : ∑ j : Fin d, (e.repr ⟨w, hw⟩).ofLp j • (e j : EuclideanSpace ℝ (Fin n)) = w := by
      have h := congrArg Subtype.val (e.sum_repr ⟨w, hw⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    exact ⟨WithLp.toLp 2 fun j ↦ ⟪e j, ⟨w, hw⟩⟫_ℝ, by rw [hz]; exact hrepr⟩

private lemma ls_min_norm_sq_eq_orth_proj {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin d) ℝ}
    (hQ_iso : ∀ z : EuclideanSpace ℝ (Fin d), ‖Q.toEuclideanLin z‖ = ‖z‖)
    (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin)
    {b : EuclideanSpace ℝ (Fin n)} {xstar : EuclideanSpace ℝ (Fin d)}
    (hxstar : A.IsLeastSquaresSol b xstar) :
    let zstar := Q.transpose.toEuclideanLin b
    let rstar := b - Q.toEuclideanLin zstar
    rstar ∈ (LinearMap.range Q.toEuclideanLin)ᗮ ∧
      ‖A.toEuclideanLin xstar - b‖ ^ 2 = ‖rstar‖ ^ 2 := by
  intro zstar rstar
  have horth : rstar ∈ (LinearMap.range Q.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨z, rfl⟩
    have hinner_iso : ⟪Q.toEuclideanLin z, Q.toEuclideanLin zstar⟫_ℝ = ⟪z, zstar⟫_ℝ := by
      have h1 := norm_add_sq_real (Q.toEuclideanLin z) (Q.toEuclideanLin zstar)
      have h2 := norm_add_sq_real z zstar
      rw [← map_add, hQ_iso, hQ_iso, hQ_iso] at h1; linarith
    have hadj : ⟪Q.toEuclideanLin z, b⟫_ℝ = ⟪z, zstar⟫_ℝ := by
      have h := LinearMap.adjoint_inner_right Q.toEuclideanLin z b
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h.symm
    dsimp [rstar]; rw [inner_sub_right, hadj, hinner_iso, sub_self]
  refine ⟨horth, ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, A.toEuclideanLin x₀ = Q.toEuclideanLin zstar := by
    change Q.toEuclideanLin zstar ∈ LinearMap.range A.toEuclideanLin
    rw [← hQ_range]; exact ⟨zstar, rfl⟩
  have hle1 : ‖A.toEuclideanLin xstar - b‖ ≤ ‖rstar‖ := by
    have h := hxstar x₀; rw [hx₀] at h; simpa [rstar, norm_sub_rev] using h
  have hdiff_mem : A.toEuclideanLin xstar - Q.toEuclideanLin zstar ∈
      LinearMap.range Q.toEuclideanLin :=
    hQ_range ▸ Submodule.sub_mem _ ⟨xstar, rfl⟩ ⟨x₀, hx₀⟩
  have hpyth : ‖A.toEuclideanLin xstar - b‖ ^ 2 =
      ‖A.toEuclideanLin xstar - Q.toEuclideanLin zstar‖ ^ 2 + ‖rstar‖ ^ 2 := by
    rw [show A.toEuclideanLin xstar - b =
        (A.toEuclideanLin xstar - Q.toEuclideanLin zstar) + (-rstar) by dsimp [rstar]; abel,
      norm_add_sq_real, inner_neg_right, (Submodule.mem_orthogonal _ _).mp horth _ hdiff_mem,
      neg_zero, mul_zero, add_zero, norm_neg]
  exact le_antisymm (pow_le_pow_left₀ (norm_nonneg _) hle1 2)
    (by linarith [sq_nonneg ‖A.toEuclideanLin xstar - Q.toEuclideanLin zstar‖])

private lemma ls_quad_scalar_bound {α t A₁ A₂ : ℝ} (hα : 0 < α) (ht : α ≤ t)
    (hA₂ : 0 ≤ A₂) (hA₁ : α * A₂ ≤ A₁)
    (hquad : ∀ s : ℝ, 0 ≤ (t - α) * s ^ 2 + 2 * A₁ * s + (A₁ - α * A₂)) :
    A₂ ≤ (t - α) / (4 * α) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp only [sub_self, zero_mul, zero_add, zero_div] at hquad ⊢
    have hA₁0 : A₁ = 0 := by
      by_contra hne
      have hpos : 0 < A₁ := lt_of_le_of_ne (le_trans (mul_nonneg hα.le hA₂) hA₁) (Ne.symm hne)
      have hbad := hquad (-(A₁ - α * A₂ + 1) / (2 * A₁))
      have heval : 2 * A₁ * (-(A₁ - α * A₂ + 1) / (2 * A₁)) + (A₁ - α * A₂) = -1 := by
        field_simp [hpos.ne']; ring
      linarith
    nlinarith
  · set D := t - α
    have hD : 0 < D := sub_pos.mpr hlt
    have hmul := mul_nonneg hD.le (hquad (-A₁ / D))
    have heval : D * (D * (-A₁ / D) ^ 2 + 2 * A₁ * (-A₁ / D) + (A₁ - α * A₂)) =
        D * A₁ - A₁ ^ 2 - α * D * A₂ := by field_simp [hD.ne']; ring
    rw [heval] at hmul
    have hsq : D * A₁ - A₁ ^ 2 ≤ D ^ 2 / 4 := by nlinarith [sq_nonneg (A₁ - D / 2)]
    rw [le_div_iff₀ (by positivity)]; nlinarith

private lemma ls_quad_on_subspace {n d k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin d) ℝ}
    (hQ_iso : ∀ z : EuclideanSpace ℝ (Fin d), ‖Q.toEuclideanLin z‖ = ‖z‖)
    (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin)
    {b : EuclideanSpace ℝ (Fin n)} {Ω : Matrix (Fin n) (Fin k) ℝ} {α : ℝ}
    (hE : ∀ u ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b},
      α * ‖u‖ ^ 2 ≤ ‖Ω.transpose.toEuclideanLin u‖ ^ 2)
    {y : EuclideanSpace ℝ (Fin n)} (hy_norm : ‖y‖ = 1)
    (hy_orth : y ∈ (LinearMap.range Q.toEuclideanLin)ᗮ)
    (hy_mem_U : y ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b})
    (v : Fin d → ℝ) (s : ℝ) :
    let S := Ω * Ω.transpose
    let M := Q.transpose * S * Q
    let g := (Q.transpose * S) *ᵥ y.ofLp
    let t := dotProduct y.ofLp (S *ᵥ y.ofLp)
    0 ≤ dotProduct v ((M - α • 1) *ᵥ v) + 2 * s * dotProduct v g + s ^ 2 * (t - α) := by
  intro S M g t
  have hS_symm : S.transpose = S := by simp [S, Matrix.transpose_mul]
  let u : EuclideanSpace ℝ (Fin n) := Q.toEuclideanLin (WithLp.toLp 2 v) + s • y
  have hu_mem : u ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b} :=
    Submodule.add_mem _ (Submodule.mem_sup_left (hQ_range ▸ ⟨WithLp.toLp 2 v, rfl⟩))
      (Submodule.smul_mem _ s hy_mem_U)
  have hu_norm_sq : ‖u‖ ^ 2 = dotProduct v v + s ^ 2 := by
    have horth_uv : ⟪Q.toEuclideanLin (WithLp.toLp 2 v), s • y⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.smul_mem _ s hy_orth) _ ⟨_, rfl⟩
    have hv_norm : ‖Q.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 = dotProduct v v := by
      rw [hQ_iso, EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    rw [norm_add_sq_real, horth_uv, mul_zero, add_zero, hv_norm, norm_smul, hy_norm,
      Real.norm_eq_abs, mul_one, sq_abs]
  have hΩu_norm_sq : ‖Ω.transpose.toEuclideanLin u‖ ^ 2 =
      dotProduct v (M *ᵥ v) + 2 * s * dotProduct v g + s ^ 2 * t := by
    have hnorm_dot : ‖Ω.transpose.toEuclideanLin u‖ ^ 2 =
        dotProduct (Q *ᵥ v + s • y.ofLp) (S *ᵥ (Q *ᵥ v + s • y.ofLp)) := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : Fin k, ‖(Ω.transpose.toEuclideanLin u).ofLp j‖ ^ 2 =
          dotProduct (Ω.transpose *ᵥ (Q *ᵥ v + s • y.ofLp))
            (Ω.transpose *ᵥ (Q *ᵥ v + s • y.ofLp)) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, u, sq]
      rw [hsum, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
    rw [hnorm_dot, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have ht1 : dotProduct (Q *ᵥ v) (S *ᵥ (Q *ᵥ v)) = dotProduct v (M *ᵥ v) := by
      symm; dsimp [M]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have ht2 : dotProduct (Q *ᵥ v) (S *ᵥ y.ofLp) = dotProduct v g := by
      symm; dsimp [g]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have ht3 : dotProduct y.ofLp (S *ᵥ (Q *ᵥ v)) = dotProduct v g := by
      rw [Matrix.dotProduct_mulVec, ← hS_symm, Matrix.vecMul_transpose, dotProduct_comm, ht2]
    rw [ht1, ht2, ht3]; dsimp [t]; ring
  have hsub_mul : dotProduct v ((M - α • 1) *ᵥ v) = dotProduct v (M *ᵥ v) - α * dotProduct v v := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hE_u := hE u hu_mem
  rw [hu_norm_sq, hΩu_norm_sq] at hE_u; linarith

private lemma ls_pointwise_error_bound {n d k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin d) ℝ}
    (hQ_iso : ∀ z : EuclideanSpace ℝ (Fin d), ‖Q.toEuclideanLin z‖ = ‖z‖)
    (hQ_range : LinearMap.range Q.toEuclideanLin = LinearMap.range A.toEuclideanLin)
    {b : EuclideanSpace ℝ (Fin n)} {xstar xtilde : EuclideanSpace ℝ (Fin d)}
    (hxstar : A.IsLeastSquaresSol b xstar)
    {Ω : Matrix (Fin n) (Fin k) ℝ}
    (hxtilde : (Ω.transpose * A).IsLeastSquaresSol (Ω.transpose.toEuclideanLin b) xtilde)
    {α : ℝ} (hα : 0 < α)
    (hE : ∀ u ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b},
      α * ‖u‖ ^ 2 ≤ ‖Ω.transpose.toEuclideanLin u‖ ^ 2) :
    let zstar := Q.transpose.toEuclideanLin b
    let rstar := b - Q.toEuclideanLin zstar
    rstar ≠ 0 →
      let y : EuclideanSpace ℝ (Fin n) := ‖rstar‖⁻¹ • rstar
      let t : ℝ := dotProduct y.ofLp ((Ω * Ω.transpose) *ᵥ y.ofLp)
      α ≤ t ∧
        ‖A.toEuclideanLin xtilde - b‖ ^ 2 ≤
          (1 + (t - α) / (4 * α)) * ‖A.toEuclideanLin xstar - b‖ ^ 2 := by
  intro zstar rstar hr y t
  obtain ⟨horth, hxstar_norm⟩ := ls_min_norm_sq_eq_orth_proj hQ_iso hQ_range hxstar
  have hr_pos : 0 < ‖rstar‖ := norm_pos_iff.mpr hr
  have hy_norm : ‖y‖ = 1 := norm_smul_inv_norm hr
  have hy_orth : y ∈ (LinearMap.range Q.toEuclideanLin)ᗮ := Submodule.smul_mem _ _ horth
  have hb_decomp : b = Q.toEuclideanLin zstar + ‖rstar‖ • y := by
    dsimp [y, rstar]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  have hy_mem_U : y ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b} :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
      (Submodule.mem_sup_left (hQ_range ▸ ⟨zstar, rfl⟩)))
  have hquad_all := ls_quad_on_subspace hQ_iso hQ_range hE hy_norm hy_orth hy_mem_U
  dsimp only at hquad_all
  let S : Matrix (Fin n) (Fin n) ℝ := Ω * Ω.transpose
  let M : Matrix (Fin d) (Fin d) ℝ := Q.transpose * S * Q
  let g : Fin d → ℝ := (Q.transpose * S) *ᵥ y.ofLp
  have ht_ge : α ≤ t := by
    have h0 := hquad_all 0 1
    simp only [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, mul_zero, one_pow,
      one_mul, zero_add] at h0; linarith
  refine ⟨ht_ge, ?_⟩
  have hM_pd : ∀ v : Fin d → ℝ, α * dotProduct v v ≤ dotProduct v (M *ᵥ v) := fun v ↦ by
    have h0 := hquad_all v 0
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at h0; linarith
  have hM_unit : IsUnit M.det := by
    have hinj : Function.Injective (Matrix.mulVecLin M) := by
      intro v₁ v₂ hv
      have hv0 : M *ᵥ (v₁ - v₂) = 0 := by
        rw [Matrix.mulVec_sub, show M *ᵥ v₁ = M *ᵥ v₂ from hv, sub_self]
      have hle := hM_pd (v₁ - v₂); rw [hv0, dotProduct_zero] at hle
      have hdot0 : dotProduct (v₁ - v₂) (v₁ - v₂) ≤ 0 := by nlinarith
      refine sub_eq_zero.mp (funext fun j ↦ sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _)))
      rw [sq]; exact le_trans (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg ((v₁ - v₂) i))
        (Finset.mem_univ j)) hdot0
    let e := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    refine Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix' e.symm.toLinearMap) ?_
    ext i j
    have hvec : ((LinearMap.toMatrix' e.symm.toLinearMap * M) *ᵥ
        Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ)) i =
        (Pi.single (M := fun _ : Fin d ↦ ℝ) j (1 : ℝ)) i := by
      rw [← Matrix.mulVec_mulVec]
      change (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)
        (e (Pi.single j (1 : ℝ)))) i = _
      rw [Matrix.toLin'_toMatrix', LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
    simpa [Matrix.mulVec_single, mul_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hvec
  obtain ⟨ztilde, hztilde⟩ : ∃ ztilde : EuclideanSpace ℝ (Fin d),
      Q.toEuclideanLin ztilde = A.toEuclideanLin xtilde := by
    change A.toEuclideanLin xtilde ∈ LinearMap.range Q.toEuclideanLin
    rw [hQ_range]; exact ⟨xtilde, rfl⟩
  have hztilde_ls : (Ω.transpose * Q).IsLeastSquaresSol (Ω.transpose.toEuclideanLin b) ztilde := by
    intro z
    obtain ⟨x, hx⟩ : ∃ x, A.toEuclideanLin x = Q.toEuclideanLin z := by
      change Q.toEuclideanLin z ∈ LinearMap.range A.toEuclideanLin
      rw [← hQ_range]; exact ⟨z, rfl⟩
    have h1 : (Ω.transpose * Q).toEuclideanLin ztilde =
        (Ω.transpose * A).toEuclideanLin xtilde := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hztilde]
    have h2 : (Ω.transpose * Q).toEuclideanLin z = (Ω.transpose * A).toEuclideanLin x := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hx]
    rw [h1, h2]; exact hxtilde x
  have hnorm_eq := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hztilde_ls
  let e_vec : Fin d → ℝ := (ztilde - zstar).ofLp
  have hMe : M *ᵥ e_vec = ‖rstar‖ • g := by
    have hL : ((Ω.transpose * Q)ᴴ * (Ω.transpose * Q)) *ᵥ ztilde.ofLp = M *ᵥ ztilde.ofLp := by
      simp [M, S, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_assoc]
    have hR : ((Ω.transpose * Q)ᴴ *ᵥ (Ω.transpose.toEuclideanLin b).ofLp) =
        M *ᵥ zstar.ofLp + ‖rstar‖ • g := by
      have hb_ofLp : b.ofLp = Q *ᵥ zstar.ofLp + ‖rstar‖ • y.ofLp := congrArg WithLp.ofLp hb_decomp
      calc ((Ω.transpose * Q)ᴴ *ᵥ (Ω.transpose.toEuclideanLin b).ofLp)
          = (Q.transpose * S) *ᵥ b.ofLp := by
              simp [S, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
                Matrix.mul_assoc, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
                Matrix.mulVec_mulVec]
        _ = M *ᵥ zstar.ofLp + ‖rstar‖ • g := by
              rw [hb_ofLp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [hL, hR] at hnorm_eq; change M *ᵥ (ztilde.ofLp - zstar.ofLp) = ‖rstar‖ • g
    rw [Matrix.mulVec_sub, hnorm_eq, add_sub_cancel_left]
  let w : Fin d → ℝ := M⁻¹ *ᵥ g
  have he_eq : e_vec = ‖rstar‖ • w := by
    rw [← Matrix.one_mulVec e_vec, ← Matrix.nonsing_inv_mul M hM_unit, ← Matrix.mulVec_mulVec,
      hMe, Matrix.mulVec_smul]
  have hMw : M *ᵥ w = g := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  let A₁ : ℝ := dotProduct g w
  let A₂ : ℝ := dotProduct w w
  have hA₂_nn : 0 ≤ A₂ := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w j)
  have hA₁_ge : α * A₂ ≤ A₁ := by
    have h := hM_pd w; rw [hMw] at h; change α * dotProduct w w ≤ dotProduct g w
    rw [dotProduct_comm g w]; exact h
  have hquad_w (s : ℝ) : 0 ≤ (t - α) * s ^ 2 + 2 * A₁ * s + (A₁ - α * A₂) := by
    have h := hquad_all w s
    have h1 : dotProduct w ((M - α • 1) *ᵥ w) = A₁ - α * A₂ := by
      rw [Matrix.sub_mulVec, hMw, dotProduct_sub, dotProduct_comm, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h1, dotProduct_comm w g] at h; linarith
  have hA₂_le : A₂ ≤ (t - α) / (4 * α) := ls_quad_scalar_bound hα ht_ge hA₂_nn hA₁_ge hquad_w
  have hres_split : ‖A.toEuclideanLin xtilde - b‖ ^ 2 = ‖rstar‖ ^ 2 + dotProduct e_vec e_vec := by
    have hvec : A.toEuclideanLin xtilde - b =
        Q.toEuclideanLin (ztilde - zstar) + (-(‖rstar‖ • y)) := by
      rw [← hztilde, hb_decomp, map_sub]; abel
    have horth_term : ⟪Q.toEuclideanLin (ztilde - zstar), -(‖rstar‖ • y)⟫_ℝ = 0 := by
      rw [inner_neg_right,
        (Submodule.mem_orthogonal _ _).mp (Submodule.smul_mem _ _ hy_orth) _ ⟨_, rfl⟩,
        neg_zero]
    have he_sq : ‖Q.toEuclideanLin (ztilde - zstar)‖ ^ 2 = dotProduct e_vec e_vec := by
      rw [hQ_iso, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hvec, norm_add_sq_real, horth_term, mul_zero, add_zero, norm_neg, norm_smul, hy_norm,
      Real.norm_eq_abs, abs_of_pos hr_pos, mul_one, he_sq, add_comm]
  have he_dot : dotProduct e_vec e_vec = ‖rstar‖ ^ 2 * A₂ := by
    rw [he_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; dsimp [A₂]; ring
  rw [hres_split, he_dot, hxstar_norm]; nlinarith [sq_nonneg ‖rstar‖]

private lemma ls_markov_tail_bound {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {t : X → ℝ} (ht_int : Integrable t P)
    (ht_exp : ∫ ω, t ω ∂P = 1) (ht_nn : ∀ ω, 0 ≤ t ω)
    {E : Set X} (hE_meas : MeasurableSet E)
    {α δ η : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hη0 : 0 < η)
    (hE_prob : 1 - δ ≤ P.real E) (ht_on_E : ∀ ω ∈ E, α ≤ t ω) :
    P.real (E ∩ {ω : X | (1 - α + α * δ) / η < t ω - α}) ≤ η := by
  let num := 1 - α + α * δ
  have hnum_nn : 0 ≤ num := by dsimp [num]; nlinarith
  have hint_sub : IntegrableOn (fun ω ↦ t ω - α) E P :=
    (ht_int.sub (integrable_const α)).integrableOn
  have hint_le : ∫ ω in E, (t ω - α) ∂P ≤ num := by
    rw [integral_sub ht_int.integrableOn (integrable_const α).integrableOn, setIntegral_const,
      smul_eq_mul]
    have ht_set : ∫ ω in E, t ω ∂P ≤ 1 :=
      (setIntegral_le_integral ht_int (ae_of_all P ht_nn)).trans_eq ht_exp
    have hα_set : (1 - δ) * α ≤ P.real E * α := mul_le_mul_of_nonneg_right hE_prob hα0.le
    dsimp [num]; linarith
  rcases hnum_nn.eq_or_lt with hnum0 | hnum_pos
  · have hzero_int : ∫ ω in E, (t ω - α) ∂P = 0 :=
      le_antisymm (hint_le.trans_eq hnum0.symm)
        (setIntegral_nonneg hE_meas fun ω hω ↦ sub_nonneg.mpr (ht_on_E ω hω))
    have hae0 : (fun ω ↦ t ω - α) =ᵐ[P.restrict E] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hE_meas).mpr (ae_of_all P fun ω hω ↦ sub_nonneg.mpr (ht_on_E ω hω)))
        hint_sub).mp hzero_int
    have hnull : P.restrict E {ω : X | 0 < t ω - α} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) hae0
      simp only [Set.mem_ofPred_eq] at hω; simp [hω.ne']
    have hsub : E ∩ {ω : X | num / η < t ω - α} ⊆ E ∩ {ω : X | 0 < t ω - α} := fun ω ⟨hE, ht⟩ ↦
      ⟨hE, by rw [← hnum0, zero_div] at ht; exact ht⟩
    have hzero_real : P.real (E ∩ {ω : X | 0 < t ω - α}) = 0 := by
      rw [measureReal_def, Set.inter_comm, ← Measure.restrict_apply' hE_meas, hnull,
        ENNReal.toReal_zero]
    exact (measureReal_mono hsub).trans (hzero_real.trans_le hη0.le)
  · set c := num / η
    have hc_pos : 0 < c := div_pos hnum_pos hη0
    let f : X → ℝ := fun ω ↦ max (t ω - α) 0
    have hf_int : Integrable f (P.restrict E) :=
      ((ht_int.sub (integrable_const α)).sup (integrable_const 0)).integrableOn
    have hf_int_eq : ∫ ω, f ω ∂(P.restrict E) = ∫ ω in E, (t ω - α) ∂P :=
      setIntegral_congr_fun hE_meas fun ω hω ↦ max_eq_left (sub_nonneg.mpr (ht_on_E ω hω))
    have hsub : E ∩ {ω : X | c < t ω - α} ⊆ {ω : X | c ≤ f ω} ∩ E := fun ω ⟨hE, ht⟩ ↦
      ⟨le_max_of_le_left (show c ≤ t ω - α from ht.le), hE⟩
    have hmul_le : c * P.real (E ∩ {ω : X | c < t ω - α}) ≤ c * η := by
      calc c * P.real (E ∩ {ω : X | c < t ω - α})
          ≤ c * P.real ({ω : X | c ≤ f ω} ∩ E) :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le
        _ = c * (P.restrict E).real {ω : X | c ≤ f ω} := by
            rw [measureReal_def, measureReal_def, Measure.restrict_apply' hE_meas]
        _ ≤ ∫ ω in E, (t ω - α) ∂P := by
            rw [← hf_int_eq]
            exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ le_max_right _ _) hf_int c
        _ ≤ num := hint_le
        _ = c * η := by dsimp [c]; field_simp [hη0.ne']
    exact le_of_mul_le_mul_left hmul_le hc_pos

private lemma integrable_sum_fun {X ι : Type*} [MeasurableSpace X] {P : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {X ι : Type*} [MeasurableSpace X] {P : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsub : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_fun s hsub), ih hsub]

private lemma ls_zero_residual_bound {n d k : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {Ω : Matrix (Fin n) (Fin k) ℝ} {α : ℝ}
    {xtilde : EuclideanSpace ℝ (Fin d)}
    (hA : Function.Injective A.toEuclideanLin) (hα0 : 0 < α)
    (hb_mem : b ∈ LinearMap.range A.toEuclideanLin)
    (hxtilde : (Ω.transpose * A).IsLeastSquaresSol (Ω.transpose.toEuclideanLin b) xtilde)
    (hω : ∀ u ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b},
      α * ‖u‖ ^ 2 ≤ ‖Ω.transpose.toEuclideanLin u‖ ^ 2) :
    A.toEuclideanLin xtilde = b := by
  obtain ⟨xb, hxb⟩ := hb_mem
  have hΩA_inj : Function.Injective (Ω.transpose * A).toEuclideanLin := by
    intro x₁ x₂ hx
    have hdiff : (Ω.transpose * A).toEuclideanLin (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    have hle := hω _ (Submodule.mem_sup_left ⟨x₁ - x₂, rfl⟩)
    have h0 : Ω.transpose.toEuclideanLin (A.toEuclideanLin (x₁ - x₂)) = 0 := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hdiff
    rw [h0, norm_zero, zero_pow two_ne_zero] at hle
    have hsq0 : ‖A.toEuclideanLin (x₁ - x₂)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hα0
    have hnorm0 : ‖A.toEuclideanLin (x₁ - x₂)‖ = 0 := by
      nlinarith [norm_nonneg (A.toEuclideanLin (x₁ - x₂))]
    exact sub_eq_zero.mp (hA (by rw [norm_eq_zero.mp hnorm0, map_zero]))
  have hnorm_eq := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hxtilde
  have hb_norm_eq : ((Ω.transpose * A)ᴴ * (Ω.transpose * A)) *ᵥ xb.ofLp =
      (Ω.transpose * A)ᴴ *ᵥ (Ω.transpose.toEuclideanLin b).ofLp := by
    have h1 : (Ω.transpose * A).toEuclideanLin xb = Ω.transpose.toEuclideanLin b := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hxb]
    rw [← Matrix.mulVec_mulVec, show ((Ω.transpose * A) *ᵥ xb.ofLp) =
      ((Ω.transpose * A).toEuclideanLin xb).ofLp from rfl, h1]
  have hdiff_norm : ((Ω.transpose * A)ᴴ * (Ω.transpose * A)) *ᵥ (xtilde - xb).ofLp = 0 := by
    change ((Ω.transpose * A)ᴴ * (Ω.transpose * A)) *ᵥ (xtilde.ofLp - xb.ofLp) = 0
    rw [Matrix.mulVec_sub, hnorm_eq, hb_norm_eq, sub_self]
  have h0' : (Ω.transpose * A)ᴴ.toEuclideanLin ((Ω.transpose * A).toEuclideanLin (xtilde - xb)) =
      0 := by
    have h0 : ((Ω.transpose * A)ᴴ * (Ω.transpose * A)).toEuclideanLin (xtilde - xb) = 0 :=
      WithLp.ofLp_injective 2 hdiff_norm
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using h0
  have hinner0 : ⟪(Ω.transpose * A).toEuclideanLin (xtilde - xb),
      (Ω.transpose * A).toEuclideanLin (xtilde - xb)⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h0',
      inner_zero_right]
  have h0'' : (Ω.transpose * A).toEuclideanLin (xtilde - xb) = 0 := inner_self_eq_zero.mp hinner0
  rw [sub_eq_zero.mp (hΩA_inj (h0''.trans (map_zero _).symm)), hxb]

/-- **Proposition 3.3 (`prop:ls-p-one`, general subspace-injectivity form).** Let
`A : Matrix (Fin n) (Fin d) ℝ` have full column rank, `b : EuclideanSpace ℝ (Fin n)`, and
`U := LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}`. Suppose `Ω` is isotropic
(`𝔼[Ω Ωᵀ] = I_n`) and preserves squared Euclidean norms on `U` up to factor `α ∈ (0, 1]` with
probability at least `1 - δ`. Then for every `η ∈ (0, 1)`, any sketch-and-solve estimator `xtilde`
and exact least-squares minimizer `xstar` satisfy
`‖A xtilde - b‖ ^ 2 ≤ (1 + (1 - α + α * δ) / (4 * α * η)) * ‖A xstar - b‖ ^ 2`
with probability at least `1 - δ - η`. -/
theorem ls_relative_error_of_subspace_injectivity
    {X : Type*} [MeasurableSpace X] {n d k : ℕ}
    {P : Measure X} {A : Matrix (Fin n) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {Ω : X → Matrix (Fin n) (Fin k) ℝ} {α δ η : ℝ}
    {xstar : EuclideanSpace ℝ (Fin d)} {xtilde : X → EuclideanSpace ℝ (Fin d)}
    (hP : IsProbabilityMeasure P) (hA : Function.Injective A.toEuclideanLin) (hΩ : Measurable Ω)
    (hiso : ∀ i j : Fin n, Integrable (fun ω ↦ (Ω ω * (Ω ω).transpose) i j) P ∧
      (∫ ω, (Ω ω * (Ω ω).transpose) i j ∂P) = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hinj : 1 - δ ≤ P.real {ω : X | ∀ u ∈ LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b},
      α * ‖u‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin u‖ ^ 2})
    (hxstar : A.IsLeastSquaresSol b xstar)
    (hxtilde : ∀ ω : X, ((Ω ω).transpose * A).IsLeastSquaresSol
      ((Ω ω).transpose.toEuclideanLin b) (xtilde ω)) :
    1 - δ - η ≤ P.real {ω : X | ‖A.toEuclideanLin (xtilde ω) - b‖ ^ 2 ≤
      (1 + (1 - α + α * δ) / (4 * α * η)) * ‖A.toEuclideanLin xstar - b‖ ^ 2} := by
  let U := LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b}
  let E := {ω : X | ∀ u ∈ U, α * ‖u‖ ^ 2 ≤ ‖(Ω ω).transpose.toEuclideanLin u‖ ^ 2}
  let G := {ω : X | ‖A.toEuclideanLin (xtilde ω) - b‖ ^ 2 ≤
    (1 + (1 - α + α * δ) / (4 * α * η)) * ‖A.toEuclideanLin xstar - b‖ ^ 2}
  obtain ⟨Q, hQ_iso, hQ_range⟩ := exists_orthonormal_range_matrix hA
  let zstar := Q.transpose.toEuclideanLin b
  let rstar := b - Q.toEuclideanLin zstar
  obtain ⟨_, hxstar_norm⟩ := ls_min_norm_sq_eq_orth_proj hQ_iso hQ_range hxstar
  by_cases hr : rstar = 0
  · have hb_mem : b ∈ LinearMap.range A.toEuclideanLin :=
      hQ_range ▸ ⟨zstar, (sub_eq_zero.mp hr).symm⟩
    have hE_sub_G : E ⊆ G := by
      intro ω hω; simp only [G, Set.mem_ofPred_eq]
      have hxstar0 : ‖A.toEuclideanLin xstar - b‖ ^ 2 = 0 := by
        rw [hxstar_norm]; change ‖rstar‖ ^ 2 = 0; rw [hr, norm_zero, zero_pow two_ne_zero]
      rw [hxstar0, mul_zero, ls_zero_residual_bound hA hα0 hb_mem (hxtilde ω) hω, sub_self,
        norm_zero, zero_pow two_ne_zero]
    linarith [measureReal_mono (μ := P) hE_sub_G]
  · let y : EuclideanSpace ℝ (Fin n) := ‖rstar‖⁻¹ • rstar
    let t : X → ℝ := fun ω ↦ dotProduct y.ofLp ((Ω ω * (Ω ω).transpose) *ᵥ y.ofLp)
    have ht_expand : t = fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
        y.ofLp i * y.ofLp j * (Ω ω * (Ω ω).transpose) i j := by
      ext ω; simp only [t, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have ht_int : Integrable t P :=
      ht_expand ▸ integrable_sum_fun _ fun i _ ↦
        integrable_sum_fun _ fun j _ ↦ (hiso i j).1.const_mul _
    have ht_exp : ∫ ω, t ω ∂P = 1 := by
      rw [ht_expand, integral_sum_fun _ fun i _ ↦
        integrable_sum_fun _ fun j _ ↦ (hiso i j).1.const_mul _]
      have hinner_sum (i : Fin n) :
          (∫ ω, ∑ j : Fin n, y.ofLp i * y.ofLp j * (Ω ω * (Ω ω).transpose) i j ∂P) =
            y.ofLp i * y.ofLp i := by
        rw [integral_sum_fun _ fun j _ ↦ (hiso i j).1.const_mul _]
        simp_rw [integral_const_mul, (hiso i _).2]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
      simp_rw [hinner_sum]
      have hy1 : ‖y‖ ^ 2 = 1 := by
        change ‖‖rstar‖⁻¹ • rstar‖ ^ 2 = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hr)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr), one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hy1; simpa [sq] using hy1
    have ht_nn (ω : X) : 0 ≤ t ω := by
      have hnorm : ‖(Ω ω).transpose.toEuclideanLin y‖ ^ 2 = t ω := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ j : Fin k, ‖((Ω ω).transpose.toEuclideanLin y).ofLp j‖ ^ 2 =
            dotProduct ((Ω ω).transpose *ᵥ y.ofLp) ((Ω ω).transpose *ᵥ y.ofLp) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sq]
        rw [hsum, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          dotProduct_comm]
      rw [← hnorm]; exact sq_nonneg _
    have htail := ls_markov_tail_bound ht_int ht_exp ht_nn
      (measurableSet_subspaceLowerBound hΩ U α) hα0 hα1 hδ0 hη0 hinj
      fun ω hω ↦ (ls_pointwise_error_bound hQ_iso hQ_range hxstar (hxtilde ω) hα0 hω hr).1
    let c := (1 - α + α * δ) / η
    let B := E ∩ {ω : X | c < t ω - α}
    have hE_sub : E \ B ⊆ G := by
      intro ω ⟨hωE, hωnB⟩
      have htle : t ω - α ≤ c := by by_contra hlt; exact hωnB ⟨hωE, not_le.mp hlt⟩
      have hpt := (ls_pointwise_error_bound hQ_iso hQ_range hxstar (hxtilde ω) hα0 hωE hr).2
      have hdiv : (t ω - α) / (4 * α) ≤ (1 - α + α * δ) / (4 * α * η) :=
        (div_le_div_of_nonneg_right htle (by positivity)).trans_eq
          (by dsimp [c]; field_simp [hα0.ne', hη0.ne'])
      exact hpt.trans (mul_le_mul_of_nonneg_right (add_le_add_right hdiv 1) (sq_nonneg _))
    have hunion : E ⊆ (E \ B) ∪ B := fun ω hω ↦ by
      by_cases hB : ω ∈ B
      · exact Or.inr hB
      · exact Or.inl ⟨hω, hB⟩
    have hE_le : P.real E ≤ P.real (E \ B) + P.real B :=
      (measureReal_mono hunion).trans (measureReal_union_le (E \ B) B)
    have hE_pos : 0 < P.real E := (sub_pos.mpr hδ1).trans_le hinj
    have hB_lt_one : P.real B < 1 := htail.trans_lt hη1
    linarith [measureReal_mono (μ := P) hE_sub, hE_pos, hB_lt_one]

/-- **Proposition 3.3 (`prop:ls-p-one`, `(d + 1, α, δ)`-OSI specialization).** Every
`(d + 1, α, δ)`-OSI sketch `Ω` satisfies the relative-error bound of
`ls_relative_error_of_subspace_injectivity` for every full-column-rank matrix
`A : Matrix (Fin n) (Fin d) ℝ` and right-hand side `b : EuclideanSpace ℝ (Fin n)`. -/
theorem ls_relative_error_of_isOSI
    {X : Type*} [MeasurableSpace X] {n d k : ℕ}
    {P : Measure X} {A : Matrix (Fin n) (Fin d) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {Ω : X → Matrix (Fin n) (Fin k) ℝ} {α δ η : ℝ}
    {xstar : EuclideanSpace ℝ (Fin d)} {xtilde : X → EuclideanSpace ℝ (Fin d)}
    (hA : Function.Injective A.toEuclideanLin)
    (hOSI : IsOSI P Ω (d + 1) α δ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hxstar : A.IsLeastSquaresSol b xstar)
    (hxtilde : ∀ ω : X, ((Ω ω).transpose * A).IsLeastSquaresSol
      ((Ω ω).transpose.toEuclideanLin b) (xtilde ω)) :
    1 - δ - η ≤ P.real {ω : X | ‖A.toEuclideanLin (xtilde ω) - b‖ ^ 2 ≤
      (1 + (1 - α + α * δ) / (4 * α * η)) * ‖A.toEuclideanLin xstar - b‖ ^ 2} := by
  have hU_dim : Module.finrank ℝ
      (LinearMap.range A.toEuclideanLin ⊔ Submodule.span ℝ {b} :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ d + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range A.toEuclideanLin) (Submodule.span ℝ {b})
    have hrange : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = d := by
      rw [LinearMap.finrank_range_of_inj hA, finrank_euclideanSpace_fin]
    have hspan : Module.finrank ℝ (Submodule.span ℝ {b}) ≤ 1 := by
      by_cases hb : b = 0
      · rw [hb, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
      · exact (finrank_span_singleton hb).le
    omega
  have hinj := hOSI.prob_subspace_ge_of_finrank_le hU_dim
  rw [isOSI_iff] at hOSI
  obtain ⟨hP, _, _, _, hα0, hα1, hδ0, hδ1, hΩ, hiso, _⟩ := hOSI
  exact ls_relative_error_of_subspace_injectivity hP hA hΩ hiso hα0 hα1 hδ0 hδ1 hη0 hη1 hinj
    hxstar hxtilde

end PositiveLS

end Papers.arxiv_2604_10215
