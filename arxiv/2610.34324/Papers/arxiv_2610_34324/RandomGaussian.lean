module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Elliptope.ExtremePoints
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2610_34324.RandomDefs

import PaperLib.Probability.RandomMatrix.GaussianComparison
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Orthogonal Ensemble: Diagonal Removal, Operator Norm & Quadratic Forms

This module formalizes the GOE ensemble infrastructure and core bounds needed for Step 1 of the
random graph Max-Cut rank lower bound:

1. **GOE and zero-diagonal GOE ensembles**: `MaxCut.goeMeasure`, `MaxCut.goeMatrix` (symmetric
   normalized GOE matrix with diagonal variance `2 / n` and off-diagonal variance `1 / n`), and
   `MaxCut.zeroDiagGoeMatrix` (zero-diagonal Gaussian Wigner matrix on `MaxCut.PairIdx n`).
2. **Diagonal removal**: `MaxCut.integral_lowRankMax_goeMatrix_eq_zeroDiag` reduces
   `𝔼[lowRankMax (goeMatrix n ξ) r]` to `𝔼[lowRankMax (zeroDiagGoeMatrix n g) r]` for `1 ≤ r`.
3. **Expected operator norm**: `MaxCut.integral_l2_opNorm_goeMatrix_le` proves
   `𝔼[‖goeMatrix n ξ‖_op] ≤ 2 √2`.
4. **Gaussian quadratic-form norm bound**: `MaxCut.integral_sqrt_quadForm_le_gaussianNormRatio`
   proves `𝔼[√(gᵀ Q g)] ≤ c_r` for every `r × r` PSD matrix `Q` of trace `1`.

## Main declarations

* `MaxCut.goeMeasure`, `MaxCut.goeMatrix`, `MaxCut.goeMatrix_isSymm`, `MaxCut.measurable_goeMatrix`
* `MaxCut.zeroDiagGoeMatrix`, `MaxCut.zeroDiagGoeMatrix_isSymm`,
  `MaxCut.measurable_zeroDiagGoeMatrix`
* `MaxCut.integrable_lowRankMax_goeMatrix`, `MaxCut.integrable_lowRankMax_zeroDiagGoeMatrix`,
  `MaxCut.integral_lowRankMax_goeMatrix_eq_zeroDiag`
* `MaxCut.integrable_opNorm_goeMatrix`, `MaxCut.integral_l2_opNorm_goeMatrix_le`
* `MaxCut.integral_sqrt_quadForm_le_gaussianNormRatio`

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`, Step 1
(normalized GOE definition, reduction to zero-diagonal Gaussian entries, and quadratic form
expectation bound; the Step 1 upper bound itself lives in `RandomGaussianBound.lean`).

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. GOE & Zero-Diagonal GOE Ensembles -/

section GoeEnsemble

/-- The standard i.i.d. Gaussian product measure on `Matrix.UpperTriIdx n`. -/
def goeMeasure (n : ℕ) : Measure (Matrix.UpperTriIdx n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- Definitional equation for `MaxCut.goeMeasure`. -/
theorem goeMeasure_def (n : ℕ) :
    goeMeasure n = Measure.pi fun _ : Matrix.UpperTriIdx n ↦ gaussianReal 0 1 := rfl

instance isProbabilityMeasure_goeMeasure (n : ℕ) : IsProbabilityMeasure (goeMeasure n) := by
  rw [goeMeasure_def]; infer_instance

/-- The normalized GOE real symmetric `n × n` matrix associated to `ξ : Matrix.UpperTriIdx n → ℝ`,
with diagonal entries `√(2 / n) * ξ (i, i)` and off-diagonal entries `ξ (min i j, max i j) / √n`. -/
def goeMatrix (n : ℕ) (ξ : Matrix.UpperTriIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt (2 / n) * ξ ⟨(i, i), le_rfl⟩
    else ξ ⟨(min i j, max i j), min_le_max⟩ / Real.sqrt n

/-- Definitional equation for `MaxCut.goeMatrix`. -/
theorem goeMatrix_def (n : ℕ) (ξ : Matrix.UpperTriIdx n → ℝ) :
    goeMatrix n ξ = Matrix.of fun i j ↦
      if i = j then Real.sqrt (2 / n) * ξ ⟨(i, i), le_rfl⟩
      else ξ ⟨(min i j, max i j), min_le_max⟩ / Real.sqrt n := rfl

@[simp, grind =]
theorem goeMatrix_apply_self (n : ℕ) (ξ : Matrix.UpperTriIdx n → ℝ) (i : Fin n) :
    goeMatrix n ξ i i = Real.sqrt (2 / n) * ξ ⟨(i, i), le_rfl⟩ := by simp [goeMatrix]

@[simp, grind =]
theorem goeMatrix_apply_ne {n : ℕ} (ξ : Matrix.UpperTriIdx n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    goeMatrix n ξ i j = ξ ⟨(min i j, max i j), min_le_max⟩ / Real.sqrt n := by simp [goeMatrix, hij]

/-- Every normalized GOE matrix is real symmetric. -/
theorem goeMatrix_isSymm (n : ℕ) (ξ : Matrix.UpperTriIdx n → ℝ) : (goeMatrix n ξ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]; by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, min_comm, max_comm]

@[fun_prop]
theorem measurable_goeMatrix (n : ℕ) :
    Measurable fun ξ : Matrix.UpperTriIdx n → ℝ ↦ goeMatrix n ξ := by
  rw [Matrix.measurable_iff]; intro i j; by_cases hij : i = j
  · subst hij; simp_rw [goeMatrix_apply_self]; exact measurable_const.mul (measurable_pi_apply _)
  · simp_rw [goeMatrix_apply_ne _ hij]; exact (measurable_pi_apply _).div_const _

/-- The zero-diagonal Gaussian Wigner matrix associated to `g : PairIdx n → ℝ`: zero on the
diagonal and `g (ordPair h) / √n` off the diagonal. -/
def zeroDiagGoeMatrix (n : ℕ) (g : PairIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i = j then 0 else g (ordPair h) / Real.sqrt n

/-- Definitional equation for `MaxCut.zeroDiagGoeMatrix`. -/
theorem zeroDiagGoeMatrix_def (n : ℕ) (g : PairIdx n → ℝ) :
    zeroDiagGoeMatrix n g =
      Matrix.of fun i j ↦ if h : i = j then 0 else g (ordPair h) / Real.sqrt n := rfl

@[simp, grind =]
theorem zeroDiagGoeMatrix_apply_self (n : ℕ) (g : PairIdx n → ℝ) (i : Fin n) :
    zeroDiagGoeMatrix n g i i = 0 := by simp [zeroDiagGoeMatrix]

@[simp, grind =]
theorem zeroDiagGoeMatrix_apply_ne {n : ℕ} (g : PairIdx n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    zeroDiagGoeMatrix n g i j = g (ordPair hij) / Real.sqrt n := by simp [zeroDiagGoeMatrix, hij]

/-- Every zero-diagonal GOE matrix is real symmetric. -/
theorem zeroDiagGoeMatrix_isSymm (n : ℕ) (g : PairIdx n → ℝ) : (zeroDiagGoeMatrix n g).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]; by_cases hij : i = j
  · subst hij; simp
  · rw [zeroDiagGoeMatrix_apply_ne g hij, zeroDiagGoeMatrix_apply_ne g (Ne.symm hij), ordPair_symm]

@[fun_prop]
theorem measurable_zeroDiagGoeMatrix (n : ℕ) :
    Measurable fun g : PairIdx n → ℝ ↦ zeroDiagGoeMatrix n g := by
  rw [Matrix.measurable_iff]; intro i j; by_cases hij : i = j
  · subst hij; simp only [zeroDiagGoeMatrix_apply_self]; exact measurable_const
  · simp_rw [zeroDiagGoeMatrix_apply_ne _ hij]
    exact (measurable_pi_apply (ordPair hij)).div_const _

end GoeEnsemble

/-! ### 2. Index Splitting, Integrability & Diagonal Removal -/

section IntegrabilityAndDiagonalRemoval

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hg), hf.map_eq]

private lemma lowRankMax_zero_matrix (n r : ℕ) :
    lowRankMax (0 : Matrix (Fin n) (Fin n) ℝ) r = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact lowRankMax_zero 0
  · obtain ⟨U, _, hmax⟩ := exists_unitRowMatrices_eq_lowRankMax hr (0 : Matrix (Fin n) (Fin n) ℝ)
    simpa using hmax.symm

private lemma integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ x a) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    ((memLp_id_gaussianReal 1).integrable le_rfl).aestronglyMeasurable).mpr
    ((memLp_id_gaussianReal 1).integrable le_rfl)

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_eval_pi_gaussianReal a).abs

private lemma integrable_lowRankMax_of_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (r : ℕ) {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : Measurable M)
    (hint : ∀ i j, Integrable (fun ω ↦ |M ω i j|) μ) :
    Integrable (fun ω ↦ lowRankMax (M ω) r) μ := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j).mono'
    ((measurable_lowRankMax n r).comp hM).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simpa [lowRankMax_zero_matrix] using abs_lowRankMax_sub_le (r := r) (M ω) 0

/-- The low-rank elliptope maximum `lowRankMax (goeMatrix n ξ) r` is integrable under
`goeMeasure n`. -/
theorem integrable_lowRankMax_goeMatrix (n r : ℕ) :
    Integrable (fun ξ ↦ lowRankMax (goeMatrix n ξ) r) (goeMeasure n) :=
  integrable_lowRankMax_of_abs r (measurable_goeMatrix n) fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp_rw [goeMatrix_apply_self, abs_mul]
      exact (integrable_abs_eval_pi_gaussianReal _).const_mul _
    · simp_rw [goeMatrix_apply_ne _ hij, abs_div]
      exact (integrable_abs_eval_pi_gaussianReal _).div_const _

/-- The low-rank elliptope maximum `lowRankMax (zeroDiagGoeMatrix n g) r` is integrable under the
standard i.i.d. Gaussian measure on `PairIdx n`. -/
theorem integrable_lowRankMax_zeroDiagGoeMatrix (n r : ℕ) :
    Integrable (fun g ↦ lowRankMax (zeroDiagGoeMatrix n g) r)
      (Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1) :=
  integrable_lowRankMax_of_abs r (measurable_zeroDiagGoeMatrix n) fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [zeroDiagGoeMatrix_apply_self, abs_zero]; exact integrable_zero _ _ _
    · simp_rw [zeroDiagGoeMatrix_apply_ne _ hij, abs_div]
      exact (integrable_abs_eval_pi_gaussianReal _).div_const _

private def sumUpperTriEquiv (n : ℕ) : Fin n ⊕ PairIdx n ≃ Matrix.UpperTriIdx n where
  toFun | Sum.inl i => ⟨(i, i), le_rfl⟩ | Sum.inr p => ⟨p.1, p.2.le⟩
  invFun q := if h : q.1.1 = q.1.2 then Sum.inl q.1.1 else Sum.inr ⟨q.1, lt_of_le_of_ne q.2 h⟩
  left_inv | Sum.inl _ => by simp | Sum.inr p => by simp [p.2.ne]
  right_inv q := by rcases q with ⟨⟨i, j⟩, hij⟩; by_cases h : i = j <;> simp [h]

private def sumPairProdEquiv (n : ℕ) : Fin n ⊕ (PairIdx n ⊕ PairIdx n) ≃ Fin n × Fin n where
  toFun
    | Sum.inl i => (i, i)
    | Sum.inr (Sum.inl p) => p.1
    | Sum.inr (Sum.inr p) => p.1.swap
  invFun p := if h : p.1 = p.2 then Sum.inl p.1
    else if hlt : p.1 < p.2 then Sum.inr (Sum.inl ⟨p, hlt⟩)
    else Sum.inr (Sum.inr ⟨p.swap, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩)
  left_inv
    | Sum.inl _ => by simp
    | Sum.inr (Sum.inl ⟨⟨_, _⟩, h⟩) => by simp [h.ne, h]
    | Sum.inr (Sum.inr ⟨⟨_, _⟩, h⟩) => by simp [h.ne', not_lt.mpr h.le]
  right_inv p := by
    rcases p with ⟨i, j⟩; by_cases h : i = j <;> [subst h; by_cases hlt : i < j] <;> simp [*]

/-- Splitting a sum over `Matrix.UpperTriIdx n` into diagonal terms and off-diagonal
`PairIdx n` terms. -/
theorem sum_upperTriIdx_eq_diag_add_pairIdx {n : ℕ} (G : Matrix.UpperTriIdx n → ℝ) :
    ∑ p : Matrix.UpperTriIdx n, G p =
      (∑ i : Fin n, G ⟨(i, i), le_rfl⟩) + ∑ p : PairIdx n, G ⟨p.1, p.2.le⟩ := by
  rw [← Equiv.sum_comp (sumUpperTriEquiv n) G, Fintype.sum_sum_type]; rfl

/-- Splitting a double sum over `Fin n × Fin n` into diagonal terms and symmetric pairs of
off-diagonal `PairIdx n` terms. -/
theorem sum_prod_eq_diag_add_pairIdx {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, F i j =
      (∑ i : Fin n, F i i) + ∑ p : PairIdx n, (F p.1.1 p.1.2 + F p.1.2 p.1.1) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (sumPairProdEquiv n) (fun p ↦ F p.1 p.2),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl

private lemma goeMatrix_eq_zeroDiag_add_diagonal (n : ℕ) (ξ : Matrix.UpperTriIdx n → ℝ) :
    goeMatrix n ξ =
      zeroDiagGoeMatrix n (fun p : PairIdx n ↦ ξ ⟨p.1, p.2.le⟩) +
        Matrix.diagonal (fun i ↦ Real.sqrt (2 / n) * ξ ⟨(i, i), le_rfl⟩) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero,
      goeMatrix_apply_ne ξ hij, zeroDiagGoeMatrix_apply_ne _ hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt, min_eq_left hlt.le, max_eq_right hlt.le]
    · simp [hgt, min_eq_right hgt.le, max_eq_left hgt.le]

/-- Diagonal removal for GOE low-rank maxima: for `1 ≤ r`, the expected low-rank maximum of
`goeMatrix n ξ` equals that of its zero-diagonal part `zeroDiagGoeMatrix n g`. -/
theorem integral_lowRankMax_goeMatrix_eq_zeroDiag {n r : ℕ} (hr : 1 ≤ r) :
    ∫ ξ, lowRankMax (goeMatrix n ξ) r ∂goeMeasure n =
      ∫ g, lowRankMax (zeroDiagGoeMatrix n g) r
        ∂(Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1) := by
  let diagEmb : Fin n ↪ Matrix.UpperTriIdx n :=
    ⟨fun i ↦ ⟨(i, i), le_rfl⟩, fun _ _ h ↦ congrArg (fun q : Matrix.UpperTriIdx n ↦ q.1.1) h⟩
  let offEmb : PairIdx n ↪ Matrix.UpperTriIdx n :=
    ⟨fun p ↦ ⟨p.1, p.2.le⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun q : Matrix.UpperTriIdx n ↦ q.1) h)⟩
  let diagFn : (Matrix.UpperTriIdx n → ℝ) → (Fin n → ℝ) := fun ξ i ↦ ξ (diagEmb i)
  let offFn : (Matrix.UpperTriIdx n → ℝ) → (PairIdx n → ℝ) := fun ξ p ↦ ξ (offEmb p)
  have hmp_diag : MeasurePreserving diagFn (goeMeasure n)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    TauCeti.measurePreserving_pi_comp_embedding _ diagEmb
  have hmp_off : MeasurePreserving offFn (goeMeasure n)
      (Measure.pi fun _ : PairIdx n ↦ gaussianReal 0 1) :=
    TauCeti.measurePreserving_pi_comp_embedding _ offEmb
  have hint_off : Integrable (fun ξ ↦ lowRankMax (zeroDiagGoeMatrix n (offFn ξ)) r)
      (goeMeasure n) := (hmp_off.integrable_comp
    ((measurable_lowRankMax n r).comp (measurable_zeroDiagGoeMatrix n)).aestronglyMeasurable).mpr
    (integrable_lowRankMax_zeroDiagGoeMatrix n r)
  have hint_diag : Integrable (fun ξ ↦ ∑ i : Fin n, Real.sqrt (2 / n) * diagFn ξ i)
      (goeMeasure n) := integrable_finsetSum Finset.univ fun i _ ↦
    ((hmp_diag.integrable_comp (measurable_pi_apply i).aestronglyMeasurable).mpr
      (integrable_eval_pi_gaussianReal i)).const_mul _
  have hdiag_zero : ∫ ξ, ∑ i : Fin n, Real.sqrt (2 / n) * diagFn ξ i ∂goeMeasure n = 0 := by
    rw [integral_comp_mp hmp_diag (fun d : Fin n → ℝ ↦ ∑ i, Real.sqrt (2 / n) * d i)
        (by fun_prop : Continuous _).aestronglyMeasurable,
      integral_finsetSum Finset.univ fun i _ ↦ (integrable_eval_pi_gaussianReal i).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i)
        (fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable]
    simp [integral_id_gaussianReal]
  have hpt (ξ : Matrix.UpperTriIdx n → ℝ) : lowRankMax (goeMatrix n ξ) r =
      lowRankMax (zeroDiagGoeMatrix n (offFn ξ)) r +
        ∑ i : Fin n, Real.sqrt (2 / n) * diagFn ξ i := by
    rw [goeMatrix_eq_zeroDiag_add_diagonal n ξ, lowRankMax_add_diagonal hr]; rfl
  simp_rw [hpt]
  rw [integral_add hint_off hint_diag, hdiag_zero, add_zero,
    integral_comp_mp hmp_off (fun g ↦ lowRankMax (zeroDiagGoeMatrix n g) r)
      ((measurable_lowRankMax n r).comp (measurable_zeroDiagGoeMatrix n)).aestronglyMeasurable]

end IntegrabilityAndDiagonalRemoval

/-! ### 3. Expected Operator Norm of GOE -/

section GoeOpNorm

private lemma measurePreserving_symUpperTri (n : ℕ) :
    MeasurePreserving
      (fun x : Fin n × Fin n → ℝ ↦ fun q : Matrix.UpperTriIdx n ↦
        if q.1.1 = q.1.2 then x q.1 else (x q.1 + x q.1.swap) / Real.sqrt 2)
      (Measure.pi fun _ : Fin n × Fin n ↦ gaussianReal 0 1) (goeMeasure n) := by
  classical
  let f : Fin n × Fin n → Matrix.UpperTriIdx n := fun p ↦ ⟨(min p.1 p.2, max p.1 p.2), min_le_max⟩
  let g : ∀ q : Matrix.UpperTriIdx n, (∀ _ : {p : Fin n × Fin n // f p = q}, ℝ) → ℝ := fun q y ↦
    if h : q.1.1 = q.1.2 then y ⟨q.1, by ext <;> simp [f, h]⟩
    else (y ⟨q.1, by ext <;> simp [f, q.2]⟩ + y ⟨q.1.swap, by
      ext <;> simp [f, min_eq_right q.2, max_eq_left q.2]⟩) / Real.sqrt 2
  have hg (q : Matrix.UpperTriIdx n) : MeasurePreserving (g q)
      (Measure.pi fun _ : {p : Fin n × Fin n // f p = q} ↦ gaussianReal 0 1)
      (gaussianReal 0 1) := by
    rcases q with ⟨⟨q1, q2⟩, hq⟩; by_cases h : q1 = q2
    · subst h
      have huniq : ∀ p : {p : Fin n × Fin n // f p = ⟨(q1, q1), le_rfl⟩},
          p = ⟨(q1, q1), by simp [f]⟩ := by
        rintro ⟨⟨a, b⟩, hab⟩
        have h1 : min a b = q1 := congrArg (fun u : Matrix.UpperTriIdx n ↦ u.1.1) hab
        have h2 : max a b = q1 := congrArg (fun u : Matrix.UpperTriIdx n ↦ u.1.2) hab
        exact Subtype.ext (Prod.ext (le_antisymm (h2 ▸ le_max_left a b) (h1 ▸ min_le_left a b))
          (le_antisymm (h2 ▸ le_max_right a b) (h1 ▸ min_le_right a b)))
      let _ : Unique {p : Fin n × Fin n // f p = ⟨(q1, q1), le_rfl⟩} :=
        ⟨⟨⟨(q1, q1), by simp [f]⟩⟩, huniq⟩
      convert measurePreserving_eval
        (fun _ : {p : Fin n × Fin n // f p = ⟨(q1, q1), le_rfl⟩} ↦ gaussianReal 0 1)
        ⟨(q1, q1), by simp [f]⟩ using 1; funext y; simp [g]
    · have hlt : q1 < q2 := lt_of_le_of_ne hq h
      let q : Matrix.UpperTriIdx n := ⟨(q1, q2), hq⟩
      let p₀ : {p : Fin n × Fin n // f p = q} := ⟨(q1, q2), by simp [f, hq, q]⟩
      let p₁ : {p : Fin n × Fin n // f p = q} :=
        ⟨(q2, q1), by simp [f, min_eq_right hq, max_eq_left hq, q]⟩
      let e : Fin 2 ≃ {p : Fin n × Fin n // f p = q} :=
        { toFun := fun k ↦ if k = 0 then p₀ else p₁
          invFun := fun p ↦ if p.1 = (q1, q2) then 0 else 1
          left_inv := fun k ↦ by fin_cases k <;> simp [p₀, p₁, hlt.ne']
          right_inv := fun p ↦ by
            rcases p with ⟨⟨a, b⟩, hab⟩
            have h1 : min a b = q1 := congrArg (fun u : Matrix.UpperTriIdx n ↦ u.1.1) hab
            have h2 : max a b = q2 := congrArg (fun u : Matrix.UpperTriIdx n ↦ u.1.2) hab
            by_cases hswap : (a, b) = (q1, q2)
            · simp [hswap, p₀]
            · have hgt : b < a := by
                rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
                · exact absurd (Prod.ext ((min_eq_left hab_lt.le).symm.trans h1)
                    ((max_eq_right hab_lt.le).symm.trans h2)) hswap
                · exact absurd (h1.symm.trans (by simpa [min_self, max_self] using h2)) h
                · exact hba_lt
              have ha : a = q2 := (max_eq_left hgt.le).symm.trans h2
              have hb : b = q1 := (min_eq_right hgt.le).symm.trans h1
              subst ha; subst hb; simp [p₁, hlt.ne'] }
      have hmp_pi : MeasurePreserving
          (fun y : ({p : Fin n × Fin n // f p = q} → ℝ) ↦ (y p₀, y p₁))
          (Measure.pi fun _ : {p : Fin n × Fin n // f p = q} ↦ gaussianReal 0 1)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        have h2 := (measurePreserving_finTwoArrow (gaussianReal 0 1)).comp
          ((measurePreserving_piCongrLeft
            (fun _ : {p : Fin n × Fin n // f p = q} ↦ gaussianReal 0 1) e).symm
            (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e))
        refine h2.congr (by fun_prop) (ae_of_all _ fun y ↦ ?_)
        ext <;> simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply, e]
      have hcomb : MeasurePreserving
          (fun z : ℝ × ℝ ↦ (1 / Real.sqrt 2) * z.1 + (1 / Real.sqrt 2) * z.2)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) :=
        ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_linear_combination
          (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by norm_num)⟩
      refine (hcomb.comp hmp_pi).congr (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      simp only [Function.comp_apply, g, h, ↓reduceDIte, p₀, p₁, q, Prod.swap]; ring
  refine (TauCeti.measurePreserving_pi_fiberwise f _ _ hg).congr (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  funext q; by_cases h : q.1.1 = q.1.2 <;> simp [g, h]

private lemma opNorm_toEuclideanLin_le_sum_abs {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  calc ‖A.toEuclideanLin.toContinuousLinearMap v‖
      = Real.sqrt (∑ i : Fin p, |(A *ᵥ v.ofLp) i| ^ 2) := by
        change ‖A.toEuclideanLin v‖ = _; rw [EuclideanSpace.norm_eq]; simp
    _ ≤ ∑ i : Fin p, |(A *ᵥ v.ofLp) i| :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (abs_nonneg _)
    _ = (∑ i : Fin p, ∑ j : Fin q, |A i j|) * ‖v‖ := by simp_rw [← Finset.sum_mul]

private lemma continuous_opNorm_toEuclideanLin (n : ℕ) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A.toEuclideanLin.toContinuousLinearMap‖) := by
  let φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

/-- The Euclidean `ℓ²` operator norm of `goeMatrix n ξ` is integrable under `goeMeasure n`. -/
theorem integrable_opNorm_goeMatrix (n : ℕ) :
    Integrable (fun ξ ↦ ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖) (goeMeasure n) := by
  have hdom : Integrable (fun ξ : Matrix.UpperTriIdx n → ℝ ↦
      ∑ i : Fin n, ∑ j : Fin n, |goeMatrix n ξ i j|) (goeMeasure n) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simp_rw [goeMatrix_apply_self, abs_mul]
        exact (integrable_abs_eval_pi_gaussianReal _).const_mul _
      · simp_rw [goeMatrix_apply_ne _ hij, abs_div]
        exact (integrable_abs_eval_pi_gaussianReal _).div_const _
  refine hdom.mono' ((continuous_opNorm_toEuclideanLin n).measurable.comp
    (measurable_goeMatrix n)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact opNorm_toEuclideanLin_le_sum_abs _

/-- The expected Euclidean `ℓ²` operator norm of `goeMatrix n ξ` is at most `2 * Real.sqrt 2`. -/
theorem integral_l2_opNorm_goeMatrix_le (n : ℕ) :
    ∫ ξ, ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖ ∂goeMeasure n ≤
      2 * Real.sqrt 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz (ξ : Matrix.UpperTriIdx 0 → ℝ) :
        ‖(goeMatrix 0 ξ).toEuclideanLin.toContinuousLinearMap‖ = 0 := by
      rw [show (goeMatrix 0 ξ).toEuclideanLin.toContinuousLinearMap = 0 by
        ext v i; exact Fin.elim0 i, norm_zero]
    simp_rw [hz, integral_zero]; positivity
  · let ξOf : Matrix (Fin n) (Fin n) ℝ → (Matrix.UpperTriIdx n → ℝ) := fun G q ↦
      if q.1.1 = q.1.2 then G q.1.1 q.1.2 else (G q.1.1 q.1.2 + G q.1.2 q.1.1) / Real.sqrt 2
    have hmp : MeasurePreserving ξOf (TauCeti.Probability.stdGaussianMatrix n n) (goeMeasure n) :=
      (measurePreserving_symUpperTri n).comp
        (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n n)
    have hmat (G : Matrix (Fin n) (Fin n) ℝ) :
        goeMatrix n (ξOf G) = (Real.sqrt (2 * n))⁻¹ • (G + Gᵀ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq2n : Real.sqrt (2 * n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      ext i j; by_cases hij : i = j
      · subst hij
        have hdiag : Real.sqrt (2 / n) = 2 * (Real.sqrt (2 * n))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hsq2n, ← Real.sqrt_mul (by positivity),
            show (2 / (n : ℝ)) * (2 * n) = 2 ^ 2 by field_simp, Real.sqrt_sq zero_le_two]
        simp only [goeMatrix_apply_self, ξOf, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_apply, smul_eq_mul, hdiag]; ring
      · rw [goeMatrix_apply_ne _ hij, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_apply, smul_eq_mul]
        have hne : min i j ≠ max i j := by
          rcases lt_or_gt_of_ne hij with h | h <;> simp [h.le, h.ne]
        have hsum : G (min i j) (max i j) + G (max i j) (min i j) = G i j + G j i := by
          rcases lt_or_gt_of_ne hij with h | h
          · simp [min_eq_left h.le, max_eq_right h.le]
          · simp [min_eq_right h.le, max_eq_left h.le, add_comm]
        simp only [ξOf, hne, ↓reduceIte, hsum, div_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    have hG_int : Integrable (fun G : Matrix (Fin n) (Fin n) ℝ ↦
        ‖G.toEuclideanLin.toContinuousLinearMap‖) (TauCeti.Probability.stdGaussianMatrix n n) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        ((TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n n).integrable_comp
          (integrable_abs_eval_pi_gaussianReal (i, j)).aestronglyMeasurable).mpr
          (integrable_abs_eval_pi_gaussianReal (i, j))).mono'
        (continuous_opNorm_toEuclideanLin n).aestronglyMeasurable
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact opNorm_toEuclideanLin_le_sum_abs G)
    have hmpT : MeasurePreserving Matrix.transpose (TauCeti.Probability.stdGaussianMatrix n n)
        (TauCeti.Probability.stdGaussianMatrix n n) :=
      ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply,
        TauCeti.Probability.map_transpose_stdGaussianMatrix n n⟩
    have hGT_int : Integrable (fun G : Matrix (Fin n) (Fin n) ℝ ↦
        ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖) (TauCeti.Probability.stdGaussianMatrix n n) :=
      (hmpT.integrable_comp (continuous_opNorm_toEuclideanLin n).aestronglyMeasurable).mpr hG_int
    have hGC_le : ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
          ∂TauCeti.Probability.stdGaussianMatrix n n ≤ 2 * Real.sqrt n := by
      have hGC := TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le
        (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
      have h1op : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap v = v by
            ext i; simp, one_mul]
      have hsimp : (fun G : Matrix (Fin n) (Fin n) ℝ ↦
          ‖((1 : Matrix (Fin n) (Fin n) ℝ) * G * 1).toEuclideanLin.toContinuousLinearMap‖) =
          fun G ↦ ‖G.toEuclideanLin.toContinuousLinearMap‖ := by funext G; simp
      have h1tr : ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace = (n : ℝ) := by simp [Matrix.trace]
      rw [hsimp, h1tr] at hGC
      calc _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt n +
              Real.sqrt n *
                ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ := hGC
        _ ≤ 1 * Real.sqrt n + Real.sqrt n * 1 := by gcongr
        _ = 2 * Real.sqrt n := by ring
    have hpt (G : Matrix (Fin n) (Fin n) ℝ) :
        ‖((Real.sqrt (2 * n))⁻¹ • (G + Gᵀ)).toEuclideanLin.toContinuousLinearMap‖ ≤
          (Real.sqrt (2 * n))⁻¹ * (‖G.toEuclideanLin.toContinuousLinearMap‖ +
            ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖) := by
      rw [show ((Real.sqrt (2 * n))⁻¹ • (G + Gᵀ)).toEuclideanLin.toContinuousLinearMap =
          (Real.sqrt (2 * n))⁻¹ •
            (G.toEuclideanLin.toContinuousLinearMap + Gᵀ.toEuclideanLin.toContinuousLinearMap) by
          ext v i
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm],
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have h_op_int : Integrable (fun G : Matrix (Fin n) (Fin n) ℝ ↦
        ‖((Real.sqrt (2 * n))⁻¹ • (G + Gᵀ)).toEuclideanLin.toContinuousLinearMap‖)
        (TauCeti.Probability.stdGaussianMatrix n n) := by
      have hmeas_smul : Measurable (fun G : Matrix (Fin n) (Fin n) ℝ ↦
          (Real.sqrt (2 * n))⁻¹ • (G + Gᵀ)) := by
        rw [Matrix.measurable_iff]; intro i j
        exact ((Matrix.measurable_apply (i := i) (j := j)).add
          (Matrix.measurable_apply (i := j) (j := i))).const_smul (Real.sqrt (2 * n))⁻¹
      exact ((hG_int.add hGT_int).const_mul _).mono'
        ((continuous_opNorm_toEuclideanLin n).measurable.comp hmeas_smul).aestronglyMeasurable
        (ae_of_all _ fun G ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt G)
    calc ∫ ξ, ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖ ∂goeMeasure n
        = ∫ G, ‖(goeMatrix n (ξOf G)).toEuclideanLin.toContinuousLinearMap‖
            ∂TauCeti.Probability.stdGaussianMatrix n n :=
          (integral_comp_mp hmp (fun ξ ↦ ‖(goeMatrix n ξ).toEuclideanLin.toContinuousLinearMap‖)
            ((continuous_opNorm_toEuclideanLin n).measurable.comp
              (measurable_goeMatrix n)).aestronglyMeasurable).symm
      _ = ∫ G, ‖((Real.sqrt (2 * n))⁻¹ • (G + Gᵀ)).toEuclideanLin.toContinuousLinearMap‖
            ∂TauCeti.Probability.stdGaussianMatrix n n := by simp_rw [hmat]
      _ ≤ ∫ G, (Real.sqrt (2 * n))⁻¹ * (‖G.toEuclideanLin.toContinuousLinearMap‖ +
            ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖) ∂TauCeti.Probability.stdGaussianMatrix n n :=
          integral_mono h_op_int ((hG_int.add hGT_int).const_mul _) hpt
      _ = (Real.sqrt (2 * n))⁻¹ * (2 * ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖
            ∂TauCeti.Probability.stdGaussianMatrix n n) := by
          rw [integral_const_mul, integral_add hG_int hGT_int,
            integral_comp_mp hmpT _ (continuous_opNorm_toEuclideanLin n).aestronglyMeasurable]; ring
      _ ≤ (Real.sqrt (2 * n))⁻¹ * (2 * (2 * Real.sqrt n)) := by gcongr
      _ = 2 * Real.sqrt 2 := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hsqn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]; field_simp
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end GoeOpNorm

/-! ### 4. Quadratic Form Expectation Bound -/

section QuadraticFormBound

private lemma integrable_sqrt_sum_mul_sq {r : ℕ} (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Integrable (fun c : Fin r → ℝ ↦ Real.sqrt (∑ i : Fin r, w i * c i ^ 2))
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_abs_eval_pi_gaussianReal i).const_mul (Real.sqrt (w i))).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ by positivity, ?_⟩
  simp_rw [show ∀ i : Fin r, w i * c i ^ 2 = (Real.sqrt (w i) * |c i|) ^ 2 from fun i ↦ by
    rw [mul_pow, Real.sq_sqrt (hw i), sq_abs]]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity

/-- For any positive semidefinite `r × r` matrix `Q` with `Q.trace = 1` (`1 ≤ r`),
`𝔼[√(gᵀ Q g)] ≤ gaussianNormRatio r` for `g ~ N(0, I_r)`. -/
theorem integral_sqrt_quadForm_le_gaussianNormRatio {r : ℕ} (hr : 1 ≤ r)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) (htr : Q.trace = 1) :
    ∫ g : Fin r → ℝ, Real.sqrt (g ⬝ᵥ (Q *ᵥ g))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) ≤ gaussianNormRatio r := by
  let : NeZero r := ⟨by omega⟩
  let μ : Measure (Fin r → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let hQh : Q.IsHermitian := hQ.isHermitian
  let w : Fin r → ℝ := hQh.eigenvalues
  have hw_nonneg : ∀ i, 0 ≤ w i := hQ.eigenvalues_nonneg
  have hw_sum : ∑ i : Fin r, w i = 1 := by
    simpa [w, htr] using (hQh.trace_pow_eq_sum_eigenvalues_pow 1).symm
  have hdiag_eq : ∫ g : Fin r → ℝ, Real.sqrt (g ⬝ᵥ (Q *ᵥ g)) ∂μ =
      ∫ c : Fin r → ℝ, Real.sqrt (∑ i : Fin r, w i * c i ^ 2) ∂μ := by
    have hE : (∫ g : Fin r → ℝ, Real.sqrt (g ⬝ᵥ (Q *ᵥ g)) ∂μ) =
        ∫ x : EuclideanSpace ℝ (Fin r), Real.sqrt ⟪x, Q.toEuclideanLin x⟫
          ∂stdGaussian (EuclideanSpace ℝ (Fin r)) := by
      rw [← map_pi_eq_stdGaussian, integral_map (WithLp.measurable_toLp 2 _).aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun g ↦ congrArg Real.sqrt ?_)
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
      exact (dotProduct_comm _ _).symm
    have hmeas_b : Measurable (fun x : Fin r → ℝ ↦ ∑ i, x i • hQh.eigenvectorBasis i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).smul_const _
    rw [hE, stdGaussian_eq_map_pi_orthonormalBasis hQh.eigenvectorBasis,
      integral_map hmeas_b.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun c ↦ congrArg Real.sqrt ?_)
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      hQh.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  let rotMp (j : Fin r) : MeasurePreserving (fun c : Fin r → ℝ ↦ fun i ↦ c (i + j)) μ μ :=
    ((measurePreserving_piCongrLeft (fun _ : Fin r ↦ gaussianReal 0 1) (Equiv.addRight j)).symm
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.addRight j))).congr (by fun_prop)
      (ae_of_all _ fun c ↦ by ext i; simp [MeasurableEquiv.piCongrLeft])
  have hshift (j : Fin r) : ∫ c : Fin r → ℝ, Real.sqrt (∑ i : Fin r, w i * c i ^ 2) ∂μ =
      ∫ c : Fin r → ℝ, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2) ∂μ :=
    (integral_comp_mp (rotMp j) (fun c : Fin r → ℝ ↦ Real.sqrt (∑ i : Fin r, w i * c i ^ 2))
      (by fun_prop : Continuous _).aestronglyMeasurable).symm
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hint_shift (j : Fin r) :
      Integrable (fun c : Fin r → ℝ ↦ Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2)) μ :=
    ((rotMp j).integrable_comp (by fun_prop : Continuous _).aestronglyMeasurable).mpr
      (integrable_sqrt_sum_mul_sq w hw_nonneg)
  have h_avg : ∫ c : Fin r → ℝ, Real.sqrt (∑ i : Fin r, w i * c i ^ 2) ∂μ =
      ∫ c : Fin r → ℝ,
        ((r : ℝ)⁻¹ * ∑ j : Fin r, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2)) ∂μ := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_shift j,
      show ∑ j : Fin r, ∫ c : Fin r → ℝ, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2) ∂μ =
        (r : ℝ) * ∫ c : Fin r → ℝ, Real.sqrt (∑ i : Fin r, w i * c i ^ 2) ∂μ by
        simp_rw [← hshift]; simp [Finset.sum_const, nsmul_eq_mul],
      ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
  have hpt (c : Fin r → ℝ) :
      (r : ℝ)⁻¹ * ∑ j : Fin r, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2) ≤
        Real.sqrt (∑ k : Fin r, c k ^ 2) / Real.sqrt r := by
    let u : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let v : EuclideanSpace ℝ (Fin r) :=
      WithLp.toLp 2 (fun j ↦ Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2))
    have hcs : (∑ j : Fin r, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2)) ^ 2 ≤
        (r : ℝ) * ∑ j : Fin r, (Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2)) ^ 2 := by
      have hi : ∑ j : Fin r, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2) = ⟪u, v⟫ := by
        simp [u, v, PiLp.inner_apply]
      have hsq : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs ⟪u, v⟫]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
      have hu : ‖u‖ ^ 2 = (r : ℝ) := by simp [u, EuclideanSpace.norm_sq_eq]
      have hv : ‖v‖ ^ 2 = ∑ j : Fin r, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2) ^ 2 := by
        simp [v, EuclideanSpace.norm_sq_eq]
      simpa only [hi, hu, hv] using hsq
    have hsq_sum :
        ∑ j : Fin r, (Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2)) ^ 2 = ∑ k : Fin r, c k ^ 2 := by
      have hterm (j : Fin r) :
          (Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2)) ^ 2 = ∑ i : Fin r, w i * c (i + j) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (sq_nonneg _))
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc ∑ i : Fin r, ∑ j : Fin r, w i * c (i + j) ^ 2
          = ∑ i : Fin r, w i * ∑ j : Fin r, c (i + j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin r, w i * ∑ k : Fin r, c k ^ 2 := Finset.sum_congr rfl fun i _ ↦
            congrArg (w i * ·) (Equiv.sum_comp (Equiv.addLeft i) (fun k ↦ c k ^ 2))
        _ = ∑ k : Fin r, c k ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [hsq_sum] at hcs
    have hsq_le : ((r : ℝ)⁻¹ * ∑ j : Fin r, Real.sqrt (∑ i : Fin r, w i * c (i + j) ^ 2)) ^ 2 ≤
        (Real.sqrt (∑ k : Fin r, c k ^ 2) / Real.sqrt r) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt hr_pos.le]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hr_pos.ne'])
    exact (abs_le_of_sq_le_sq' hsq_le (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  rw [hdiag_eq, h_avg]
  refine (integral_mono ((integrable_finsetSum Finset.univ fun j _ ↦ hint_shift j).const_mul _)
    ((integrable_sqrt_sum_mul_sq (fun _ ↦ 1) (fun _ ↦ zero_le_one) |>.congr
      (ae_of_all _ fun c ↦ by simp)).div_const _) hpt).trans_eq ?_
  rw [integral_div, gaussianNormRatio_def]

end QuadraticFormBound

end

end MaxCut

