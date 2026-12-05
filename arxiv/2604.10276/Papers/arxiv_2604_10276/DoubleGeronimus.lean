module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Neha, "Geronimus transformation and
   Sobolev-type orthogonal polynomials", arXiv:2604.10276v1, https://arxiv.org/abs/2604.10276v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap


/-!
# Double Geronimus Transformations, Recurrences, and Connection Formulas

Formalizes the measure-based theory of monic orthogonal polynomials, the Derevyagin–Marcellán
double Geronimus inner product and quadratic measure modification `(x - a) ^ 2 dμ_{gg} = dμ`,
three-term and five-term recurrence relations for double Geronimus polynomials, and the quadratic
connection formula expanding `(X - C a) ^ 2 * P_n` in the double Geronimus basis under standard
Lean axioms (the explicit monic Jacobi specializations at `a = -1` are proved in
`Papers.«arxiv-2604.10276».DoubleGeronimusJacobi`).

## Main declarations

* Measure-based polynomial inner product and monic orthogonal sequences:
  `Papers.«arxiv-2604.10276».measurePolyInner`, `Papers.«arxiv-2604.10276».measurePolyNormSq`,
  `Papers.«arxiv-2604.10276».IsMonicOrthogonalSeq`, `Papers.«arxiv-2604.10276».monicBeta`,
  `Papers.«arxiv-2604.10276».monicGamma`,
  `Papers.«arxiv-2604.10276».IsMonicOrthogonalSeq.three_term_recurrence`.
* Double Geronimus inner product and quadratic measure modification:
  `Papers.«arxiv-2604.10276».quadModMeasure`,
  `Papers.«arxiv-2604.10276».measurePolyInner_quadModMeasure`,
  `Papers.«arxiv-2604.10276».doubleGeronimusMatrixInner`,
  `Papers.«arxiv-2604.10276».doubleGeronimusMatrixInner_quad_mul_left`.
* Double Geronimus connection coefficients and norm identity:
  `Papers.«arxiv-2604.10276».geronimusB`, `Papers.«arxiv-2604.10276».geronimusC`,
  `Papers.«arxiv-2604.10276».geronimus_three_term_expansion`,
  `Papers.«arxiv-2604.10276».geronimus_normSq_eq`, `Papers.«arxiv-2604.10276».geronimusC_pos`.
* Double Geronimus three-term and five-term recurrences and quadratic connection formula:
  `Papers.«arxiv-2604.10276».sigmaDiagGG`, `Papers.«arxiv-2604.10276».sigmaSubGG`,
  `Papers.«arxiv-2604.10276».doubleGeronimus_three_term`,
  `Papers.«arxiv-2604.10276».doubleGeronimus_three_term_explicit`,
  `Papers.«arxiv-2604.10276».alphaGGDiag1`, `Papers.«arxiv-2604.10276».alphaGGDiag0`,
  `Papers.«arxiv-2604.10276».alphaGGSub1`, `Papers.«arxiv-2604.10276».alphaGGSub2`,
  `Papers.«arxiv-2604.10276».doubleGeronimus_five_term`,
  `Papers.«arxiv-2604.10276».doubleGeronimus_five_term_explicit`,
  `Papers.«arxiv-2604.10276».sigmaConn1`, `Papers.«arxiv-2604.10276».sigmaConn0`,
  `Papers.«arxiv-2604.10276».quad_mul_std_eq_doubleGeronimus`,
  `Papers.«arxiv-2604.10276».quad_mul_std_eq_doubleGeronimus_explicit`.

## Source correspondence

* Section 1 (`Neha_DG_STP.tex`, lines 110–131): `quadModMeasure`,
  `doubleGeronimusMatrixInner`, `doubleGeronimusMatrixInner_quad_mul_left`,
  `geronimusB`, `geronimusC`, `geronimus_three_term_expansion`.
* Section 2 (`Neha_DG_STP.tex`, lines 153–288): `monicBeta`, `monicGamma`,
  `IsMonicOrthogonalSeq.three_term_recurrence`, `geronimus_normSq_eq`,
  `doubleGeronimus_three_term`, `doubleGeronimus_three_term_explicit`,
  `doubleGeronimus_five_term`, `doubleGeronimus_five_term_explicit`.
* Section 3 (`Neha_DG_STP.tex`, lines 440–482): `quad_mul_std_eq_doubleGeronimus`,
  `quad_mul_std_eq_doubleGeronimus_explicit`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace Papers.arxiv_2604_10276

/-! ### Measure-based polynomial inner product and monic orthogonal sequences -/

/-- The `L²(μ)` polynomial inner product `∫ x, p(x) q(x) dμ` on `ℝ[X]`. -/
def measurePolyInner (μ : Measure ℝ) (p q : ℝ[X]) : ℝ :=
  ∫ x, p.eval x * q.eval x ∂μ

/-- Definitional expansion of `measurePolyInner`. -/
theorem measurePolyInner_def (μ : Measure ℝ) (p q : ℝ[X]) :
    measurePolyInner μ p q = ∫ x, p.eval x * q.eval x ∂μ :=
  (rfl)

/-- Symmetry of `measurePolyInner`. -/
theorem measurePolyInner_comm (μ : Measure ℝ) (p q : ℝ[X]) :
    measurePolyInner μ p q = measurePolyInner μ q p := by
  simp only [measurePolyInner_def, mul_comm]

@[simp, grind =]
theorem measurePolyInner_zero_left (μ : Measure ℝ) (q : ℝ[X]) :
    measurePolyInner μ 0 q = 0 := by
  simp [measurePolyInner_def]

@[simp, grind =]
theorem measurePolyInner_zero_right (μ : Measure ℝ) (p : ℝ[X]) :
    measurePolyInner μ p 0 = 0 := by
  simp [measurePolyInner_def]

theorem measurePolyInner_C_mul_left (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    measurePolyInner μ (C c * p) q = c * measurePolyInner μ p q := by
  simp only [measurePolyInner_def, eval_mul, eval_C, mul_assoc, integral_const_mul]

theorem measurePolyInner_C_mul_right (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    measurePolyInner μ p (C c * q) = c * measurePolyInner μ p q := by
  rw [measurePolyInner_comm, measurePolyInner_C_mul_left, measurePolyInner_comm]

theorem measurePolyInner_neg_left (μ : Measure ℝ) (p q : ℝ[X]) :
    measurePolyInner μ (-p) q = -measurePolyInner μ p q := by
  simp only [measurePolyInner_def, eval_neg, neg_mul, integral_neg]

theorem measurePolyInner_neg_right (μ : Measure ℝ) (p q : ℝ[X]) :
    measurePolyInner μ p (-q) = -measurePolyInner μ p q := by
  simp only [measurePolyInner_def, eval_neg, mul_neg, integral_neg]

/-- Associativity of polynomial multiplication inside `measurePolyInner`. -/
theorem measurePolyInner_mul_left (μ : Measure ℝ) (r p q : ℝ[X]) :
    measurePolyInner μ (r * p) q = measurePolyInner μ p (r * q) := by
  simp only [measurePolyInner_def, eval_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- The squared `L²(μ)` norm `∫ x, p(x) ^ 2 dμ` of a real polynomial `p`. -/
def measurePolyNormSq (μ : Measure ℝ) (p : ℝ[X]) : ℝ :=
  ∫ x, p.eval x ^ 2 ∂μ

/-- Definitional expansion of `measurePolyNormSq`. -/
theorem measurePolyNormSq_def (μ : Measure ℝ) (p : ℝ[X]) :
    measurePolyNormSq μ p = ∫ x, p.eval x ^ 2 ∂μ :=
  (rfl)

/-- Bridge `measurePolyNormSq μ p = measurePolyInner μ p p`. -/
theorem measurePolyNormSq_eq_inner (μ : Measure ℝ) (p : ℝ[X]) :
    measurePolyNormSq μ p = measurePolyInner μ p p := by
  simp only [measurePolyNormSq_def, measurePolyInner_def, sq]

/-- Nonnegativity of `measurePolyNormSq μ p` for every Borel measure `μ` and polynomial `p`. -/
theorem measurePolyNormSq_nonneg (μ : Measure ℝ) (p : ℝ[X]) :
    0 ≤ measurePolyNormSq μ p :=
  integral_nonneg fun x ↦ sq_nonneg (p.eval x)

@[simp, grind =]
theorem measurePolyNormSq_zero (μ : Measure ℝ) :
    measurePolyNormSq μ 0 = 0 := by
  simp [measurePolyNormSq_def]

theorem measurePolyNormSq_C_mul (μ : Measure ℝ) (c : ℝ) (p : ℝ[X]) :
    measurePolyNormSq μ (C c * p) = c ^ 2 * measurePolyNormSq μ p := by
  simp only [measurePolyNormSq_def, eval_mul, eval_C, mul_pow, integral_const_mul]

/-- If all monomial moments `x ↦ x ^ k` are integrable with respect to `μ`, then every polynomial
evaluation `x ↦ p.eval x` is integrable with respect to `μ`. -/
theorem integrable_eval_of_integrable_pow {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) μ := by
  have hsum : (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ∑ k ∈ range (p.natDegree + 1), p.coeff k * x ^ k := by
    ext x
    rw [eval_eq_sum_range]
  rw [hsum]
  have hfin : ∀ N : ℕ, Integrable (fun x : ℝ ↦ ∑ k ∈ range N, p.coeff k * x ^ k) μ := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have hstep : (fun x : ℝ ↦ ∑ j ∈ range (k + 1), p.coeff j * x ^ j) =
          fun x : ℝ ↦ (∑ j ∈ range k, p.coeff j * x ^ j) + p.coeff k * x ^ k := by
        ext x; rw [sum_range_succ]
      rw [hstep]
      exact ih.add ((hpow k).const_mul (p.coeff k))
  exact hfin (p.natDegree + 1)

/-- If all monomial moments are integrable with respect to `μ`, then every pairwise product
`x ↦ p.eval x * q.eval x` is integrable with respect to `μ`. -/
theorem integrable_eval_mul_of_integrable_pow {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ :=
  (integrable_eval_of_integrable_pow hpow (p * q)).congr (ae_of_all _ fun _ ↦ eval_mul)

theorem measurePolyInner_add_left {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p₁ p₂ q : ℝ[X]) :
    measurePolyInner μ (p₁ + p₂) q = measurePolyInner μ p₁ q + measurePolyInner μ p₂ q := by
  simp only [measurePolyInner_def, eval_add, add_mul]
  exact integral_add (integrable_eval_mul_of_integrable_pow hpow p₁ q)
    (integrable_eval_mul_of_integrable_pow hpow p₂ q)

theorem measurePolyInner_add_right {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p q₁ q₂ : ℝ[X]) :
    measurePolyInner μ p (q₁ + q₂) = measurePolyInner μ p q₁ + measurePolyInner μ p q₂ := by
  rw [measurePolyInner_comm, measurePolyInner_add_left hpow, measurePolyInner_comm μ q₁,
    measurePolyInner_comm μ q₂]

theorem measurePolyInner_sub_left {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p₁ p₂ q : ℝ[X]) :
    measurePolyInner μ (p₁ - p₂) q = measurePolyInner μ p₁ q - measurePolyInner μ p₂ q := by
  rw [sub_eq_add_neg, measurePolyInner_add_left hpow, measurePolyInner_neg_left, ← sub_eq_add_neg]

theorem measurePolyInner_sub_right {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (p q₁ q₂ : ℝ[X]) :
    measurePolyInner μ p (q₁ - q₂) = measurePolyInner μ p q₁ - measurePolyInner μ p q₂ := by
  rw [sub_eq_add_neg, measurePolyInner_add_right hpow, measurePolyInner_neg_right,
    ← sub_eq_add_neg]

theorem measurePolyInner_sum_left {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ[X]) (q : ℝ[X]) :
    measurePolyInner μ (∑ i ∈ s, f i) q = ∑ i ∈ s, measurePolyInner μ (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, measurePolyInner_add_left hpow, ih, Finset.sum_insert ha]

theorem measurePolyInner_sum_right {μ : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) {ι : Type*} (s : Finset ι)
    (p : ℝ[X]) (f : ι → ℝ[X]) :
    measurePolyInner μ p (∑ i ∈ s, f i) = ∑ i ∈ s, measurePolyInner μ p (f i) := by
  rw [measurePolyInner_comm, measurePolyInner_sum_left hpow]
  exact Finset.sum_congr rfl fun i _ ↦ measurePolyInner_comm μ (f i) p

/-- Predicate stating that `P : ℕ → ℝ[X]` is a sequence of monic orthogonal polynomials with
respect to a Borel measure `μ : Measure ℝ` with finite polynomial moments and strictly positive
squared norms. -/
structure IsMonicOrthogonalSeq (μ : Measure ℝ) (P : ℕ → ℝ[X]) : Prop where
  monic : ∀ n : ℕ, (P n).Monic
  natDegree : ∀ n : ℕ, (P n).natDegree = n
  integrable_pow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ
  ortho : ∀ ⦃m n : ℕ⦄, m ≠ n → measurePolyInner μ (P m) (P n) = 0
  normSq_pos : ∀ n : ℕ, 0 < measurePolyNormSq μ (P n)

namespace IsMonicOrthogonalSeq

variable {μ : Measure ℝ} {P : ℕ → ℝ[X]}

theorem ne_zero (hP : IsMonicOrthogonalSeq μ P) (n : ℕ) : P n ≠ 0 :=
  (hP.monic n).ne_zero

theorem degree_eq (hP : IsMonicOrthogonalSeq μ P) (n : ℕ) :
    (P n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (hP.ne_zero n), hP.natDegree n]

theorem coeff_self (hP : IsMonicOrthogonalSeq μ P) (n : ℕ) :
    (P n).coeff n = 1 := by
  simpa [leadingCoeff, hP.natDegree n] using (hP.monic n).leadingCoeff

theorem normSq_ne_zero (hP : IsMonicOrthogonalSeq μ P) (n : ℕ) :
    measurePolyNormSq μ (P n) ≠ 0 :=
  (hP.normSq_pos n).ne'

theorem integrable_eval (hP : IsMonicOrthogonalSeq μ P) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) μ :=
  integrable_eval_of_integrable_pow hP.integrable_pow p

theorem integrable_eval_mul (hP : IsMonicOrthogonalSeq μ P) (p q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x * q.eval x) μ :=
  integrable_eval_mul_of_integrable_pow hP.integrable_pow p q

/-- Degree-zero monic polynomial `P 0 = 1`. -/
theorem zero_eq_one (hP : IsMonicOrthogonalSeq μ P) : P 0 = 1 :=
  eq_one_of_monic_natDegree_zero (hP.monic 0) (hP.natDegree 0)

/-- Any polynomial `p : ℝ[X]` of degree `< N` expands uniquely in `{P k}_{k < N}` via orthogonal
projection coefficients. -/
theorem poly_eq_sum_lt (hP : IsMonicOrthogonalSeq μ P) :
    ∀ (N : ℕ) {p : ℝ[X]}, p.degree < (N : WithBot ℕ) →
      p = ∑ k ∈ range N,
        C (measurePolyInner μ p (P k) / measurePolyNormSq μ (P k)) * P k
  | 0, p, hp => by
    have hp0 : p = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hp
      exact (Nat.not_lt_zero p.natDegree) (WithBot.coe_lt_coe.mp hp)
    simp [hp0]
  | m + 1, p, hp => by
    let c : ℝ := p.coeff m
    let r : ℝ[X] := p - C c * P m
    have hr_deg : r.degree < (m : WithBot ℕ) := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hp_le : p.natDegree ≤ m := by
          by_cases hp0 : p = 0
          · simp [hp0]
          · rw [degree_eq_natDegree hp0] at hp
            exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp)
        have hr_le : r.natDegree ≤ m :=
          (natDegree_sub_le p (C c * P m)).trans
            (max_le hp_le ((natDegree_C_mul_le c (P m)).trans (hP.natDegree m).le))
        have hr_coeff : r.coeff m = 0 := by
          simp [r, c, hP.coeff_self m]
        have hr_lt : r.natDegree < m := lt_of_le_of_ne hr_le fun heq ↦
          leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_coeff)
        rw [degree_eq_natDegree hr0]
        exact WithBot.coe_lt_coe.mpr hr_lt
    have hr_exp := hP.poly_eq_sum_lt m hr_deg
    have hp_split : p = r + C c * P m := by simp [r]
    have hinner_low : ∀ k ∈ range m, measurePolyInner μ p (P k) = measurePolyInner μ r (P k) := by
      intro k hk
      have hkm : m ≠ k := (mem_range.mp hk).ne'
      rw [hp_split, measurePolyInner_add_left hP.integrable_pow, measurePolyInner_C_mul_left,
        hP.ortho hkm, mul_zero, add_zero]
    have hinner_top : measurePolyInner μ p (P m) = c * measurePolyNormSq μ (P m) := by
      have hr_inner : measurePolyInner μ r (P m) = 0 := by
        rw [hr_exp, measurePolyInner_sum_left hP.integrable_pow]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [measurePolyInner_C_mul_left, hP.ortho (mem_range.mp hk).ne, mul_zero]
      rw [hp_split, measurePolyInner_add_left hP.integrable_pow, hr_inner, zero_add,
        measurePolyInner_C_mul_left, ← measurePolyNormSq_eq_inner]
    rw [sum_range_succ, hinner_top, mul_div_cancel_right₀ c (hP.normSq_ne_zero m)]
    conv_lhs => rw [hp_split, hr_exp]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hinner_low k hk]

/-- Orthogonality of `P n` against every polynomial `q : ℝ[X]` with `q.degree < n`. -/
theorem ortho_of_degree_lt (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) :
    measurePolyInner μ q (P n) = 0 := by
  rw [hP.poly_eq_sum_lt n hq, measurePolyInner_sum_left hP.integrable_pow]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [measurePolyInner_C_mul_left, hP.ortho (mem_range.mp hk).ne, mul_zero]

theorem ortho_of_degree_lt_right (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) :
    measurePolyInner μ (P n) q = 0 := by
  rw [measurePolyInner_comm, hP.ortho_of_degree_lt hq]

/-- Orthogonality of `P n` against every polynomial `q` with `q.natDegree < n`. -/
theorem ortho_of_natDegree_lt (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < n) :
    measurePolyInner μ q (P n) = 0 := by
  refine hP.ortho_of_degree_lt ?_
  by_cases hq0 : q = 0
  · subst hq0; exact WithBot.bot_lt_coe n
  · rw [degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr hq

/-- Expansion of any polynomial `p` with `p.natDegree ≤ N` in `{P k}_{k ≤ N}`. -/
theorem poly_eq_sum (hP : IsMonicOrthogonalSeq μ P) (N : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    p = ∑ k ∈ range (N + 1),
      C (measurePolyInner μ p (P k) / measurePolyNormSq μ (P k)) * P k := by
  refine hP.poly_eq_sum_lt (N + 1) ?_
  by_cases hp0 : p = 0
  · subst hp0; exact WithBot.bot_lt_coe (N + 1)
  · rw [degree_eq_natDegree hp0]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)

/-- Monic polynomial expansion: if `p` is monic of degree `N`, then
`p = P N + ∑ k < N, (⟨p, P k⟩ / ‖P k‖²) P k`. -/
theorem monic_eq_add_sum (hP : IsMonicOrthogonalSeq μ P) {N : ℕ} {p : ℝ[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = N) :
    p = P N + ∑ k ∈ range N,
      C (measurePolyInner μ p (P k) / measurePolyNormSq μ (P k)) * P k := by
  have hdiff_deg : (p - P N).degree < (N : WithBot ℕ) := by
    by_cases hd0 : p - P N = 0
    · simp [hd0]
    · have hle : (p - P N).natDegree ≤ N :=
        (natDegree_sub_le p (P N)).trans (max_le hdeg.le (hP.natDegree N).le)
      have hpN : p.coeff N = 1 := by
        simpa [leadingCoeff, hdeg] using hmon.leadingCoeff
      have hcoeff : (p - P N).coeff N = 0 := by
        rw [coeff_sub, hpN, hP.coeff_self N, sub_self]
      have hlt : (p - P N).natDegree < N := lt_of_le_of_ne hle fun heq ↦
        leadingCoeff_ne_zero.mpr hd0 (by rw [leadingCoeff, heq]; exact hcoeff)
      rw [degree_eq_natDegree hd0]
      exact WithBot.coe_lt_coe.mpr hlt
  have hexp := hP.poly_eq_sum_lt N hdiff_deg
  have hinner : ∀ k ∈ range N,
      measurePolyInner μ (p - P N) (P k) = measurePolyInner μ p (P k) := by
    intro k hk
    rw [measurePolyInner_sub_left hP.integrable_pow, hP.ortho (mem_range.mp hk).ne', sub_zero]
  have hp_eq : p = P N + (p - P N) := by ring
  conv_lhs => rw [hp_eq, hexp]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hinner k hk]

/-- Inner product of any polynomial `p` of degree `≤ n` with `P n` equals
`p.coeff n * measurePolyNormSq μ (P n)`. -/
theorem inner_of_natDegree_le (hP : IsMonicOrthogonalSeq μ P) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    measurePolyInner μ p (P n) = p.coeff n * measurePolyNormSq μ (P n) := by
  let r : ℝ[X] := p - C (p.coeff n) * P n
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr_le : r.natDegree ≤ n :=
        (natDegree_sub_le p _).trans
          (max_le hp ((natDegree_C_mul_le _ (P n)).trans (hP.natDegree n).le))
      have hr_coeff : r.coeff n = 0 := by
        simp [r, hP.coeff_self n]
      have hr_lt : r.natDegree < n := lt_of_le_of_ne hr_le fun heq ↦
        leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_coeff)
      rw [degree_eq_natDegree hr0]
      exact WithBot.coe_lt_coe.mpr hr_lt
  have hp_eq : p = r + C (p.coeff n) * P n := by simp [r]
  conv_lhs => rw [hp_eq]
  rw [measurePolyInner_add_left hP.integrable_pow, hP.ortho_of_degree_lt hr_deg, zero_add,
    measurePolyInner_C_mul_left, ← measurePolyNormSq_eq_inner]

/-- Uniqueness of the monic orthogonal polynomial sequence associated with a measure `μ`. -/
theorem eq_of_isMonicOrthogonalSeq (hP : IsMonicOrthogonalSeq μ P)
    {Q : ℕ → ℝ[X]} (hQ : IsMonicOrthogonalSeq μ Q) (n : ℕ) :
    P n = Q n := by
  rw [hP.monic_eq_add_sum (hQ.monic n) (hQ.natDegree n)]
  have hz : ∑ k ∈ range n, C (measurePolyInner μ (Q n) (P k) / measurePolyNormSq μ (P k)) * P k =
      0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_deg : (P k).natDegree < n := by rw [hP.natDegree k]; exact mem_range.mp hk
    rw [measurePolyInner_comm, hQ.ortho_of_natDegree_lt hk_deg, zero_div, map_zero, zero_mul]
  rw [hz, add_zero]

end IsMonicOrthogonalSeq

/-- Diagonal monic three-term recurrence coefficient `β_n = ⟨X P_n, P_n⟩ / ‖P_n‖²`. -/
def monicBeta (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  measurePolyInner μ (X * P n) (P n) / measurePolyNormSq μ (P n)

/-- Definitional expansion of `monicBeta`. -/
theorem monicBeta_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    monicBeta μ P n = measurePolyInner μ (X * P n) (P n) / measurePolyNormSq μ (P n) :=
  (rfl)

/-- Subdiagonal monic three-term recurrence coefficient `γ_n`, equal to `0` at `n = 0` and
`‖P_n‖² / ‖P_{n - 1}‖²` for `n ≥ 1`. -/
def monicGamma (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n = 0 then 0 else measurePolyNormSq μ (P n) / measurePolyNormSq μ (P (n - 1))

/-- Definitional expansion of `monicGamma`. -/
theorem monicGamma_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    monicGamma μ P n =
      if n = 0 then 0 else measurePolyNormSq μ (P n) / measurePolyNormSq μ (P (n - 1)) :=
  (rfl)

@[simp, grind =]
theorem monicGamma_zero (μ : Measure ℝ) (P : ℕ → ℝ[X]) :
    monicGamma μ P 0 = 0 := by
  simp [monicGamma_def]

theorem monicGamma_pos {μ : Measure ℝ} {P : ℕ → ℝ[X]} (hP : IsMonicOrthogonalSeq μ P)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < monicGamma μ P n := by
  rw [monicGamma_def, ite_eq_right (by omega)]
  exact div_pos (hP.normSq_pos n) (hP.normSq_pos (n - 1))

/-- Classical monic three-term recurrence relation
`X * P n = P (n + 1) + C (monicBeta μ P n) * P n + C (monicGamma μ P n) * P (n - 1)` for all
`n : ℕ`. -/
theorem IsMonicOrthogonalSeq.three_term_recurrence {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) (n : ℕ) :
    X * P n =
      P (n + 1) + C (monicBeta μ P n) * P n + C (monicGamma μ P n) * P (n - 1) := by
  have hmon : (X * P n).Monic := monic_X.mul (hP.monic n)
  have hdeg : (X * P n).natDegree = n + 1 := by
    rw [natDegree_X_mul (hP.ne_zero n), hP.natDegree n]
  rw [hP.monic_eq_add_sum hmon hdeg]
  cases n with
  | zero =>
    rw [sum_range_one, monicGamma_zero, map_zero, zero_mul, add_zero, monicBeta_def]
  | succ m =>
    rw [sum_range_succ, sum_range_succ]
    have hlow : ∑ k ∈ range m,
        C (measurePolyInner μ (X * P (m + 1)) (P k) / measurePolyNormSq μ (P k)) * P k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkdeg : (X * P k).natDegree < m + 1 := by
        rw [natDegree_X_mul (hP.ne_zero k), hP.natDegree k]
        exact Nat.succ_lt_succ (mem_range.mp hk)
      rw [measurePolyInner_mul_left, measurePolyInner_comm,
        hP.ortho_of_natDegree_lt hkdeg, zero_div, map_zero, zero_mul]
    have hsub : measurePolyInner μ (X * P (m + 1)) (P m) = measurePolyNormSq μ (P (m + 1)) := by
      rw [measurePolyInner_mul_left, measurePolyInner_comm]
      have hmdeg : (X * P m).natDegree ≤ m + 1 := by
        rw [natDegree_X_mul (hP.ne_zero m), hP.natDegree m]
      rw [hP.inner_of_natDegree_le hmdeg, coeff_X_mul, hP.coeff_self m, one_mul]
    rw [hlow, zero_add, hsub, monicBeta_def, monicGamma_def, ite_eq_right (Nat.succ_ne_zero m),
      Nat.add_sub_cancel]
    ring

/-- Shifted three-term recurrence
`(X - C a) * P n = P (n + 1) + C (monicBeta μ P n - a) * P n + C (monicGamma μ P n) * P (n - 1)`.
-/
theorem IsMonicOrthogonalSeq.shifted_three_term_recurrence {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsMonicOrthogonalSeq μ P) (a : ℝ) (n : ℕ) :
    (X - C a) * P n =
      P (n + 1) + C (monicBeta μ P n - a) * P n + C (monicGamma μ P n) * P (n - 1) := by
  have h := hP.three_term_recurrence n
  rw [sub_mul, h, map_sub]
  ring

/-! ### Double Geronimus inner product and quadratic measure modification -/

/-- Quadratic Christoffel/Geronimus measure modification `dμ(x) = (x - a) ^ 2 dμ_{gg}(x)`. -/
def quadModMeasure (μ_gg : Measure ℝ) (a : ℝ) : Measure ℝ :=
  μ_gg.withDensity fun x ↦ ENNReal.ofReal ((x - a) ^ 2)

/-- Definitional expansion of `quadModMeasure`. -/
theorem quadModMeasure_def (μ_gg : Measure ℝ) (a : ℝ) :
    quadModMeasure μ_gg a = μ_gg.withDensity fun x ↦ ENNReal.ofReal ((x - a) ^ 2) :=
  (rfl)

/-- Bochner integration against `quadModMeasure μ_gg a` equals integration of `(x - a) ^ 2 * f x`
against `μ_gg`. -/
theorem integral_quadModMeasure (μ_gg : Measure ℝ) (a : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(quadModMeasure μ_gg a) = ∫ x, (x - a) ^ 2 * f x ∂μ_gg := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((x - a) ^ 2) :=
    ((continuous_id.sub continuous_const).pow 2).measurable.ennreal_ofReal
  rw [quadModMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg (x - a))]

/-- If all monomial moments are integrable with respect to `μ_gg`, then all monomial moments are
also integrable with respect to `quadModMeasure μ_gg a`. -/
theorem integrable_pow_quadModMeasure {μ_gg : Measure ℝ}
    (hpow : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ_gg) (a : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (quadModMeasure μ_gg a) := by
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((x - a) ^ 2) :=
    ((continuous_id.sub continuous_const).pow 2).measurable.ennreal_ofReal
  rw [quadModMeasure_def,
    integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_eval_of_integrable_pow hpow ((X - C a) ^ 2 * X ^ k)).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg (x - a))]
  simp [mul_comm]

/-- Fundamental algebraic shift identity for `quadModMeasure`:
`⟨p, q⟩_{quadModMeasure μ_gg a} = ⟨(X - C a)^2 * p, q⟩_{μ_gg}`. -/
theorem measurePolyInner_quadModMeasure (μ_gg : Measure ℝ) (a : ℝ) (p q : ℝ[X]) :
    measurePolyInner (quadModMeasure μ_gg a) p q =
      measurePolyInner μ_gg ((X - C a) ^ 2 * p) q := by
  rw [measurePolyInner_def, measurePolyInner_def, integral_quadModMeasure]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_assoc]

/-- Derevyagin–Marcellán double Geronimus Sobolev inner product combining `L²(μ_gg)` integration
with the `2 × 2` moment-compensated point-jet bilinear form at `x = a` with parameters
`b, c, d : ℝ`. -/
def doubleGeronimusMatrixInner (μ_gg : Measure ℝ) (a b c d : ℝ) (p q : ℝ[X]) : ℝ :=
  measurePolyInner μ_gg p q +
    p.eval a * ((b - ∫ _x, (1 : ℝ) ∂μ_gg) * q.eval a +
      (c - ∫ x, x ∂μ_gg) * q.derivative.eval a) +
    p.derivative.eval a * ((c - ∫ x, x ∂μ_gg) * q.eval a +
      (d - ∫ x, x ^ 2 ∂μ_gg) * q.derivative.eval a)

/-- Definitional expansion of `doubleGeronimusMatrixInner`. -/
theorem doubleGeronimusMatrixInner_def (μ_gg : Measure ℝ) (a b c d : ℝ) (p q : ℝ[X]) :
    doubleGeronimusMatrixInner μ_gg a b c d p q =
      measurePolyInner μ_gg p q +
        p.eval a * ((b - ∫ _x, (1 : ℝ) ∂μ_gg) * q.eval a +
          (c - ∫ x, x ∂μ_gg) * q.derivative.eval a) +
        p.derivative.eval a * ((c - ∫ x, x ∂μ_gg) * q.eval a +
          (d - ∫ x, x ^ 2 ∂μ_gg) * q.derivative.eval a) :=
  (rfl)

/-- Symmetry of `doubleGeronimusMatrixInner`. -/
theorem doubleGeronimusMatrixInner_comm (μ_gg : Measure ℝ) (a b c d : ℝ) (p q : ℝ[X]) :
    doubleGeronimusMatrixInner μ_gg a b c d p q =
      doubleGeronimusMatrixInner μ_gg a b c d q p := by
  rw [doubleGeronimusMatrixInner_def, doubleGeronimusMatrixInner_def, measurePolyInner_comm]
  ring

/-- Algebraic consistency of the Derevyagin–Marcellán double Geronimus inner product:
`⟨(X - C a)^2 * p, q⟩_{gg} = ⟨p, q⟩_{quadModMeasure μ_gg a}` because `(X - C a)^2 * p` and its
first derivative both vanish at `x = a`. -/
theorem doubleGeronimusMatrixInner_quad_mul_left (μ_gg : Measure ℝ) (a b c d : ℝ)
    (p q : ℝ[X]) :
    doubleGeronimusMatrixInner μ_gg a b c d ((X - C a) ^ 2 * p) q =
      measurePolyInner (quadModMeasure μ_gg a) p q := by
  have heval : ((X - C a) ^ 2 * p).eval a = 0 := by simp
  have hderiv : ((X - C a) ^ 2 * p).derivative.eval a = 0 := by
    rw [derivative_mul, sq, derivative_mul, derivative_sub, derivative_X, derivative_C]
    simp
  rw [doubleGeronimusMatrixInner_def, heval, hderiv, zero_mul, zero_mul, add_zero, add_zero,
    measurePolyInner_quadModMeasure]

/-! ### Double Geronimus connection coefficients `B_n, C_n` and norm identity -/

/-- Subleading connection coefficient `B_n` expanding `P_gg n` in the `μ`-orthogonal basis `P`:
`0` at `n = 0` and `⟨P_gg n, P (n - 1)⟩_0 / ‖P (n - 1)‖_0²` for `n ≥ 1`. -/
def geronimusB (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n = 0 then 0 else measurePolyInner μ (P_gg n) (P (n - 1)) / measurePolyNormSq μ (P (n - 1))

/-- Definitional expansion of `geronimusB`. -/
theorem geronimusB_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    geronimusB μ P P_gg n =
      if n = 0 then 0
      else measurePolyInner μ (P_gg n) (P (n - 1)) / measurePolyNormSq μ (P (n - 1)) :=
  (rfl)

@[simp, grind =]
theorem geronimusB_zero (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) :
    geronimusB μ P P_gg 0 = 0 := by
  simp [geronimusB_def]

/-- Second subleading connection coefficient `C_n` expanding `P_gg n` in `{P k}`:
`0` for `n < 2` and `⟨P_gg n, P (n - 2)⟩_0 / ‖P (n - 2)‖_0²` for `n ≥ 2`. -/
def geronimusC (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n < 2 then 0 else measurePolyInner μ (P_gg n) (P (n - 2)) / measurePolyNormSq μ (P (n - 2))

/-- Definitional expansion of `geronimusC`. -/
theorem geronimusC_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    geronimusC μ P P_gg n =
      if n < 2 then 0
      else measurePolyInner μ (P_gg n) (P (n - 2)) / measurePolyNormSq μ (P (n - 2)) :=
  (rfl)

@[simp, grind =]
theorem geronimusC_zero (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) :
    geronimusC μ P P_gg 0 = 0 := by
  simp [geronimusC_def]

@[simp, grind =]
theorem geronimusC_one (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) :
    geronimusC μ P P_gg 1 = 0 := by
  simp [geronimusC_def]

section DoubleGeronimusRelations

variable {μ μ_gg : Measure ℝ} {P P_gg : ℕ → ℝ[X]} {a : ℝ}

/-- Three-term expansion of the double Geronimus polynomials `P_gg n` in terms of the original
orthogonal polynomials `P`:
`P_gg n = P n + B_n P (n - 1) + C_n P (n - 2)` for all `n : ℕ` (including `n = 0` where
`B_0 = C_0 = 0`, and `n = 1` where `C_1 = 0`). -/
theorem geronimus_three_term_expansion
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (n : ℕ) :
    P_gg n =
      P n + C (geronimusB μ P P_gg n) * P (n - 1) + C (geronimusC μ P P_gg n) * P (n - 2) := by
  rw [hP.monic_eq_add_sum (hPgg.monic n) (hPgg.natDegree n)]
  rcases n with _ | _ | r
  · simp
  · simp [geronimusB_def]
  · rw [show r + 1 + 1 = r + 2 by omega, sum_range_succ, sum_range_succ]
    have hlow : ∑ k ∈ range r,
        C (measurePolyInner μ (P_gg (r + 2)) (P k) / measurePolyNormSq μ (P k)) * P k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkdeg : ((X - C a) ^ 2 * P k).natDegree < r + 2 := by
        have hxa : (X - C a) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero a)
        rw [natDegree_mul hxa (hP.ne_zero k), natDegree_pow, natDegree_X_sub_C, mul_one,
          hP.natDegree k]
        linarith [mem_range.mp hk]
      have hz : measurePolyInner μ (P_gg (r + 2)) (P k) = 0 := by
        rw [measurePolyInner_comm, hquad, hPgg.ortho_of_natDegree_lt hkdeg]
      rw [hz, zero_div, map_zero, zero_mul]
    rw [hlow, zero_add, geronimusB_def, ite_eq_right (by omega : r + 2 ≠ 0),
      geronimusC_def, ite_eq_right (by omega : ¬ r + 2 < 2),
      show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
    ring

/-- Norm relation `‖P_gg k‖_{gg}² = C_k * ‖P (k - 2)‖_0²` for all `2 ≤ k`. -/
theorem geronimus_normSq_eq
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    {k : ℕ} (hk : 2 ≤ k) :
    measurePolyNormSq μ_gg (P_gg k) =
      geronimusC μ P P_gg k * measurePolyNormSq μ (P (k - 2)) := by
  have hxa : ((X - C a) ^ 2).Monic := (monic_X_sub_C a).pow 2
  have hqmon : ((X - C a) ^ 2 * P_gg (k - 2)).Monic := hxa.mul (hPgg.monic (k - 2))
  have hqdeg : ((X - C a) ^ 2 * P_gg (k - 2)).natDegree = k := by
    rw [natDegree_mul hxa.ne_zero (hPgg.ne_zero (k - 2)), natDegree_pow, natDegree_X_sub_C,
      mul_one, hPgg.natDegree (k - 2)]
    omega
  have hqcoeff : ((X - C a) ^ 2 * P_gg (k - 2)).coeff k = 1 := by
    simpa [leadingCoeff, hqdeg] using hqmon.leadingCoeff
  have hinner1 : measurePolyInner μ_gg ((X - C a) ^ 2 * P_gg (k - 2)) (P_gg k) =
      measurePolyNormSq μ_gg (P_gg k) := by
    rw [hPgg.inner_of_natDegree_le hqdeg.le, hqcoeff, one_mul]
  rw [← hinner1, ← hquad (P_gg (k - 2)) (P_gg k),
    geronimus_three_term_expansion hP hPgg hquad (k - 2)]
  have h0 : measurePolyInner μ (P (k - 2)) (P_gg k) =
      geronimusC μ P P_gg k * measurePolyNormSq μ (P (k - 2)) := by
    rw [geronimusC_def, ite_eq_right (by omega), measurePolyInner_comm,
      div_mul_cancel₀ _ (hP.normSq_ne_zero (k - 2))]
  have htermB : measurePolyInner μ
      (C (geronimusB μ P P_gg (k - 2)) * P (k - 2 - 1)) (P_gg k) = 0 := by
    by_cases hk2 : k = 2
    · subst hk2; simp
    · have hdeg : ((X - C a) ^ 2 * P (k - 2 - 1)).natDegree < k := by
        rw [natDegree_mul hxa.ne_zero (hP.ne_zero _), natDegree_pow, natDegree_X_sub_C, mul_one,
          hP.natDegree]
        omega
      rw [measurePolyInner_C_mul_left, hquad, hPgg.ortho_of_natDegree_lt hdeg, mul_zero]
  have htermC : measurePolyInner μ
      (C (geronimusC μ P P_gg (k - 2)) * P (k - 2 - 2)) (P_gg k) = 0 := by
    by_cases hk3 : k < 4
    · have hklt : k - 2 < 2 := by omega
      rw [geronimusC_def, ite_eq_left hklt, map_zero, zero_mul, measurePolyInner_zero_left]
    · have hdeg : ((X - C a) ^ 2 * P (k - 2 - 2)).natDegree < k := by
        rw [natDegree_mul hxa.ne_zero (hP.ne_zero _), natDegree_pow, natDegree_X_sub_C, mul_one,
          hP.natDegree]
        omega
      rw [measurePolyInner_C_mul_left, hquad, hPgg.ortho_of_natDegree_lt hdeg, mul_zero]
  rw [measurePolyInner_add_left hP.integrable_pow, measurePolyInner_add_left hP.integrable_pow,
    h0, htermB, htermC, add_zero, add_zero]

/-- Strict positivity `0 < C_k` for all `2 ≤ k`. -/
theorem geronimusC_pos
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    {k : ℕ} (hk : 2 ≤ k) :
    0 < geronimusC μ P P_gg k := by
  have h := geronimus_normSq_eq hP hPgg hquad hk
  exact pos_of_mul_pos_left (h ▸ hPgg.normSq_pos k) (hP.normSq_pos (k - 2)).le

/-- Nonvanishing `C_k ≠ 0` for all `2 ≤ k`. -/
theorem geronimusC_ne_zero
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    {k : ℕ} (hk : 2 ≤ k) :
    geronimusC μ P P_gg k ≠ 0 :=
  (geronimusC_pos hP hPgg hquad hk).ne'

/-! ### Double Geronimus three-term and five-term recurrences and quadratic connection -/

/-- Diagonal recurrence coefficient `σ_{n, n}^{gg} = B_n - B_{n + 1} + (β_n - a)` of the double
Geronimus polynomials. -/
def sigmaDiagGG (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (a : ℝ) (n : ℕ) : ℝ :=
  geronimusB μ P P_gg n - geronimusB μ P P_gg (n + 1) + (monicBeta μ P n - a)

/-- Definitional expansion of `sigmaDiagGG`. -/
theorem sigmaDiagGG_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (a : ℝ) (n : ℕ) :
    sigmaDiagGG μ P P_gg a n =
      geronimusB μ P P_gg n - geronimusB μ P P_gg (n + 1) + (monicBeta μ P n - a) :=
  (rfl)

/-- Subdiagonal recurrence coefficient
`σ_{n, n - 1}^{gg} = (C_n ‖P_{n - 2}‖_0²) / (C_{n - 1} ‖P_{n - 3}‖_0²)` for `n ≥ 3`. -/
def sigmaSubGG (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) /
    (geronimusC μ P P_gg (n - 1) * measurePolyNormSq μ (P (n - 3)))

/-- Definitional expansion of `sigmaSubGG`. -/
theorem sigmaSubGG_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    sigmaSubGG μ P P_gg n =
      (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) /
        (geronimusC μ P P_gg (n - 1) * measurePolyNormSq μ (P (n - 3))) :=
  (rfl)

/-- Exact identity `monicBeta μ_gg P_gg n - a = sigmaDiagGG μ P P_gg a n` for every `n : ℕ`. -/
theorem monicBeta_sub_eq_sigmaDiagGG
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (n : ℕ) :
    monicBeta μ_gg P_gg n - a = sigmaDiagGG μ P P_gg a n := by
  have hPn_inner : measurePolyInner μ_gg (P n) (P_gg n) = measurePolyNormSq μ_gg (P_gg n) := by
    rw [hPgg.inner_of_natDegree_le (hP.natDegree n).le, hP.coeff_self n, one_mul]
  have hBterm : geronimusB μ P P_gg n *
      measurePolyInner μ_gg ((X - C a) * P (n - 1)) (P_gg n) =
      geronimusB μ P P_gg n * measurePolyNormSq μ_gg (P_gg n) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · congr 1
      have hmon : ((X - C a) * P (n - 1)).Monic := (monic_X_sub_C a).mul (hP.monic (n - 1))
      have hdeg : ((X - C a) * P (n - 1)).natDegree = n := by
        rw [natDegree_mul (X_sub_C_ne_zero a) (hP.ne_zero (n - 1)), natDegree_X_sub_C,
          hP.natDegree (n - 1)]
        omega
      have hcoeff : ((X - C a) * P (n - 1)).coeff n = 1 := by
        simpa [leadingCoeff, hdeg] using hmon.leadingCoeff
      rw [hPgg.inner_of_natDegree_le hdeg.le, hcoeff, one_mul]
  have hCterm : geronimusC μ P P_gg n *
      measurePolyInner μ_gg ((X - C a) * P (n - 2)) (P_gg n) = 0 := by
    by_cases hn2 : n < 2
    · rw [geronimusC_def, ite_eq_left hn2, zero_mul]
    · have hdeg : ((X - C a) * P (n - 2)).natDegree < n := by
        rw [natDegree_mul (X_sub_C_ne_zero a) (hP.ne_zero (n - 2)), natDegree_X_sub_C,
          hP.natDegree (n - 2)]
        omega
      rw [hPgg.ortho_of_natDegree_lt hdeg, mul_zero]
  have hGammaterm : monicGamma μ P n * measurePolyInner μ_gg (P (n - 1)) (P_gg n) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hdeg : (P (n - 1)).natDegree < n := by rw [hP.natDegree]; omega
      rw [hPgg.ortho_of_natDegree_lt hdeg, mul_zero]
  have hCsucc : geronimusC μ P P_gg (n + 1) * measurePolyInner μ_gg (P (n - 1)) (P_gg n) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hdeg : (P (n - 1)).natDegree < n := by rw [hP.natDegree]; omega
      rw [hPgg.ortho_of_natDegree_lt hdeg, mul_zero]
  have hPn1 : P (n + 1) = P_gg (n + 1) - C (geronimusB μ P P_gg (n + 1)) * P n -
      C (geronimusC μ P P_gg (n + 1)) * P (n - 1) := by
    have hexp := geronimus_three_term_expansion hP hPgg hquad (n + 1)
    simp only [Nat.add_sub_cancel] at hexp
    have hsub2 : n + 1 - 2 = n - 1 := by omega
    rw [hsub2] at hexp
    linear_combination -hexp
  have hPn1_inner : measurePolyInner μ_gg (P (n + 1)) (P_gg n) =
      - geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ_gg (P_gg n) := by
    rw [hPn1, measurePolyInner_sub_left hPgg.integrable_pow,
      measurePolyInner_sub_left hPgg.integrable_pow, hPgg.ortho (Nat.succ_ne_self n),
      measurePolyInner_C_mul_left, hPn_inner, measurePolyInner_C_mul_left, hCsucc]
    ring
  have hmain_inner : measurePolyInner μ_gg ((X - C a) * P_gg n) (P_gg n) =
      sigmaDiagGG μ P P_gg a n * measurePolyNormSq μ_gg (P_gg n) := by
    have hexp_n := geronimus_three_term_expansion hP hPgg hquad n
    calc measurePolyInner μ_gg ((X - C a) * P_gg n) (P_gg n)
        = measurePolyInner μ_gg ((X - C a) *
            (P n + C (geronimusB μ P P_gg n) * P (n - 1) +
              C (geronimusC μ P P_gg n) * P (n - 2))) (P_gg n) :=
          congrArg (fun q ↦ measurePolyInner μ_gg ((X - C a) * q) (P_gg n)) hexp_n
      _ = measurePolyInner μ_gg ((X - C a) * P n) (P_gg n) +
            geronimusB μ P P_gg n * measurePolyInner μ_gg ((X - C a) * P (n - 1)) (P_gg n) +
            geronimusC μ P P_gg n * measurePolyInner μ_gg ((X - C a) * P (n - 2)) (P_gg n) := by
          rw [mul_add, mul_add, measurePolyInner_add_left hPgg.integrable_pow,
            measurePolyInner_add_left hPgg.integrable_pow]
          have hc1 : (X - C a) * (C (geronimusB μ P P_gg n) * P (n - 1)) =
              C (geronimusB μ P P_gg n) * ((X - C a) * P (n - 1)) := by ring
          have hc2 : (X - C a) * (C (geronimusC μ P P_gg n) * P (n - 2)) =
              C (geronimusC μ P P_gg n) * ((X - C a) * P (n - 2)) := by ring
          rw [hc1, hc2, measurePolyInner_C_mul_left, measurePolyInner_C_mul_left]
      _ = sigmaDiagGG μ P P_gg a n * measurePolyNormSq μ_gg (P_gg n) := by
          rw [hP.shifted_three_term_recurrence a n,
            measurePolyInner_add_left hPgg.integrable_pow,
            measurePolyInner_add_left hPgg.integrable_pow,
            measurePolyInner_C_mul_left, measurePolyInner_C_mul_left,
            hPn1_inner, hPn_inner, hGammaterm, hBterm, hCterm, sigmaDiagGG_def]
          ring
  have hbeta : measurePolyInner μ_gg ((X - C a) * P_gg n) (P_gg n) =
      (monicBeta μ_gg P_gg n - a) * measurePolyNormSq μ_gg (P_gg n) := by
    rw [sub_mul, measurePolyInner_sub_left hPgg.integrable_pow, measurePolyInner_C_mul_left,
      ← measurePolyNormSq_eq_inner, monicBeta_def]
    field_simp [hPgg.normSq_ne_zero n]
  exact mul_right_cancel₀ (hPgg.normSq_ne_zero n) (hbeta.symm.trans hmain_inner)

/-- Exact identity `monicGamma μ_gg P_gg n = sigmaSubGG μ P P_gg n` for `3 ≤ n`. -/
theorem monicGamma_eq_sigmaSubGG
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    {n : ℕ} (hn : 3 ≤ n) :
    monicGamma μ_gg P_gg n = sigmaSubGG μ P P_gg n := by
  rw [monicGamma_def, ite_eq_right (by omega), sigmaSubGG_def,
    geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n),
    geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n - 1),
    show n - 1 - 2 = n - 3 by omega]

/-- Three-term recurrence relation for the double Geronimus polynomials valid for all `n : ℕ`:
`P_gg (n + 1) = (X - C a - C (sigmaDiagGG μ P P_gg a n)) * P_gg n -
  C (monicGamma μ_gg P_gg n) * P_gg (n - 1)`. -/
theorem doubleGeronimus_three_term
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (n : ℕ) :
    P_gg (n + 1) =
      (X - C a - C (sigmaDiagGG μ P P_gg a n)) * P_gg n -
        C (monicGamma μ_gg P_gg n) * P_gg (n - 1) := by
  have h := hPgg.shifted_three_term_recurrence a n
  rw [monicBeta_sub_eq_sigmaDiagGG hP hPgg hquad n] at h
  linear_combination -h

/-- Three-term recurrence relation for the double Geronimus polynomials for `3 ≤ n` with both
coefficients expressed explicitly in terms of `B_k, C_k, β_n`, and `‖P_m‖_0²`. -/
theorem doubleGeronimus_three_term_explicit
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    {n : ℕ} (hn : 3 ≤ n) :
    P_gg (n + 1) =
      (X - C a - C (sigmaDiagGG μ P P_gg a n)) * P_gg n -
        C (sigmaSubGG μ P P_gg n) * P_gg (n - 1) := by
  rw [← monicGamma_eq_sigmaSubGG hP hPgg hquad hn]
  exact doubleGeronimus_three_term hP hPgg hquad n

/-- Explicit coefficient `α_{n + 1, n + 1}^{gg}` in the five-term recurrence of
`(X - C a)^2 P_gg n`. -/
def alphaGGDiag1 (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (geronimusC μ P P_gg (n + 1) * geronimusB μ P P_gg n * measurePolyNormSq μ (P (n - 1)) +
    geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n)) /
      (geronimusC μ P P_gg (n + 1) * measurePolyNormSq μ (P (n - 1)))

theorem alphaGGDiag1_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    alphaGGDiag1 μ P P_gg n =
      (geronimusC μ P P_gg (n + 1) * geronimusB μ P P_gg n * measurePolyNormSq μ (P (n - 1)) +
        geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n)) /
          (geronimusC μ P P_gg (n + 1) * measurePolyNormSq μ (P (n - 1))) :=
  (rfl)

/-- Explicit coefficient `α_{n + 1, n}^{gg}` in the five-term recurrence of `(X - C a)^2 P_gg n`. -/
def alphaGGDiag0 (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (measurePolyNormSq μ (P n) + geronimusB μ P P_gg n ^ 2 * measurePolyNormSq μ (P (n - 1)) +
    geronimusC μ P P_gg n ^ 2 * measurePolyNormSq μ (P (n - 2))) /
      (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2)))

theorem alphaGGDiag0_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    alphaGGDiag0 μ P P_gg n =
      (measurePolyNormSq μ (P n) + geronimusB μ P P_gg n ^ 2 * measurePolyNormSq μ (P (n - 1)) +
        geronimusC μ P P_gg n ^ 2 * measurePolyNormSq μ (P (n - 2))) /
          (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) :=
  (rfl)

/-- Explicit coefficient `α_{n + 1, n - 1}^{gg}` in the five-term recurrence of
`(X - C a)^2 P_gg n`. -/
def alphaGGSub1 (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (geronimusB μ P P_gg n * measurePolyNormSq μ (P (n - 1)) +
    geronimusB μ P P_gg (n - 1) * geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) /
      (geronimusC μ P P_gg (n - 1) * measurePolyNormSq μ (P (n - 3)))

theorem alphaGGSub1_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    alphaGGSub1 μ P P_gg n =
      (geronimusB μ P P_gg n * measurePolyNormSq μ (P (n - 1)) +
        geronimusB μ P P_gg (n - 1) * geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) /
          (geronimusC μ P P_gg (n - 1) * measurePolyNormSq μ (P (n - 3))) :=
  (rfl)

/-- Explicit coefficient `α_{n + 1, n - 2}^{gg}` in the five-term recurrence of
`(X - C a)^2 P_gg n`. -/
def alphaGGSub2 (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) /
    (geronimusC μ P P_gg (n - 2) * measurePolyNormSq μ (P (n - 4)))

theorem alphaGGSub2_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    alphaGGSub2 μ P P_gg n =
      (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) /
        (geronimusC μ P P_gg (n - 2) * measurePolyNormSq μ (P (n - 4))) :=
  (rfl)

/-- General five-term recurrence relation for `(X - C a) ^ 2 * P_gg n` valid for all `n : ℕ`
with orthogonal-projection coefficients in `{P_gg k}`. -/
theorem doubleGeronimus_five_term
    (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (n : ℕ) :
    (X - C a) ^ 2 * P_gg n =
      P_gg (n + 2) +
        C (measurePolyInner μ (P_gg n) (P_gg (n + 1)) /
            measurePolyNormSq μ_gg (P_gg (n + 1))) * P_gg (n + 1) +
        C (measurePolyInner μ (P_gg n) (P_gg n) /
            measurePolyNormSq μ_gg (P_gg n)) * P_gg n +
        (if 1 ≤ n then
          C (measurePolyInner μ (P_gg n) (P_gg (n - 1)) /
              measurePolyNormSq μ_gg (P_gg (n - 1))) * P_gg (n - 1)
         else 0) +
        (if 2 ≤ n then
          C (measurePolyInner μ (P_gg n) (P_gg (n - 2)) /
              measurePolyNormSq μ_gg (P_gg (n - 2))) * P_gg (n - 2)
         else 0) := by
  have hmon : ((X - C a) ^ 2 * P_gg n).Monic := ((monic_X_sub_C a).pow 2).mul (hPgg.monic n)
  have hdeg : ((X - C a) ^ 2 * P_gg n).natDegree = n + 2 := by
    rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) (hPgg.ne_zero n), natDegree_pow,
      natDegree_X_sub_C, mul_one, hPgg.natDegree n]
    omega
  rw [hPgg.monic_eq_add_sum hmon hdeg]
  have hshift : ∀ k : ℕ,
      measurePolyInner μ_gg ((X - C a) ^ 2 * P_gg n) (P_gg k) =
        measurePolyInner μ (P_gg n) (P_gg k) := fun k ↦ (hquad (P_gg n) (P_gg k)).symm
  simp_rw [hshift]
  rcases n with _ | _ | m
  · simp [sum_range_succ]; ring
  · simp [sum_range_succ]; ring
  · rw [show m + 1 + 1 = m + 2 by omega, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ]
    have hlow : ∑ k ∈ range m,
        C (measurePolyInner μ (P_gg (m + 2)) (P_gg k) /
          measurePolyNormSq μ_gg (P_gg k)) * P_gg k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkdeg : ((X - C a) ^ 2 * P_gg k).natDegree < m + 2 := by
        rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) (hPgg.ne_zero k), natDegree_pow,
          natDegree_X_sub_C, mul_one, hPgg.natDegree k]
        linarith [mem_range.mp hk]
      have hz : measurePolyInner μ (P_gg (m + 2)) (P_gg k) = 0 := by
        rw [measurePolyInner_comm, hquad, hPgg.ortho_of_natDegree_lt hkdeg]
      rw [hz, zero_div, map_zero, zero_mul]
    rw [hlow, zero_add, ite_eq_left (by omega : 1 ≤ m + 2), ite_eq_left (by omega : 2 ≤ m + 2),
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega]
    ring

/-- Explicit five-term recurrence relation for `(X - C a) ^ 2 * P_gg n` for `4 ≤ n` with all four
coefficients expressed in terms of `B_k, C_k`, and `‖P_m‖_0²`. -/
theorem doubleGeronimus_five_term_explicit
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    {n : ℕ} (hn : 4 ≤ n) :
    (X - C a) ^ 2 * P_gg n =
      P_gg (n + 2) +
        C (alphaGGDiag1 μ P P_gg n) * P_gg (n + 1) +
        C (alphaGGDiag0 μ P P_gg n) * P_gg n +
        C (alphaGGSub1 μ P P_gg n) * P_gg (n - 1) +
        C (alphaGGSub2 μ P P_gg n) * P_gg (n - 2) := by
  rw [doubleGeronimus_five_term hPgg hquad n, ite_eq_left (by omega : 1 ≤ n),
    ite_eq_left (by omega : 2 ≤ n)]
  have hexp_n := geronimus_three_term_expansion hP hPgg hquad n
  have hexp_n1 := geronimus_three_term_expansion hP hPgg hquad (n + 1)
  have hexp_nm1 := geronimus_three_term_expansion hP hPgg hquad (n - 1)
  have hexp_nm2 := geronimus_three_term_expansion hP hPgg hquad (n - 2)
  have h_n_n1 : measurePolyInner μ (P_gg n) (P_gg (n + 1)) =
      geronimusC μ P P_gg (n + 1) * geronimusB μ P P_gg n * measurePolyNormSq μ (P (n - 1)) +
        geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n) := by
    rw [hexp_n, hexp_n1]
    simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega,
      measurePolyInner_add_left hP.integrable_pow, measurePolyInner_add_right hP.integrable_pow,
      measurePolyInner_C_mul_left, measurePolyInner_C_mul_right]
    rw [hP.ortho (by omega : n ≠ n + 1), ← measurePolyNormSq_eq_inner μ (P n),
      hP.ortho (by omega : n ≠ n - 1), hP.ortho (by omega : n - 1 ≠ n + 1),
      hP.ortho (by omega : n - 1 ≠ n), ← measurePolyNormSq_eq_inner μ (P (n - 1)),
      hP.ortho (by omega : n - 2 ≠ n + 1), hP.ortho (by omega : n - 2 ≠ n),
      hP.ortho (by omega : n - 2 ≠ n - 1)]
    ring
  have h_n_n : measurePolyInner μ (P_gg n) (P_gg n) =
      measurePolyNormSq μ (P n) + geronimusB μ P P_gg n ^ 2 * measurePolyNormSq μ (P (n - 1)) +
        geronimusC μ P P_gg n ^ 2 * measurePolyNormSq μ (P (n - 2)) := by
    rw [hexp_n]
    simp only [measurePolyInner_add_left hP.integrable_pow,
      measurePolyInner_add_right hP.integrable_pow,
      measurePolyInner_C_mul_left, measurePolyInner_C_mul_right]
    rw [← measurePolyNormSq_eq_inner μ (P n), hP.ortho (by omega : n ≠ n - 1),
      hP.ortho (by omega : n ≠ n - 2), hP.ortho (by omega : n - 1 ≠ n),
      ← measurePolyNormSq_eq_inner μ (P (n - 1)), hP.ortho (by omega : n - 1 ≠ n - 2),
      hP.ortho (by omega : n - 2 ≠ n), hP.ortho (by omega : n - 2 ≠ n - 1),
      ← measurePolyNormSq_eq_inner μ (P (n - 2))]
    ring
  have h_n_nm1 : measurePolyInner μ (P_gg n) (P_gg (n - 1)) =
      geronimusB μ P P_gg n * measurePolyNormSq μ (P (n - 1)) +
        geronimusB μ P P_gg (n - 1) * geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2)) := by
    rw [hexp_n, hexp_nm1]
    simp only [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
      measurePolyInner_add_left hP.integrable_pow, measurePolyInner_add_right hP.integrable_pow,
      measurePolyInner_C_mul_left, measurePolyInner_C_mul_right]
    rw [hP.ortho (by omega : n ≠ n - 1), hP.ortho (by omega : n ≠ n - 2),
      hP.ortho (by omega : n ≠ n - 3), ← measurePolyNormSq_eq_inner μ (P (n - 1)),
      hP.ortho (by omega : n - 1 ≠ n - 2), hP.ortho (by omega : n - 1 ≠ n - 3),
      hP.ortho (by omega : n - 2 ≠ n - 1), ← measurePolyNormSq_eq_inner μ (P (n - 2)),
      hP.ortho (by omega : n - 2 ≠ n - 3)]
    ring
  have h_n_nm2 : measurePolyInner μ (P_gg n) (P_gg (n - 2)) =
      geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2)) := by
    rw [hexp_n, hexp_nm2]
    simp only [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
      measurePolyInner_add_left hP.integrable_pow, measurePolyInner_add_right hP.integrable_pow,
      measurePolyInner_C_mul_left, measurePolyInner_C_mul_right]
    rw [hP.ortho (by omega : n ≠ n - 2), hP.ortho (by omega : n ≠ n - 3),
      hP.ortho (by omega : n ≠ n - 4), hP.ortho (by omega : n - 1 ≠ n - 2),
      hP.ortho (by omega : n - 1 ≠ n - 3), hP.ortho (by omega : n - 1 ≠ n - 4),
      ← measurePolyNormSq_eq_inner μ (P (n - 2)), hP.ortho (by omega : n - 2 ≠ n - 3),
      hP.ortho (by omega : n - 2 ≠ n - 4)]
    ring
  rw [h_n_n1, h_n_n, h_n_nm1, h_n_nm2,
    geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n + 1),
    geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n),
    geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n - 1),
    geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n - 2),
    show n + 1 - 2 = n - 1 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 2 - 2 = n - 4 by omega,
    alphaGGDiag1_def, alphaGGDiag0_def, alphaGGSub1_def, alphaGGSub2_def]

/-- Connection coefficient `σ_{n + 1, n + 1} = (B_{n + 1} ‖P_n‖_0²) / (C_{n + 1} ‖P_{n - 1}‖_0²)`
in `(X - C a)^2 P_n = P_gg (n + 2) + σ_{n + 1, n + 1} P_gg (n + 1) + σ_{n + 1, n} P_gg n`. -/
def sigmaConn1 (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  (geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n)) /
    (geronimusC μ P P_gg (n + 1) * measurePolyNormSq μ (P (n - 1)))

theorem sigmaConn1_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    sigmaConn1 μ P P_gg n =
      (geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n)) /
        (geronimusC μ P P_gg (n + 1) * measurePolyNormSq μ (P (n - 1))) :=
  (rfl)

/-- Connection coefficient `σ_{n + 1, n} = ‖P_n‖_0² / (C_n ‖P_{n - 2}‖_0²)` in
`(X - C a)^2 P_n = P_gg (n + 2) + σ_{n + 1, n + 1} P_gg (n + 1) + σ_{n + 1, n} P_gg n`. -/
def sigmaConn0 (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  measurePolyNormSq μ (P n) /
    (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2)))

theorem sigmaConn0_def (μ : Measure ℝ) (P P_gg : ℕ → ℝ[X]) (n : ℕ) :
    sigmaConn0 μ P P_gg n =
      measurePolyNormSq μ (P n) /
        (geronimusC μ P P_gg n * measurePolyNormSq μ (P (n - 2))) :=
  (rfl)

/-- Three-term connection formula expanding `(X - C a) ^ 2 * P n` in the double Geronimus basis
`{P_gg k}` for every `n : ℕ`:
`(X - C a)^2 P_n = P_gg (n + 2) + (B_{n+1} ‖P_n‖_0² / ‖P_gg (n+1)‖_{gg}²) P_gg (n + 1)
  + (‖P_n‖_0² / ‖P_gg n‖_{gg}²) P_gg n`. -/
theorem quad_mul_std_eq_doubleGeronimus
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    (n : ℕ) :
    (X - C a) ^ 2 * P n =
      P_gg (n + 2) +
        C ((geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n)) /
            measurePolyNormSq μ_gg (P_gg (n + 1))) * P_gg (n + 1) +
        C (measurePolyNormSq μ (P n) / measurePolyNormSq μ_gg (P_gg n)) * P_gg n := by
  have hmon : ((X - C a) ^ 2 * P n).Monic := ((monic_X_sub_C a).pow 2).mul (hP.monic n)
  have hdeg : ((X - C a) ^ 2 * P n).natDegree = n + 2 := by
    rw [natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) (hP.ne_zero n), natDegree_pow,
      natDegree_X_sub_C, mul_one, hP.natDegree n]
    omega
  rw [hPgg.monic_eq_add_sum hmon hdeg, sum_range_succ, sum_range_succ]
  have hlow : ∑ k ∈ range n,
      C (measurePolyInner μ_gg ((X - C a) ^ 2 * P n) (P_gg k) /
        measurePolyNormSq μ_gg (P_gg k)) * P_gg k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkdeg : (P_gg k).natDegree < n := by rw [hPgg.natDegree k]; exact mem_range.mp hk
    rw [← hquad (P n) (P_gg k), measurePolyInner_comm, hP.ortho_of_natDegree_lt hkdeg,
      zero_div, map_zero, zero_mul]
  have htop : measurePolyInner μ_gg ((X - C a) ^ 2 * P n) (P_gg (n + 1)) =
      geronimusB μ P P_gg (n + 1) * measurePolyNormSq μ (P n) := by
    rw [← hquad (P n) (P_gg (n + 1)), measurePolyInner_comm,
      geronimusB_def, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel,
      div_mul_cancel₀ _ (hP.normSq_ne_zero n)]
  have hmid : measurePolyInner μ_gg ((X - C a) ^ 2 * P n) (P_gg n) =
      measurePolyNormSq μ (P n) := by
    rw [← hquad (P n) (P_gg n), measurePolyInner_comm,
      hP.inner_of_natDegree_le (hPgg.natDegree n).le, hPgg.coeff_self n, one_mul]
  rw [hlow, zero_add, htop, hmid]
  ring

/-- Explicit connection formula `(X - C a)^2 P_n = P_gg (n + 2) + σ_{n+1, n+1} P_gg (n + 1)
  + σ_{n+1, n} P_gg n` for `2 ≤ n` in terms of `B_{n + 1}, C_{n + 1}, C_n`, and `‖P_m‖_0²`. -/
theorem quad_mul_std_eq_doubleGeronimus_explicit
    (hP : IsMonicOrthogonalSeq μ P) (hPgg : IsMonicOrthogonalSeq μ_gg P_gg)
    (hquad : ∀ p q : ℝ[X], measurePolyInner μ p q = measurePolyInner μ_gg ((X - C a) ^ 2 * p) q)
    {n : ℕ} (hn : 2 ≤ n) :
    (X - C a) ^ 2 * P n =
      P_gg (n + 2) + C (sigmaConn1 μ P P_gg n) * P_gg (n + 1) +
        C (sigmaConn0 μ P P_gg n) * P_gg n := by
  rw [quad_mul_std_eq_doubleGeronimus hP hPgg hquad n,
    geronimus_normSq_eq hP hPgg hquad (by omega : 2 ≤ n + 1),
    geronimus_normSq_eq hP hPgg hquad hn,
    show n + 1 - 2 = n - 1 by omega, sigmaConn1_def, sigmaConn0_def]

end DoubleGeronimusRelations

end Papers.arxiv_2604_10276
