module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolibjon Ismoilov, "Sharp sign uncertainty
   for trigonometric polynomials", arXiv:2606.02299, https://arxiv.org/abs/2606.02299. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2606_02299.Basic

import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal Polynomials on the Real Line: Recurrence and Christoffel–Darboux

This module establishes the unit-interval measure framework, positivity of polynomial integrals,
moment Gram matrices, monic orthogonal polynomials `oprlPsi` (`Ψ_n(x; dμ)`), finite-support
termination, the three-term recurrence, and the Christoffel–Darboux identities (including the
confluent limit) from Section 1.5.2 and Section 5.2 of Tolibjon Ismoilov, *Sharp sign uncertainty
for trigonometric polynomials* (`arXiv:2606.02299v1`).

## Main declarations

* `Papers.«arxiv-2606.02299».IsUnitIntervalMeasure`: finite Borel measures supported on `[0, 1]`,
  with finite moments (`IsUnitIntervalMeasure.hasFiniteMoments`) and strict positivity of integrals
  of nonnegative nonzero polynomials under infinite support.
* `Papers.«arxiv-2606.02299».oprlGramMatrix`, `Papers.«arxiv-2606.02299».oprlPsi`,
  `Papers.«arxiv-2606.02299».oprlNormSq`: moment Gram matrices, monic orthogonal polynomials
  `Ψ_n(x; dμ)` on `ℝ`, uniqueness, orthogonality, and finite-support termination.
* `Papers.«arxiv-2606.02299».oprlRecAlpha`, `Papers.«arxiv-2606.02299».oprlRecBeta`,
  `Papers.«arxiv-2606.02299».X_mul_oprlPsi_eq`: three-term recurrence with positive off-diagonal
  coefficients `oprlRecBeta μ (n + 1) = oprlNormSq μ (n + 1) / oprlNormSq μ n`.
* `Papers.«arxiv-2606.02299».oprl_christoffelDarboux`,
  `Papers.«arxiv-2606.02299».oprl_christoffelDarboux_confluent`: Christoffel–Darboux and
  confluent Christoffel–Darboux identities.

## Source correspondence

* Section 1.5.2 (lines 393–397 of `arXiv:2606.02299v1`): `IsUnitIntervalMeasure`, `oprlPsi`,
  `oprlPsi_eq_prod_support_of_finite`.
* Lemma `lem:basic-facts-about-orthogonal-polynomials-on-real-line` part (i) (Section 5.2, lines
  1259–1268): `oprl_christoffelDarboux`, `oprl_christoffelDarboux_confluent`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02299

open Set Finset MeasureTheory Polynomial
open scoped ENNReal Matrix

/-! ### Unit-interval measures, moments, and positivity -/

/-- A Borel measure `μ` on `ℝ` is a unit-interval measure if it is finite and assigns zero
measure to the complement of `[0, 1]`. -/
def IsUnitIntervalMeasure (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0

theorem isUnitIntervalMeasure_def (μ : Measure ℝ) :
    IsUnitIntervalMeasure μ = (IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) := by
  rfl

@[simp, grind =]
theorem isUnitIntervalMeasure_iff {μ : Measure ℝ} :
    IsUnitIntervalMeasure μ ↔ IsFiniteMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rfl

/-- A unit-interval measure is finite. -/
theorem IsUnitIntervalMeasure.isFiniteMeasure {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) :
    IsFiniteMeasure μ :=
  hμ.1

/-- A unit-interval measure assigns zero measure to `(Set.Icc (0 : ℝ) 1)ᶜ`. -/
theorem IsUnitIntervalMeasure.measure_compl_Icc_eq_zero {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  hμ.2

/-- Almost every point with respect to a unit-interval measure lies in `[0, 1]`. -/
theorem IsUnitIntervalMeasure.ae_mem_Icc {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_iff.mpr hμ.2

/-- The topological support of a unit-interval measure is contained in `[0, 1]`. -/
theorem IsUnitIntervalMeasure.support_subset_Icc {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) :
    μ.support ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  by_contra hnot
  have hpos : 0 < μ (Set.Icc (0 : ℝ) 1)ᶜ :=
    (Measure.mem_support_iff_forall x).mp hx (Set.Icc (0 : ℝ) 1)ᶜ
      (isClosed_Icc.isOpen_compl.mem_nhds hnot)
  rw [hμ.2] at hpos
  exact lt_irrefl 0 hpos

/-- Every unit-interval measure has finite moments of all orders. -/
theorem IsUnitIntervalMeasure.hasFiniteMoments {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) :
    HasFiniteMoments μ := by
  have := hμ.isFiniteMeasure
  refine hasFiniteMoments_of_ae_abs_le (R := 1) ?_
  filter_upwards [hμ.ae_mem_Icc] with x hx
  exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma continuousOn_ge_of_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    (hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f x) : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
  have hcl : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
  have hmem : Set.Ioo (0 : ℝ) 1 ⊆ f ⁻¹' Set.Ici 0 := fun y hy ↦ hIoo y hy
  intro x hx
  exact (isClosed_Ici.preimage hf).closure_subset_iff.mpr hmem (hcl hx)

private lemma integral_eval_pos_of_nonneg_of_exists_support {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) {q : ℝ[X]} (hq_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x)
    (hx₀ : ∃ x₀ ∈ μ.support, q.eval x₀ ≠ 0) :
    0 < ∫ x, q.eval x ∂μ := by
  have := hμ.isFiniteMeasure
  rcases hx₀ with ⟨x₀, hx₀_supp, hx₀_ne⟩
  have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) 1 := hμ.support_subset_Icc hx₀_supp
  have hx₀_pos : 0 < q.eval x₀ := lt_of_le_of_ne (hq_nn x₀ hx₀_Icc) hx₀_ne.symm
  let g : ℝ → ℝ := fun x ↦ max (q.eval x) 0
  have hae : (fun x ↦ q.eval x) =ᵐ[μ] g := by
    filter_upwards [hμ.ae_mem_Icc] with x hx
    exact (max_eq_left (hq_nn x hx)).symm
  have hint_q : Integrable (fun x ↦ q.eval x) μ :=
    integrable_eval_of_hasFiniteMoments hμ.hasFiniteMoments q
  have hint_g : Integrable g μ := hint_q.congr hae
  have hpos_open : IsOpen {x : ℝ | 0 < q.eval x} := isOpen_Ioi.preimage q.continuous
  have hpos_meas : 0 < μ {x : ℝ | 0 < q.eval x} :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp _ (hpos_open.mem_nhds hx₀_pos)
  have hsub : {x : ℝ | 0 < q.eval x} ⊆ Function.support g := fun x hx ↦
    Function.mem_support.mpr (ne_of_gt (lt_max_of_lt_left hx))
  have hsupp_pos : 0 < μ (Function.support g) := hpos_meas.trans_le (measure_mono hsub)
  have hg_pos : 0 < ∫ x, g x ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun x ↦ le_max_right _ _) hint_g).mpr hsupp_pos
  rwa [integral_congr_ae hae]

/-- If `μ` is a unit-interval measure with infinite support and `q ≠ 0` is nonnegative on
`[0, 1]`, then `∫ x, q.eval x ∂μ > 0`. -/
theorem IsUnitIntervalMeasure.integral_eval_pos_of_nonneg {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {q : ℝ[X]} (hq : q ≠ 0)
    (hq_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) :
    0 < ∫ x, q.eval x ∂μ := by
  classical
  obtain ⟨x₀, hx₀_supp, hx₀_not⟩ := (hsupp.sdiff q.roots.toFinset.finite_toSet).nonempty
  have hx₀_ne : q.eval x₀ ≠ 0 := fun h0 ↦
    hx₀_not (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0)))
  exact integral_eval_pos_of_nonneg_of_exists_support hμ hq_nn ⟨x₀, hx₀_supp, hx₀_ne⟩

/-- If `μ` is a unit-interval measure with infinite support and `q ≠ 0` is nonnegative on
`(0, 1)`, then `∫ x, q.eval x ∂μ > 0`. -/
theorem IsUnitIntervalMeasure.integral_eval_pos_of_nonneg_Ioo {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite) {q : ℝ[X]} (hq : q ≠ 0)
    (hq_nn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q.eval x) :
    0 < ∫ x, q.eval x ∂μ :=
  hμ.integral_eval_pos_of_nonneg hsupp hq (continuousOn_ge_of_Ioo q.continuous hq_nn)

/-- If `μ` is a unit-interval measure with infinite support, then `polyInner μ q q > 0` for
every nonzero polynomial `q : ℝ[X]`. -/
theorem IsUnitIntervalMeasure.polyInner_self_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {q : ℝ[X]} (hq : q ≠ 0) :
    0 < polyInner μ q q := by
  have hsq : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hpos := hμ.integral_eval_pos_of_nonneg hsupp hsq fun x _ ↦ by
    simpa [eval_pow] using sq_nonneg (q.eval x)
  simpa [polyInner_def, eval_pow, sq] using hpos

/-- For a unit-interval measure with finite support `S`, any nonzero polynomial of degree `< S.card`
has strictly positive `L²(μ)` norm squared. -/
theorem IsUnitIntervalMeasure.polyInner_self_pos_of_support_finite {μ : Measure ℝ}
    (hμ : IsUnitIntervalMeasure μ) (hfin : μ.support.Finite) {q : ℝ[X]} (hq : q ≠ 0)
    (hdeg : q.degree < (hfin.toFinset.card : WithBot ℕ)) :
    0 < polyInner μ q q := by
  classical
  have hlt : q.roots.toFinset.card < hfin.toFinset.card := by
    have h1 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
    have h2 : q.roots.card ≤ q.natDegree := card_roots' q
    rw [degree_eq_natDegree hq] at hdeg
    exact (h1.trans h2).trans_lt (WithBot.coe_lt_coe.mp hdeg)
  obtain ⟨x₀, hx₀S, hx₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hx₀_supp : x₀ ∈ μ.support := hfin.mem_toFinset.mp hx₀S
  have hx₀_ne : (q ^ 2).eval x₀ ≠ 0 := by
    rw [eval_pow]
    refine pow_ne_zero 2 fun h0 ↦ hx₀_not ?_
    exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr h0)
  have hpos := integral_eval_pos_of_nonneg_of_exists_support hμ
    (fun x _ ↦ by simpa [eval_pow] using sq_nonneg (q.eval x)) ⟨x₀, hx₀_supp, hx₀_ne⟩
  simpa [polyInner_def, eval_pow, sq] using hpos

/-! ### Moment Gram matrix and monic OPRL `oprlPsi` -/

/-- The `n × n` real moment Gram matrix of `μ`, with `(i, j)` entry `polyInner μ (X ^ i) (X ^ j)`.
-/
def oprlGramMatrix (μ : Measure ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ polyInner μ (X ^ i.1) (X ^ j.1)

theorem oprlGramMatrix_def (μ : Measure ℝ) (n : ℕ) :
    oprlGramMatrix μ n = Matrix.of fun i j ↦ polyInner μ (X ^ i.1) (X ^ j.1) := by
  rfl

@[simp, grind =]
theorem oprlGramMatrix_apply (μ : Measure ℝ) (n : ℕ) (i j : Fin n) :
    oprlGramMatrix μ n i j = polyInner μ (X ^ i.1) (X ^ j.1) := by
  rfl

/-- Every moment Gram matrix `oprlGramMatrix μ n` is symmetric (Hermitian over `ℝ`). -/
theorem oprlGramMatrix_isHermitian (μ : Measure ℝ) (n : ℕ) :
    (oprlGramMatrix μ n).IsHermitian := by
  ext i j
  simp [oprlGramMatrix_apply, polyInner_comm]

/-- Quadratic form identity for `oprlGramMatrix μ n` when `μ` has finite moments. -/
theorem dotProduct_oprlGramMatrix_mulVec {μ : Measure ℝ} (hμ : HasFiniteMoments μ) (n : ℕ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (oprlGramMatrix μ n *ᵥ x) =
      polyInner μ (∑ i : Fin n, C (x i) * X ^ i.1) (∑ j : Fin n, C (x j) * X ^ j.1) := by
  rw [polyInner_sum_left hμ]
  simp_rw [polyInner_sum_right hμ, polyInner_C_mul_left, polyInner_C_mul_right,
    dotProduct, Matrix.mulVec, dotProduct, oprlGramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For any finite-moment measure `μ`, `oprlGramMatrix μ n` is positive semidefinite. -/
theorem oprlGramMatrix_posSemidef {μ : Measure ℝ} (hμ : HasFiniteMoments μ) (n : ℕ) :
    (oprlGramMatrix μ n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (oprlGramMatrix_isHermitian μ n) fun x ↦ ?_
  simpa [dotProduct_oprlGramMatrix_mulVec hμ n x] using polyInner_self_nonneg μ _

private lemma sum_C_mul_X_pow_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    (∑ i : Fin n, C (x i) * X ^ i.1) ≠ 0 := fun hzero ↦ hx <| funext fun i ↦ by
  have hi := congrArg (fun q : ℝ[X] ↦ q.coeff i.1) hzero
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using hi

private lemma degree_sum_fin_C_mul_X_pow_lt (n : ℕ) (c : Fin n → ℝ) :
    (∑ i : Fin n, C (c i) * X ^ i.1).degree < (n : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦ ?_)
  calc
    (C (c i) * X ^ i.1).degree ≤ (C (c i)).degree + (X ^ i.1 : ℝ[X]).degree := degree_mul_le _ _
    _ ≤ 0 + (i.1 : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
    _ = (i.1 : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr i.isLt

/-- Positive definiteness of `oprlGramMatrix μ n` whenever `polyInner μ` is positive definite on
polynomials of degree strictly less than `n`. -/
theorem oprlGramMatrix_posDef_of_polyInner_pos {μ : Measure ℝ} (hμ : HasFiniteMoments μ) (n : ℕ)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.degree < n → 0 < polyInner μ q q) :
    (oprlGramMatrix μ n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (oprlGramMatrix_isHermitian μ n) fun x hx ↦ ?_
  simpa [dotProduct_oprlGramMatrix_mulVec hμ n x] using
    hpos _ (sum_C_mul_X_pow_ne_zero hx) (degree_sum_fin_C_mul_X_pow_lt n x)

/-- For a unit-interval measure with infinite support, `oprlGramMatrix μ n` is positive definite. -/
theorem oprlGramMatrix_posDef {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (oprlGramMatrix μ n).PosDef :=
  oprlGramMatrix_posDef_of_polyInner_pos hμ.hasFiniteMoments n fun _ hq _ ↦
    hμ.polyInner_self_pos hsupp hq

/-- Under infinite support on `[0, 1]`, `(oprlGramMatrix μ n).det > 0`. -/
theorem oprlGramMatrix_det_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < (oprlGramMatrix μ n).det :=
  (oprlGramMatrix_posDef hμ hsupp n).det_pos

/-- Under infinite support on `[0, 1]`, `oprlGramMatrix μ n` is invertible in `Matrix`. -/
theorem oprlGramMatrix_isUnit {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    IsUnit (oprlGramMatrix μ n) :=
  (oprlGramMatrix_posDef hμ hsupp n).isUnit

/-- The `n`-th monic orthogonal polynomial `Ψ_n(x; dμ)` on `ℝ`, obtained by inverting the moment
Gram matrix `oprlGramMatrix μ n`. -/
def oprlPsi (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  let b : Fin n → ℝ := fun i ↦ polyInner μ (X ^ n) (X ^ i.1)
  let c : Fin n → ℝ := (oprlGramMatrix μ n)⁻¹ *ᵥ b
  X ^ n - ∑ i : Fin n, C (c i) * X ^ i.1

theorem oprlPsi_def (μ : Measure ℝ) (n : ℕ) :
    oprlPsi μ n =
      X ^ n - ∑ i : Fin n,
        C (((oprlGramMatrix μ n)⁻¹ *ᵥ fun j : Fin n ↦ polyInner μ (X ^ n) (X ^ j.1)) i) *
          X ^ i.1 := by
  rfl

@[simp, grind =]
theorem oprlPsi_zero (μ : Measure ℝ) : oprlPsi μ 0 = 1 := by
  simp [oprlPsi_def]

/-- Every `oprlPsi μ n` is monic. -/
theorem oprlPsi_monic (μ : Measure ℝ) (n : ℕ) : (oprlPsi μ n).Monic := by
  rw [oprlPsi_def]
  exact (monic_X_pow n).sub_of_left
    (by simpa [degree_X_pow] using degree_sum_fin_C_mul_X_pow_lt n _)

/-- Every `oprlPsi μ n` has exact degree `n`. -/
theorem degree_oprlPsi (μ : Measure ℝ) (n : ℕ) : (oprlPsi μ n).degree = (n : WithBot ℕ) := by
  rw [oprlPsi_def, degree_sub_eq_left_of_degree_lt
    (by simpa [degree_X_pow] using degree_sum_fin_C_mul_X_pow_lt n _), degree_X_pow]

/-- Every `oprlPsi μ n` has exact natural degree `n`. -/
@[simp]
theorem natDegree_oprlPsi (μ : Measure ℝ) (n : ℕ) : (oprlPsi μ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_oprlPsi μ n)

/-- Every `oprlPsi μ n` is nonzero. -/
theorem oprlPsi_ne_zero (μ : Measure ℝ) (n : ℕ) : oprlPsi μ n ≠ 0 :=
  (oprlPsi_monic μ n).ne_zero

private lemma eq_sum_range_of_degree_lt {p : ℝ[X]} {n : ℕ} (hp : p.degree < (n : WithBot ℕ)) :
    p = ∑ k ∈ Finset.range n, C (p.coeff k) * X ^ k := by
  ext m
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))

/-- Monomial orthogonality of `oprlPsi μ n` whenever `oprlGramMatrix μ n` is invertible and `μ`
has finite moments. -/
theorem oprlPsi_orthog_X_pow_of_isUnit {μ : Measure ℝ} (hμ : HasFiniteMoments μ) {n : ℕ}
    (hunit : IsUnit (oprlGramMatrix μ n)) {k : ℕ} (hk : k < n) :
    polyInner μ (oprlPsi μ n) (X ^ k) = 0 := by
  let b : Fin n → ℝ := fun j ↦ polyInner μ (X ^ n) (X ^ j.1)
  let c : Fin n → ℝ := (oprlGramMatrix μ n)⁻¹ *ᵥ b
  let k₀ : Fin n := ⟨k, hk⟩
  have hlin : polyInner μ (oprlPsi μ n) (X ^ k) = b k₀ - (oprlGramMatrix μ n *ᵥ c) k₀ := by
    rw [oprlPsi_def, polyInner_sub_left hμ, polyInner_sum_left hμ]
    congr 1
    simp only [Matrix.mulVec, dotProduct, oprlGramMatrix_apply, polyInner_C_mul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c i * polyInner μ (X ^ i.1) (X ^ k) = polyInner μ (X ^ k₀.1) (X ^ i.1) * c i
    rw [polyInner_comm μ (X ^ k₀.1) (X ^ i.1)]
    ring
  have hdet : IsUnit (oprlGramMatrix μ n).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsolve : oprlGramMatrix μ n *ᵥ c = b := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [hlin, hsolve, sub_self]

/-- Uniqueness of `oprlPsi μ n` under positivity of `polyInner μ` on polynomials of degree `< n`.
-/
theorem oprlPsi_unique_of_polyInner_pos {μ : Measure ℝ} (hμ : HasFiniteMoments μ) {n : ℕ}
    (hpos : ∀ q : ℝ[X], q ≠ 0 → q.degree < n → 0 < polyInner μ q q) {p : ℝ[X]}
    (hpm : p.Monic) (hpd : p.degree = (n : WithBot ℕ))
    (hpo : ∀ k < n, polyInner μ p (X ^ k) = 0) :
    p = oprlPsi μ n := by
  let r : ℝ[X] := p - oprlPsi μ n
  have hr_deg : r.degree < (n : WithBot ℕ) := by
    rw [← hpd]
    exact degree_sub_lt_left (hpd.trans (degree_oprlPsi μ n).symm) hpm.ne_zero
      (hpm.leadingCoeff.trans (oprlPsi_monic μ n).leadingCoeff.symm)
  have hunit : IsUnit (oprlGramMatrix μ n) :=
    (oprlGramMatrix_posDef_of_polyInner_pos hμ n hpos).isUnit
  have hpr : polyInner μ p r = 0 := by
    rw [eq_sum_range_of_degree_lt hr_deg, polyInner_sum_right hμ]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [polyInner_C_mul_right, hpo k (Finset.mem_range.mp hk), mul_zero]
  have hqr : polyInner μ (oprlPsi μ n) r = 0 := by
    rw [eq_sum_range_of_degree_lt hr_deg, polyInner_sum_right hμ]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [polyInner_C_mul_right,
      oprlPsi_orthog_X_pow_of_isUnit hμ hunit (Finset.mem_range.mp hk), mul_zero]
  have hrr : polyInner μ r r = 0 := by
    simp only [r, polyInner_sub_left hμ, hpr, hqr, sub_self]
  by_contra hne
  have hr0 : r ≠ 0 := sub_ne_zero.mpr hne
  exact (hpos r hr0 hr_deg).ne' hrr

/-- Orthogonality of `oprlPsi μ n` to every polynomial `Q` of degree strictly less than `n`. -/
theorem oprlPsi_orthog {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite)
    (n : ℕ) {Q : ℝ[X]} (hQ : Q.degree < (n : WithBot ℕ)) :
    polyInner μ (oprlPsi μ n) Q = 0 := by
  rw [eq_sum_range_of_degree_lt hQ, polyInner_sum_right hμ.hasFiniteMoments]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [polyInner_C_mul_right,
    oprlPsi_orthog_X_pow_of_isUnit hμ.hasFiniteMoments (oprlGramMatrix_isUnit hμ hsupp n)
      (Finset.mem_range.mp hk),
    mul_zero]

/-- Uniqueness of the `n`-th monic orthogonal polynomial `oprlPsi μ n` for a unit-interval measure
with infinite support. -/
theorem oprlPsi_unique {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite)
    {n : ℕ} {p : ℝ[X]} (hpm : p.Monic) (hpd : p.degree = (n : WithBot ℕ))
    (hpo : ∀ Q : ℝ[X], Q.degree < (n : WithBot ℕ) → polyInner μ p Q = 0) :
    p = oprlPsi μ n :=
  oprlPsi_unique_of_polyInner_pos hμ.hasFiniteMoments
    (fun _ hq _ ↦ hμ.polyInner_self_pos hsupp hq) hpm hpd
    fun k hk ↦ hpo (X ^ k) (by rw [degree_X_pow]; exact_mod_cast hk)

/-- Finite-support termination remark: if `μ.support` is finite with cardinality `m`, then
`oprlPsi μ m = ∏ r ∈ hfin.toFinset, (X - C r)`, vanishes on `μ.support`, and has zero `L²(μ)` norm.
-/
theorem oprlPsi_eq_prod_support_of_finite {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hfin : μ.support.Finite) :
    oprlPsi μ hfin.toFinset.card = ∏ r ∈ hfin.toFinset, (X - C r) ∧
      (∀ x ∈ μ.support, (oprlPsi μ hfin.toFinset.card).eval x = 0) ∧
      polyInner μ (oprlPsi μ hfin.toFinset.card) (oprlPsi μ hfin.toFinset.card) = 0 := by
  let S : Finset ℝ := hfin.toFinset
  let m : ℕ := S.card
  let P : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hP_mon : P.Monic := monic_prod_X_sub_C id S
  have hP_deg : P.degree = (m : WithBot ℕ) := by
    rw [degree_eq_natDegree hP_mon.ne_zero, natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
    simp [m]
  have hP_zero : ∀ x ∈ μ.support, P.eval x = 0 := fun x hx ↦ by
    have hxS : x ∈ S := hfin.mem_toFinset.mpr hx
    simp [P, eval_prod, Finset.prod_eq_zero hxS]
  have hP_orth : ∀ k < m, polyInner μ P (X ^ k) = 0 := fun k _ ↦ by
    rw [polyInner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    simp [hP_zero x hx]
  have hpos : ∀ q : ℝ[X], q ≠ 0 → q.degree < (m : WithBot ℕ) → 0 < polyInner μ q q :=
    fun _ hq hqd ↦ hμ.polyInner_self_pos_of_support_finite hfin hq hqd
  have hEq : oprlPsi μ m = P :=
    (oprlPsi_unique_of_polyInner_pos hμ.hasFiniteMoments hpos hP_mon hP_deg hP_orth).symm
  refine ⟨hEq, fun x hx ↦ by rw [hEq]; exact hP_zero x hx, ?_⟩
  rw [polyInner_def, hEq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  simp [hP_zero x hx]

/-- The squared `L²(μ)` norm `oprlNormSq μ n = polyInner μ (oprlPsi μ n) (oprlPsi μ n)`. -/
def oprlNormSq (μ : Measure ℝ) (n : ℕ) : ℝ :=
  polyInner μ (oprlPsi μ n) (oprlPsi μ n)

theorem oprlNormSq_def (μ : Measure ℝ) (n : ℕ) :
    oprlNormSq μ n = polyInner μ (oprlPsi μ n) (oprlPsi μ n) := by
  rfl

/-- Under infinite support on `[0, 1]`, `oprlNormSq μ n > 0` for every `n`. -/
theorem oprlNormSq_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ) (hsupp : μ.support.Infinite)
    (n : ℕ) :
    0 < oprlNormSq μ n := by
  rw [oprlNormSq_def]
  exact hμ.polyInner_self_pos hsupp (oprlPsi_ne_zero μ n)

/-- Under infinite support on `[0, 1]`, `oprlNormSq μ n ≠ 0` for every `n`. -/
theorem oprlNormSq_ne_zero {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    oprlNormSq μ n ≠ 0 :=
  (oprlNormSq_pos hμ hsupp n).ne'

/-- At `n = 0`, `oprlNormSq μ 0 = μ.real Set.univ`. -/
theorem oprlNormSq_zero (μ : Measure ℝ) : oprlNormSq μ 0 = μ.real Set.univ := by
  rw [oprlNormSq_def, oprlPsi_zero, polyInner_def]
  simp [integral_const]

/-- Inner product of `oprlPsi μ n` with `X ^ n` equals `oprlNormSq μ n`. -/
theorem polyInner_oprlPsi_X_pow_self {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    polyInner μ (oprlPsi μ n) (X ^ n) = oprlNormSq μ n := by
  have hdiff_deg : (X ^ n - oprlPsi μ n).degree < (n : WithBot ℕ) := by
    rw [oprlPsi_def, sub_sub_cancel]
    exact degree_sum_fin_C_mul_X_pow_lt n _
  have horth := oprlPsi_orthog hμ hsupp n hdiff_deg
  rw [polyInner_sub_right hμ.hasFiniteMoments, sub_eq_zero] at horth
  rw [oprlNormSq_def, horth]

/-! ### Three-term recurrence -/

/-- Diagonal three-term recurrence coefficient `α_n = ⟨X Ψ_n, Ψ_n⟩_μ / ‖Ψ_n‖²_μ`. -/
def oprlRecAlpha (μ : Measure ℝ) (n : ℕ) : ℝ :=
  polyInner μ (X * oprlPsi μ n) (oprlPsi μ n) / oprlNormSq μ n

theorem oprlRecAlpha_def (μ : Measure ℝ) (n : ℕ) :
    oprlRecAlpha μ n = polyInner μ (X * oprlPsi μ n) (oprlPsi μ n) / oprlNormSq μ n := by
  rfl

/-- Off-diagonal three-term recurrence coefficient `β_n = ‖Ψ_n‖²_μ / ‖Ψ_{n-1}‖²_μ` (with `β_0 = 0`).
-/
def oprlRecBeta (μ : Measure ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else oprlNormSq μ n / oprlNormSq μ (n - 1)

theorem oprlRecBeta_def (μ : Measure ℝ) (n : ℕ) :
    oprlRecBeta μ n = if n = 0 then 0 else oprlNormSq μ n / oprlNormSq μ (n - 1) := by
  rfl

@[simp, grind =]
theorem oprlRecBeta_zero (μ : Measure ℝ) : oprlRecBeta μ 0 = 0 := by
  simp [oprlRecBeta_def]

@[simp, grind =]
theorem oprlRecBeta_succ (μ : Measure ℝ) (n : ℕ) :
    oprlRecBeta μ (n + 1) = oprlNormSq μ (n + 1) / oprlNormSq μ n := by
  simp [oprlRecBeta_def]

/-- Positivity of the off-diagonal recurrence coefficients `oprlRecBeta μ (n + 1) > 0`. -/
theorem oprlRecBeta_succ_pos {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < oprlRecBeta μ (n + 1) := by
  rw [oprlRecBeta_succ]
  exact div_pos (oprlNormSq_pos hμ hsupp (n + 1)) (oprlNormSq_pos hμ hsupp n)

/-- **Three-term recurrence** for monic orthogonal polynomials on `ℝ`:
`X * Ψ_n = Ψ_{n + 1} + α_n * Ψ_n + β_n * Ψ_{n - 1}`. -/
theorem X_mul_oprlPsi_eq {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (n : ℕ) :
    X * oprlPsi μ n =
      oprlPsi μ (n + 1) + C (oprlRecAlpha μ n) * oprlPsi μ n +
        C (oprlRecBeta μ n) * oprlPsi μ (n - 1) := by
  let r : ℝ[X] := X * oprlPsi μ n -
    (oprlPsi μ (n + 1) + C (oprlRecAlpha μ n) * oprlPsi μ n +
      C (oprlRecBeta μ n) * oprlPsi μ (n - 1))
  have hXΨ_mon : (X * oprlPsi μ n).Monic := monic_X.mul (oprlPsi_monic μ n)
  have hXΨ_deg : (X * oprlPsi μ n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X, degree_oprlPsi, add_comm]
    norm_cast
  have htop_deg : (X * oprlPsi μ n - oprlPsi μ (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [← hXΨ_deg]
    exact degree_sub_lt_left (hXΨ_deg.trans (degree_oprlPsi μ (n + 1)).symm) hXΨ_mon.ne_zero
      (hXΨ_mon.leadingCoeff.trans (oprlPsi_monic μ (n + 1)).leadingCoeff.symm)
  have hr_deg : r.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    have hr_eq : r = (X * oprlPsi μ n - oprlPsi μ (n + 1)) -
        (C (oprlRecAlpha μ n) * oprlPsi μ n + C (oprlRecBeta μ n) * oprlPsi μ (n - 1)) := by
      dsimp [r]; ring
    rw [hr_eq]
    refine (degree_sub_le _ _).trans_lt (max_lt htop_deg ?_)
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_mul_le _ _).trans_lt ((add_le_of_nonpos_left degree_C_le).trans_lt ?_)
      rw [degree_oprlPsi]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    · refine (degree_mul_le _ _).trans_lt ((add_le_of_nonpos_left degree_C_le).trans_lt ?_)
      rw [degree_oprlPsi]
      exact_mod_cast (by omega : n - 1 < n + 1)
  have hfm := hμ.hasFiniteMoments
  have hinner_n : polyInner μ r (oprlPsi μ n) = 0 := by
    have h1 : polyInner μ (oprlPsi μ (n + 1)) (oprlPsi μ n) = 0 :=
      oprlPsi_orthog hμ hsupp (n + 1) (by rw [degree_oprlPsi]; exact_mod_cast Nat.lt_succ_self n)
    have h2 : polyInner μ (C (oprlRecBeta μ n) * oprlPsi μ (n - 1)) (oprlPsi μ n) = 0 := by
      by_cases hn : n = 0
      · simp [hn]
      · rw [polyInner_C_mul_left, polyInner_comm,
          oprlPsi_orthog hμ hsupp n (by rw [degree_oprlPsi]; exact_mod_cast (by omega : n - 1 < n)),
          mul_zero]
    simp only [r, polyInner_sub_left hfm, polyInner_add_left hfm, h1, h2, zero_add, add_zero,
      polyInner_C_mul_left, oprlRecAlpha_def, ← oprlNormSq_def]
    rw [div_mul_cancel₀ _ (oprlNormSq_ne_zero hμ hsupp n), sub_self]
  have hinner_lt : ∀ k < n, polyInner μ r (X ^ k) = 0 := fun k hk ↦ by
    have hX : polyInner μ (X * oprlPsi μ n) (X ^ k) =
        polyInner μ (oprlPsi μ n) (X ^ (k + 1)) := by
      rw [polyInner_mul_left_comm, pow_succ']
    have hΨn1 : polyInner μ (oprlPsi μ (n + 1)) (X ^ k) = 0 :=
      oprlPsi_orthog hμ hsupp (n + 1) (by rw [degree_X_pow]; exact_mod_cast (by omega : k < n + 1))
    have hΨn : polyInner μ (oprlPsi μ n) (X ^ k) = 0 :=
      oprlPsi_orthog hμ hsupp n (by rw [degree_X_pow]; exact_mod_cast hk)
    simp only [r, polyInner_sub_left hfm, polyInner_add_left hfm, hΨn1, polyInner_C_mul_left,
      hΨn, mul_zero, zero_add]
    by_cases hk_pred : k < n - 1
    · have hX0 : polyInner μ (oprlPsi μ n) (X ^ (k + 1)) = 0 :=
        oprlPsi_orthog hμ hsupp n (by rw [degree_X_pow]; exact_mod_cast (by omega : k + 1 < n))
      have hpred0 : polyInner μ (oprlPsi μ (n - 1)) (X ^ k) = 0 :=
        oprlPsi_orthog hμ hsupp (n - 1) (by rw [degree_X_pow]; exact_mod_cast hk_pred)
      rw [hX, hX0, hpred0, mul_zero, sub_zero]
    · have hn0 : n ≠ 0 := by omega
      have hkeq : k = n - 1 := by omega
      subst hkeq
      have hnk : n - 1 + 1 = n := by omega
      rw [hX, hnk, polyInner_oprlPsi_X_pow_self hμ hsupp n,
        polyInner_oprlPsi_X_pow_self hμ hsupp (n - 1), oprlRecBeta_def, ite_eq_right hn0,
        div_mul_cancel₀ _ (oprlNormSq_ne_zero hμ hsupp (n - 1)), sub_self]
  have hinner_q : ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → polyInner μ r q = 0 := fun q hq ↦ by
    rw [eq_sum_range_of_degree_lt hq, polyInner_sum_right hfm]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [polyInner_C_mul_right, hinner_lt k (Finset.mem_range.mp hk), mul_zero]
  have hinner_r : polyInner μ r r = 0 := by
    have hdiff_deg : (r - C (r.coeff n) * oprlPsi μ n).degree < (n : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      have hrm : n ≤ m := Nat.le_of_not_lt (by simpa using hm)
      rcases eq_or_lt_of_le hrm with rfl | hgt
      · have hlc : (oprlPsi μ n).coeff n = 1 := by
          have := (oprlPsi_monic μ n).coeff_natDegree
          rwa [natDegree_oprlPsi] at this
        rw [hlc, mul_one, sub_self]
      · have hrm0 : r.coeff m = 0 :=
          coeff_eq_zero_of_degree_lt (hr_deg.trans_le (by exact_mod_cast (by omega : n + 1 ≤ m)))
        have hpm0 : (oprlPsi μ n).coeff m = 0 :=
          coeff_eq_zero_of_degree_lt (by rw [degree_oprlPsi]; exact_mod_cast hgt)
        rw [hrm0, hpm0, mul_zero, sub_zero]
    have h0 := hinner_q (r - C (r.coeff n) * oprlPsi μ n) hdiff_deg
    rw [polyInner_sub_right hfm, polyInner_C_mul_right, hinner_n, mul_zero, sub_zero] at h0
    exact h0
  by_contra hne
  have hr0 : r ≠ 0 := sub_ne_zero.mpr hne
  exact (hμ.polyInner_self_pos hsupp hr0).ne' hinner_r

/-! ### Christoffel–Darboux identities -/

private lemma oprl_christoffelDarboux_poly {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) (m : ℕ) (y : ℝ) :
    (X - C y) * ∑ k ∈ Finset.range (m + 1),
        C ((oprlPsi μ k).eval y / oprlNormSq μ k) * oprlPsi μ k =
      C (oprlNormSq μ m)⁻¹ *
        (C ((oprlPsi μ m).eval y) * oprlPsi μ (m + 1) -
          C ((oprlPsi μ (m + 1)).eval y) * oprlPsi μ m) := by
  induction m with
  | zero =>
    have hrec0 := X_mul_oprlPsi_eq hμ hsupp 0
    simp only [Nat.zero_add, oprlPsi_zero, mul_one, oprlRecBeta_zero, map_zero, zero_mul,
      add_zero] at hrec0
    have hev0 := congrArg (eval y) hrec0
    simp only [eval_X, eval_add, eval_C] at hev0
    have hsub : oprlPsi μ 1 - C ((oprlPsi μ 1).eval y) = X - C y := by
      have hpsi1 : oprlPsi μ 1 = X - C (oprlRecAlpha μ 0) :=
        eq_sub_of_add_eq hrec0.symm
      calc
        oprlPsi μ 1 - C ((oprlPsi μ 1).eval y)
            = X - C (oprlRecAlpha μ 0) - C ((oprlPsi μ 1).eval y) := by rw [hpsi1]
        _ = X - (C (oprlRecAlpha μ 0) + C ((oprlPsi μ 1).eval y)) := by ring
        _ = X - C ((oprlPsi μ 1).eval y + oprlRecAlpha μ 0) := by rw [← map_add, add_comm]
        _ = X - C y := by rw [← hev0]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, oprlPsi_zero, eval_one,
      one_div, mul_one, map_one]
    rw [one_mul, ← hsub]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hrec := X_mul_oprlPsi_eq hμ hsupp (k + 1)
    have hrec_eval := congrArg (eval y) hrec
    simp only [eval_mul, eval_X, eval_add, eval_C, Nat.add_sub_cancel] at hrec_eval
    have hterm :
        (X - C y) * (C ((oprlPsi μ (k + 1)).eval y / oprlNormSq μ (k + 1)) * oprlPsi μ (k + 1)) =
          C (oprlNormSq μ (k + 1))⁻¹ *
            (C ((oprlPsi μ (k + 1)).eval y) * (X * oprlPsi μ (k + 1)) -
              C (y * (oprlPsi μ (k + 1)).eval y) * oprlPsi μ (k + 1)) := by
      rw [div_eq_mul_inv, map_mul, map_mul, sub_mul, mul_sub]
      ring
    rw [hterm, hrec, hrec_eval]
    have hβ : oprlRecBeta μ (k + 1) / oprlNormSq μ (k + 1) = (oprlNormSq μ k)⁻¹ := by
      rw [oprlRecBeta_succ]
      field_simp [oprlNormSq_ne_zero hμ hsupp k, oprlNormSq_ne_zero hμ hsupp (k + 1)]
    simp only [Nat.add_sub_cancel, map_add, map_mul]
    have hβC : C (oprlNormSq μ (k + 1))⁻¹ * C (oprlRecBeta μ (k + 1)) = C (oprlNormSq μ k)⁻¹ := by
      rw [← map_mul, mul_comm, ← div_eq_mul_inv, hβ]
    calc
      C (oprlNormSq μ k)⁻¹ *
          (C ((oprlPsi μ k).eval y) * oprlPsi μ (k + 1) -
            C ((oprlPsi μ (k + 1)).eval y) * oprlPsi μ k) +
        C (oprlNormSq μ (k + 1))⁻¹ *
          (C ((oprlPsi μ (k + 1)).eval y) *
              (oprlPsi μ (k + 2) + C (oprlRecAlpha μ (k + 1)) * oprlPsi μ (k + 1) +
                C (oprlRecBeta μ (k + 1)) * oprlPsi μ k) -
            (C ((oprlPsi μ (k + 2)).eval y) +
                C (oprlRecAlpha μ (k + 1)) * C ((oprlPsi μ (k + 1)).eval y) +
                C (oprlRecBeta μ (k + 1)) * C ((oprlPsi μ k).eval y)) *
              oprlPsi μ (k + 1))
          = C (oprlNormSq μ (k + 1))⁻¹ *
              (C ((oprlPsi μ (k + 1)).eval y) * oprlPsi μ (k + 2) -
                C ((oprlPsi μ (k + 2)).eval y) * oprlPsi μ (k + 1)) +
            (C (oprlNormSq μ k)⁻¹ - C (oprlNormSq μ (k + 1))⁻¹ * C (oprlRecBeta μ (k + 1))) *
              (C ((oprlPsi μ k).eval y) * oprlPsi μ (k + 1) -
                C ((oprlPsi μ (k + 1)).eval y) * oprlPsi μ k) := by ring
      _ = C (oprlNormSq μ (k + 1))⁻¹ *
            (C ((oprlPsi μ (k + 1)).eval y) * oprlPsi μ (k + 2) -
              C ((oprlPsi μ (k + 2)).eval y) * oprlPsi μ (k + 1)) := by
          rw [hβC, sub_self, zero_mul, add_zero]

/-- **Christoffel–Darboux identity** for monic OPRL (`n ≥ 1`, `x ≠ y`). -/
theorem oprl_christoffelDarboux {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hxy : x ≠ y) :
    ∑ k ∈ Finset.range n, (oprlPsi μ k).eval x * (oprlPsi μ k).eval y / oprlNormSq μ k =
      ((oprlPsi μ n).eval x * (oprlPsi μ (n - 1)).eval y -
        (oprlPsi μ (n - 1)).eval x * (oprlPsi μ n).eval y) /
        ((x - y) * oprlNormSq μ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hev := congrArg (eval x) (oprl_christoffelDarboux_poly hμ hsupp m y)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_finsetSum] at hev
  have hlhs : ∑ k ∈ Finset.range (m + 1),
      (oprlPsi μ k).eval y / oprlNormSq μ k * (oprlPsi μ k).eval x =
      ∑ k ∈ Finset.range (m + 1),
        (oprlPsi μ k).eval x * (oprlPsi μ k).eval y / oprlNormSq μ k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs] at hev
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnm0 : oprlNormSq μ m ≠ 0 := oprlNormSq_ne_zero hμ hsupp m
  field_simp [hnm0] at hev
  field_simp [hxy0, hnm0]
  linear_combination hev

/-- **Confluent Christoffel–Darboux identity** for monic OPRL (`n ≥ 1`, `x ∈ ℝ`). -/
theorem oprl_christoffelDarboux_confluent {μ : Measure ℝ} (hμ : IsUnitIntervalMeasure μ)
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range n, (oprlPsi μ k).eval x ^ 2 / oprlNormSq μ k =
      ((oprlPsi μ n).derivative.eval x * (oprlPsi μ (n - 1)).eval x -
        (oprlPsi μ n).eval x * (oprlPsi μ (n - 1)).derivative.eval x) /
        oprlNormSq μ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hderiv := congrArg (eval x ∘ derivative) (oprl_christoffelDarboux_poly hμ hsupp m x)
  simp only [Function.comp_apply, derivative_mul, derivative_sub, derivative_X, derivative_C,
    sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero,
    sub_self, zero_mul, add_zero, eval_finsetSum] at hderiv
  have hlhs : ∑ k ∈ Finset.range (m + 1),
      (oprlPsi μ k).eval x / oprlNormSq μ k * (oprlPsi μ k).eval x =
      ∑ k ∈ Finset.range (m + 1), (oprlPsi μ k).eval x ^ 2 / oprlNormSq μ k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs] at hderiv
  have hnm0 : oprlNormSq μ m ≠ 0 := oprlNormSq_ne_zero hμ hsupp m
  field_simp [hnm0] at hderiv
  field_simp [hnm0]
  linear_combination hderiv

end Papers.arxiv_2606_02299
