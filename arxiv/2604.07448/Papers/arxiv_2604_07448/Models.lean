module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Paganelli, Michele Grossi, Andrea
   Giachero, Thomas E. O'Brien, Oriel Kiss, "When is randomization advantageous in quantum
   simulation?", arXiv:2604.07448, https://arxiv.org/abs/2604.07448. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2604_07448.LCU
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Formulas, qDRIFT, Pauli-String Models, and Coefficient Distributions

This module formalizes the supporting Hamiltonian simulation primitives, random Pauli-string
models, and heavy-tailed coefficient distributions from Paganelli, Grossi, Giachero, O'Brien,
and Kiss, *When is randomization advantageous in quantum simulation?* (`arXiv:2604.07448`),
Sections 2.1, 2.2.1, 4 (`eq:RandomHamiltonianExtraction`), 5.2, and Appendix B.

## Main definitions

* `Papers.arxiv_2604_07448.timeEvolution`: exact real-time evolution operator `e^{-i H t}`.
* `Papers.arxiv_2604_07448.trotterFirstOrder` and
  `Papers.arxiv_2604_07448.trotterSecondOrder`: first-order Lie–Trotter (`eq:Trotter1`) and
  second-order Suzuki–Trotter product formulas.
* `Papers.arxiv_2604_07448.qdriftProb`: qDRIFT sampling distribution `p_j = |c_j| / λ`.
* `Papers.arxiv_2604_07448.PauliOp`, `Papers.arxiv_2604_07448.pauliMatrix`,
  `Papers.arxiv_2604_07448.pauliStringMatrix`, `Papers.arxiv_2604_07448.pauliWeight`, and
  `Papers.arxiv_2604_07448.anticommutingCount`: `N`-qubit Pauli strings built from
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2604_07448.logNormalPDF` and `Papers.arxiv_2604_07448.paretoIIPDF`: lognormal
  and Pareto type-II (Lomax) coefficient densities (Section 4 and Appendix B).

## Main results

* `Papers.arxiv_2604_07448.timeEvolution_mem_unitary`,
  `Papers.arxiv_2604_07448.trotterFirstOrder_mem_unitary`,
  `Papers.arxiv_2604_07448.trotterSecondOrder_mem_unitary`,
  `Papers.arxiv_2604_07448.trotterSecondOrder_time_symmetric`, and
  `Papers.arxiv_2604_07448.trotterFirstOrder_pow_eq_timeEvolution_of_commute`: unitarity,
  time-symmetry, and exactness of Trotter formulas for commuting Hamiltonians.
* `Papers.arxiv_2604_07448.sum_qdriftProb_eq_one` and
  `Papers.arxiv_2604_07448.qdrift_generator_unbiased`: normalization and unbiasedness of
  qDRIFT sampling.
* `Papers.arxiv_2604_07448.card_pauliStrings_weight_le`: exact count
  `∑_{j=1}^k C(N, j) 3^j` of non-identity `N`-qubit Pauli strings of weight at most `k`
  (Section 4).
* `Papers.arxiv_2604_07448.pauliStringMatrix_commute_iff_even_anticommuting`: two `N`-qubit
  Pauli strings commute if and only if they have an even number of anticommuting sites
  (Section 5.2).
* `Papers.arxiv_2604_07448.integral_paretoIIPDF_eq_one` and
  `Papers.arxiv_2604_07448.integral_logNormalPDF_eq_one`: unit normalization of the Pareto-II
  and lognormal densities on `(0, ∞)`.
-/

public section

namespace Papers.arxiv_2604_07448

open MeasureTheory Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

/-! ### Exact Time Evolution and Product Formulas (Section 2.1) -/

section ProductFormulas

variable {A : Type*} [CStarAlgebra A]

/-- The exact real-time evolution operator `ℰ(t) = exp(-i t H)` (Section 2). -/
noncomputable def timeEvolution (H : A) (t : ℝ) : A :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

@[simp]
theorem timeEvolution_zero (H : A) : timeEvolution H 0 = 1 := by
  simp [timeEvolution]

private lemma exp_add_of_commute_cstar' {x y : A} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball hxy
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

/-- Group law `ℰ(t + s) = ℰ(t) ℰ(s)`. -/
theorem timeEvolution_add (H : A) (t s : ℝ) :
    timeEvolution H (t + s) = timeEvolution H t * timeEvolution H s := by
  have hcomm : Commute ((-(Complex.I * (t : ℂ))) • H) ((-(Complex.I * (s : ℂ))) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  have hsum :
      (-(Complex.I * ((t + s : ℝ) : ℂ))) • H =
        (-(Complex.I * (t : ℂ))) • H + (-(Complex.I * (s : ℂ))) • H := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [timeEvolution, hsum, exp_add_of_commute_cstar' hcomm, timeEvolution, timeEvolution]

/-- Adjoint identity `(exp(-i t H))⋆ = exp(i t H)` for any self-adjoint `H`. -/
theorem star_timeEvolution {H : A} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (timeEvolution H t) = timeEvolution H (-t) := by
  rw [timeEvolution, timeEvolution, NormedSpace.star_exp, star_smul, hH.star_eq]
  congr 1
  simp

/-- Exact time evolution under a self-adjoint Hamiltonian is unitary. -/
theorem timeEvolution_mem_unitary {H : A} (hH : IsSelfAdjoint H) (t : ℝ) :
    timeEvolution H t ∈ unitary A := by
  refine ⟨?_, ?_⟩
  · rw [star_timeEvolution hH, ← timeEvolution_add, neg_add_cancel, timeEvolution_zero]
  · rw [star_timeEvolution hH, ← timeEvolution_add, add_neg_cancel, timeEvolution_zero]

/-- If `H₁` and `H₂` commute, then `exp(-i t (H₁ + H₂)) = exp(-i t H₁) exp(-i t H₂)`. -/
theorem timeEvolution_add_of_commute {H₁ H₂ : A} (hcomm : Commute H₁ H₂) (t : ℝ) :
    timeEvolution (H₁ + H₂) t = timeEvolution H₁ t * timeEvolution H₂ t := by
  rw [timeEvolution, smul_add, exp_add_of_commute_cstar' ((hcomm.smul_left _).smul_right _),
    timeEvolution, timeEvolution]

/-- Ordered product of a list of elements in `A`. -/
private def orderedProd (l : List A) : A :=
  l.foldl (· * ·) 1

private lemma orderedProd_nil : orderedProd ([] : List A) = 1 := rfl

private lemma orderedProd_cons (a : A) (l : List A) :
    orderedProd (a :: l) = a * orderedProd l := by
  have hfold : ∀ (init : A) (xs : List A), xs.foldl (· * ·) init = init * xs.foldl (· * ·) 1 := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
        simp only [List.foldl_cons, one_mul]
        rw [ih (init * x), ih x, mul_assoc]
  simpa [orderedProd] using hfold a l

private lemma orderedProd_append (l₁ l₂ : List A) :
    orderedProd (l₁ ++ l₂) = orderedProd l₁ * orderedProd l₂ := by
  induction l₁ with
  | nil => simp [orderedProd_nil]
  | cons a l ih => rw [List.cons_append, orderedProd_cons, orderedProd_cons, ih, mul_assoc]

private lemma orderedProd_mem_unitary {l : List A} (hl : ∀ x ∈ l, x ∈ unitary A) :
    orderedProd l ∈ unitary A := by
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons a l ih =>
      rw [orderedProd_cons]
      exact Submonoid.mul_mem _ (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))

private lemma star_orderedProd (l : List A) :
    star (orderedProd l) = orderedProd (l.reverse.map star) := by
  induction l with
  | nil => simp [orderedProd_nil]
  | cons a l ih =>
      rw [orderedProd_cons, star_mul, ih, List.reverse_cons, List.map_append, List.map_singleton,
        orderedProd_append, orderedProd_cons, orderedProd_nil, mul_one]

/-- First-order Lie–Trotter step `S₁(s) = ∏_{j=0}^{L-1} exp(-i c_j H_j s)`
(Section 2.1, `eq:Trotter1`). -/
noncomputable def trotterFirstOrder {L : ℕ} (c : Fin L → ℝ) (H : Fin L → A) (s : ℝ) : A :=
  orderedProd ((List.finRange L).map fun j ↦ timeEvolution (c j • H j) s)

/-- Second-order Suzuki–Trotter step
`S₂(s) = (∏_{j=0}^{L-1} exp(-i c_j H_j s/2)) (∏_{j=L-1}^{0} exp(-i c_j H_j s/2))`
(Section 2.1). -/
noncomputable def trotterSecondOrder {L : ℕ} (c : Fin L → ℝ) (H : Fin L → A) (s : ℝ) : A :=
  trotterFirstOrder c H (s / 2) *
    orderedProd ((List.finRange L).reverse.map fun j ↦ timeEvolution (c j • H j) (s / 2))

/-- First-order Trotter steps are unitary for self-adjoint Hamiltonian terms. -/
theorem trotterFirstOrder_mem_unitary {L : ℕ} (c : Fin L → ℝ) {H : Fin L → A}
    (hH : ∀ j, IsSelfAdjoint (H j)) (s : ℝ) :
    trotterFirstOrder c H s ∈ unitary A := by
  apply orderedProd_mem_unitary
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  have hcj : IsSelfAdjoint (c j • H j) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, (hH j).star_eq]
  exact timeEvolution_mem_unitary hcj s

/-- Second-order Suzuki–Trotter steps are unitary for self-adjoint Hamiltonian terms. -/
theorem trotterSecondOrder_mem_unitary {L : ℕ} (c : Fin L → ℝ) {H : Fin L → A}
    (hH : ∀ j, IsSelfAdjoint (H j)) (s : ℝ) :
    trotterSecondOrder c H s ∈ unitary A := by
  refine Submonoid.mul_mem _ (trotterFirstOrder_mem_unitary c hH (s / 2)) ?_
  apply orderedProd_mem_unitary
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  have hcj : IsSelfAdjoint (c j • H j) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, (hH j).star_eq]
  exact timeEvolution_mem_unitary hcj (s / 2)

/-- Time-reversal symmetry of the second-order Suzuki–Trotter step:
`S₂(-s) = S₂(s)⋆`, and hence `S₂(-s) S₂(s) = 1`. -/
theorem trotterSecondOrder_time_symmetric {L : ℕ} (c : Fin L → ℝ) {H : Fin L → A}
    (hH : ∀ j, IsSelfAdjoint (H j)) (s : ℝ) :
    trotterSecondOrder c H (-s) = star (trotterSecondOrder c H s) := by
  have hstar_elem : ∀ j : Fin L,
      star (timeEvolution (c j • H j) (s / 2)) = timeEvolution (c j • H j) ((-s) / 2) := by
    intro j
    have hcj : IsSelfAdjoint (c j • H j) := by
      rw [IsSelfAdjoint, star_smul, star_trivial, (hH j).star_eq]
    rw [star_timeEvolution hcj, neg_div]
  rw [trotterSecondOrder, trotterSecondOrder, trotterFirstOrder, trotterFirstOrder,
    star_mul, star_orderedProd, star_orderedProd, ← List.map_reverse, ← List.map_reverse,
    List.reverse_reverse, List.map_map, List.map_map]
  simp only [Function.comp_def, hstar_elem]

private lemma orderedProd_timeEvolution_of_commute {L : ℕ} (c : Fin L → ℝ) {H : Fin L → A}
    (hcomm : ∀ i j, Commute (H i) (H j)) (l : List (Fin L)) (s : ℝ) :
    orderedProd (l.map fun j ↦ timeEvolution (c j • H j) s) =
      timeEvolution ((l.map fun j ↦ c j • H j).sum) s := by
  induction l with
  | nil => simp [orderedProd_nil, timeEvolution]
  | cons a l ih =>
      rw [List.map_cons, orderedProd_cons, ih, List.map_cons, List.sum_cons]
      have hcomm_sum : Commute (c a • H a) ((l.map fun j ↦ c j • H j).sum) := by
        clear ih
        induction l with
        | nil => simp
        | cons b l' ihl =>
            rw [List.map_cons, List.sum_cons]
            exact Commute.add_right (((hcomm a b).smul_left _).smul_right _) ihl
      rw [timeEvolution_add_of_commute hcomm_sum]

/-- When all Hamiltonian terms pairwise commute, first-order Trotterization is exact for every
step count `r ≥ 1`: `S₁(t / r)^r = exp(-i H t)`. -/
theorem trotterFirstOrder_pow_eq_timeEvolution_of_commute {L : ℕ} (c : Fin L → ℝ) {H : Fin L → A}
    (hcomm : ∀ i j, Commute (H i) (H j)) (t : ℝ) {r : ℕ} (hr : r ≠ 0) :
    trotterFirstOrder c H (t / r) ^ r = timeEvolution (hamiltonian c H) t := by
  have hlist_sum :
      ((List.finRange L).map fun j ↦ c j • H j).sum = hamiltonian c H := by
    rw [hamiltonian_eq_sum, ← Fin.sum_univ_def]
  have hstep : trotterFirstOrder c H (t / r) = timeEvolution (hamiltonian c H) (t / r) := by
    rw [trotterFirstOrder, orderedProd_timeEvolution_of_commute c hcomm, hlist_sum]
  rw [hstep]
  have hpow : ∀ n : ℕ, timeEvolution (hamiltonian c H) (t / r) ^ n =
      timeEvolution (hamiltonian c H) ((n : ℝ) * (t / r)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih, ← timeEvolution_add]
        congr 1
        push_cast
        ring
  rw [hpow r]
  congr 1
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  field_simp [hr']

/-- When all Hamiltonian terms pairwise commute, second-order Suzuki–Trotterization is exact for
every step count `r ≥ 1`: `S₂(t / r)^r = exp(-i H t)`. -/
theorem trotterSecondOrder_pow_eq_timeEvolution_of_commute {L : ℕ} (c : Fin L → ℝ) {H : Fin L → A}
    (hcomm : ∀ i j, Commute (H i) (H j)) (t : ℝ) {r : ℕ} (hr : r ≠ 0) :
    trotterSecondOrder c H (t / r) ^ r = timeEvolution (hamiltonian c H) t := by
  have hlist_sum :
      ((List.finRange L).map fun j ↦ c j • H j).sum = hamiltonian c H := by
    rw [hamiltonian_eq_sum, ← Fin.sum_univ_def]
  have hrev_sum :
      ((List.finRange L).reverse.map fun j ↦ c j • H j).sum = hamiltonian c H := by
    rw [List.map_reverse, List.sum_reverse, hlist_sum]
  have hstep : trotterSecondOrder c H (t / r) = timeEvolution (hamiltonian c H) (t / r) := by
    rw [trotterSecondOrder, trotterFirstOrder,
      orderedProd_timeEvolution_of_commute c hcomm,
      orderedProd_timeEvolution_of_commute c hcomm,
      hlist_sum, hrev_sum, ← timeEvolution_add]
    congr 1
    ring
  rw [hstep]
  have hpow : ∀ n : ℕ, timeEvolution (hamiltonian c H) (t / r) ^ n =
      timeEvolution (hamiltonian c H) ((n : ℝ) * (t / r)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih, ← timeEvolution_add]
        congr 1
        push_cast
        ring
  rw [hpow r]
  congr 1
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  field_simp [hr']

end ProductFormulas

/-! ### qDRIFT Sampling Distribution (Section 2.2.1) -/

section QDRIFT

variable {ι : Type*} [Fintype ι]

/-- The qDRIFT sampling probability `p_j = |c_j| / λ` (Section 2.2.1). -/
noncomputable def qdriftProb (c : ι → ℝ) (j : ι) : ℝ :=
  |c j| / l1Norm c

lemma qdriftProb_nonneg (c : ι → ℝ) (j : ι) : 0 ≤ qdriftProb c j :=
  div_nonneg (abs_nonneg _) (l1Norm_nonneg c)

/-- The qDRIFT probabilities sum to `1` whenever `λ > 0`. -/
theorem sum_qdriftProb_eq_one {c : ι → ℝ} (hlam : 0 < l1Norm c) :
    ∑ j, qdriftProb c j = 1 := by
  simp only [qdriftProb, ← Finset.sum_div, ← l1Norm_eq_sum]
  exact div_self hlam.ne'

/-- The qDRIFT rescaled single-term generator `(c_j / p_j) H_j` is unbiased:
`∑ j, p_j • ((c_j / p_j) • H_j) = H`. -/
theorem qdrift_generator_unbiased {A : Type*} [AddCommMonoid A] [Module ℝ A]
    {c : ι → ℝ} (hlam : 0 < l1Norm c) (H : ι → A) :
    ∑ j, qdriftProb c j • ((c j / qdriftProb c j) • H j) = hamiltonian c H := by
  rw [hamiltonian_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hcj : c j = 0
  · simp [hcj]
  · have hpne : qdriftProb c j ≠ 0 := div_ne_zero (abs_ne_zero.mpr hcj) hlam.ne'
    rw [smul_smul, mul_div_cancel₀ _ hpne]

/-- Every single qDRIFT evolution step `exp(-i (c_j / p_j) H_j (t / N))` is unitary. -/
theorem qdrift_step_mem_unitary {A : Type*} [CStarAlgebra A]
    (c : ι → ℝ) {H : ι → A} (hH : ∀ j, IsSelfAdjoint (H j)) (j : ι) (t : ℝ) (N : ℕ) :
    timeEvolution ((c j / qdriftProb c j) • H j) (t / N) ∈ unitary A := by
  have hcj : IsSelfAdjoint ((c j / qdriftProb c j) • H j) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, (hH j).star_eq]
  exact timeEvolution_mem_unitary hcj (t / N)

end QDRIFT

/-! ### `N`-Qubit Pauli Strings, Counting Formula, and Commutation Parity (Sections 4 & 5.2) -/

section PauliStrings

/-- Single-qubit Pauli alphabet `{I, X, Y, Z}` (Section 4). -/
inductive PauliOp : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `PauliOp` (`4` elements). -/
instance : Fintype PauliOp where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

/-- Single-qubit Pauli matrix in `M_2(ℂ)`, reusing `Cslib.Quantum.pauliX` and
`Cslib.Quantum.pauliZ` from `CslibFrontier.Foundations.Quantum.Pauli`. -/
noncomputable def pauliMatrix : PauliOp → Matrix Bool Bool ℂ
  | .I => 1
  | .X => Cslib.Quantum.pauliX
  | .Y => (-Complex.I) • (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX)
  | .Z => Cslib.Quantum.pauliZ

/-- Predicate testing whether two single-qubit Paulis anticommute (both non-identity and
distinct). -/
def pauliAnticommutes (a b : PauliOp) : Bool :=
  (a != .I) && (b != .I) && (a != b)

private lemma pauliY_isHermitian : (pauliMatrix .Y).IsHermitian := by
  rw [Matrix.IsHermitian, pauliMatrix, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Cslib.Quantum.pauliX_isHermitian.eq, Cslib.Quantum.pauliZ_isHermitian.eq,
    ← neg_eq_iff_eq_neg.mpr Cslib.Quantum.pauliZ_mul_pauliX, smul_neg]
  simp

private lemma pauliY_mul_self : pauliMatrix .Y * pauliMatrix .Y = 1 := by
  simp only [pauliMatrix, smul_mul_smul_comm]
  have hI : (-Complex.I) * (-Complex.I) = -1 := by simp
  rw [hI, neg_one_smul]
  calc
    -(Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX *
        (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX))
      = -(Cslib.Quantum.pauliZ * (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ) *
          Cslib.Quantum.pauliX) := by simp [Matrix.mul_assoc]
    _ = -(Cslib.Quantum.pauliZ * (-(Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX)) *
          Cslib.Quantum.pauliX) := by
          rw [neg_eq_iff_eq_neg.mpr Cslib.Quantum.pauliZ_mul_pauliX]
    _ = (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliZ) *
          (Cslib.Quantum.pauliX * Cslib.Quantum.pauliX) := by
          simp [Matrix.mul_assoc]
    _ = 1 := by rw [Cslib.Quantum.pauliZ_mul_self, Cslib.Quantum.pauliX_mul_self, Matrix.mul_one]

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (p : PauliOp) : (pauliMatrix p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact Cslib.Quantum.pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact Cslib.Quantum.pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
theorem pauliMatrix_mul_self (p : PauliOp) : pauliMatrix p * pauliMatrix p = 1 := by
  cases p
  · exact Matrix.mul_one 1
  · exact Cslib.Quantum.pauliX_mul_self
  · exact pauliY_mul_self
  · exact Cslib.Quantum.pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup (p : PauliOp) :
    pauliMatrix p ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, (pauliMatrix_isHermitian p).eq,
    pauliMatrix_mul_self p]

/-- Single-qubit Pauli commutation/anticommutation relation:
`σ_a σ_b = (±1) σ_b σ_a`, with sign `-1` iff `pauliAnticommutes a b = true`. -/
theorem pauliMatrix_mul_swap (a b : PauliOp) :
    pauliMatrix a * pauliMatrix b =
      (if pauliAnticommutes a b then (-1 : ℂ) else 1) • (pauliMatrix b * pauliMatrix a) := by
  have hxz : Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ =
      -(Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX) :=
    (neg_eq_iff_eq_neg.mpr Cslib.Quantum.pauliZ_mul_pauliX).symm
  cases a <;> cases b
  · simp [pauliAnticommutes, pauliMatrix]
  · simp [pauliAnticommutes, pauliMatrix]
  · simp [pauliAnticommutes, pauliMatrix]
  · simp [pauliAnticommutes, pauliMatrix]
  · simp [pauliAnticommutes, pauliMatrix]
  · simp [pauliAnticommutes, pauliMatrix]
  · rw [show pauliAnticommutes .X .Y = true from rfl]
    simp only [↓reduceIte, neg_one_smul, pauliMatrix, mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    calc
      Cslib.Quantum.pauliX * (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX)
        = (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ) * Cslib.Quantum.pauliX := by
            rw [Matrix.mul_assoc]
      _ = -(Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX * Cslib.Quantum.pauliX) := by
            rw [hxz, neg_mul]
  · rw [show pauliAnticommutes .X .Z = true from rfl]
    simpa only [↓reduceIte, neg_one_smul, pauliMatrix] using hxz
  · simp [pauliAnticommutes, pauliMatrix]
  · rw [show pauliAnticommutes .Y .X = true from rfl]
    simp only [↓reduceIte, neg_one_smul, pauliMatrix, mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    calc
      Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX * Cslib.Quantum.pauliX
        = -(Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ) * Cslib.Quantum.pauliX := by
            rw [Cslib.Quantum.pauliZ_mul_pauliX]
      _ = -(Cslib.Quantum.pauliX * (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX)) := by
            simp [Matrix.mul_assoc]
  · simp [pauliAnticommutes, pauliMatrix]
  · rw [show pauliAnticommutes .Y .Z = true from rfl]
    simp only [↓reduceIte, neg_one_smul, pauliMatrix, mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    calc
      Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ
        = Cslib.Quantum.pauliZ * (Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ) := by
            rw [Matrix.mul_assoc]
      _ = -(Cslib.Quantum.pauliZ * (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX)) := by
            rw [hxz, mul_neg]
  · simp [pauliAnticommutes, pauliMatrix]
  · rw [show pauliAnticommutes .Z .X = true from rfl]
    simpa only [↓reduceIte, neg_one_smul, pauliMatrix] using Cslib.Quantum.pauliZ_mul_pauliX
  · rw [show pauliAnticommutes .Z .Y = true from rfl]
    simp only [↓reduceIte, neg_one_smul, pauliMatrix, mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1
    calc
      Cslib.Quantum.pauliZ * (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX)
        = (Cslib.Quantum.pauliZ * Cslib.Quantum.pauliZ) * Cslib.Quantum.pauliX := by
            rw [Matrix.mul_assoc]
      _ = Cslib.Quantum.pauliX := by rw [Cslib.Quantum.pauliZ_mul_self, Matrix.one_mul]
      _ = -(-(Cslib.Quantum.pauliX)) := by simp
      _ = -(Cslib.Quantum.pauliZ * (-(Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX))) := by
            simp [← Matrix.mul_assoc, Cslib.Quantum.pauliZ_mul_self]
      _ = -(Cslib.Quantum.pauliZ * Cslib.Quantum.pauliX * Cslib.Quantum.pauliZ) := by
            rw [Matrix.mul_assoc, ← hxz]
  · simp [pauliAnticommutes, pauliMatrix]

/-- An `N`-qubit Pauli string `P(s) = ⨂_{i=0}^{N-1} σ_{s(i)}` acting on `(Fin N → Bool)`
(Section 4, `eq:RandomHamiltonianExtraction`). -/
noncomputable def pauliStringMatrix {N : ℕ} (s : Fin N → PauliOp) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun x y ↦ ∏ i : Fin N, pauliMatrix (s i) (x i) (y i)

@[simp]
lemma pauliStringMatrix_apply {N : ℕ} (s : Fin N → PauliOp) (x y : Fin N → Bool) :
    pauliStringMatrix s x y = ∏ i : Fin N, pauliMatrix (s i) (x i) (y i) := by rfl

/-- Product of two `N`-qubit Pauli strings factors tensorwise across sites. -/
theorem pauliStringMatrix_mul {N : ℕ} (s t : Fin N → PauliOp) (x y : Fin N → Bool) :
    (pauliStringMatrix s * pauliStringMatrix t) x y =
      ∏ i : Fin N, (pauliMatrix (s i) * pauliMatrix (t i)) (x i) (y i) := by
  simp only [Matrix.mul_apply, pauliStringMatrix_apply]
  have hprod :
      ∏ i : Fin N, ∑ z : Bool, pauliMatrix (s i) (x i) z * pauliMatrix (t i) z (y i) =
        ∑ z : Fin N → Bool, ∏ i : Fin N, pauliMatrix (s i) (x i) (z i) *
          pauliMatrix (t i) (z i) (y i) :=
    Fintype.prod_sum fun i z ↦ pauliMatrix (s i) (x i) z * pauliMatrix (t i) z (y i)
  rw [hprod]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Every `N`-qubit Pauli string is Hermitian. -/
theorem pauliStringMatrix_isHermitian {N : ℕ} (s : Fin N → PauliOp) :
    (pauliStringMatrix s).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliStringMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congr_fun (congr_fun (pauliMatrix_isHermitian (s i)).eq (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

/-- Every `N`-qubit Pauli string squares to the identity: `P(s)^2 = I`. -/
theorem pauliStringMatrix_mul_self {N : ℕ} (s : Fin N → PauliOp) :
    pauliStringMatrix s * pauliStringMatrix s = 1 := by
  ext x y
  rw [pauliStringMatrix_mul]
  simp only [pauliMatrix_mul_self, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
    have hex : ∃ i : Fin N, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every `N`-qubit Pauli string is unitary. -/
theorem pauliStringMatrix_mem_unitaryGroup {N : ℕ} (s : Fin N → PauliOp) :
    pauliStringMatrix s ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    (pauliStringMatrix_isHermitian s).eq, pauliStringMatrix_mul_self s]

/-- The Pauli weight (locality) of an `N`-qubit Pauli string: number of non-identity sites
(Section 4). -/
def pauliWeight {N : ℕ} (s : Fin N → PauliOp) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ s i ≠ .I).card

/-- Number of qubit sites on which two `N`-qubit Pauli strings anticommute (Section 5.2). -/
def anticommutingCount {N : ℕ} (s t : Fin N → PauliOp) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ pauliAnticommutes (s i) (t i) = true).card

/-- **Exact Pauli-String Counting Formula** (Section 4, `main.tex:572`):
the number of non-identity `N`-qubit Pauli strings acting non-trivially on at most `k` qubits
equals `∑_{j=1}^k C(N, j) 3^j`. -/
theorem card_pauliStrings_weight_le (N k : ℕ) :
    (Finset.univ.filter fun s : Fin N → PauliOp ↦ 1 ≤ pauliWeight s ∧ pauliWeight s ≤ k).card =
      ∑ j ∈ Finset.Icc 1 k, N.choose j * 3 ^ j := by
  -- Partition by exact Pauli weight `j ∈ [1, k]`.
  rw [Finset.card_eq_sum_card_fiberwise
    (f := pauliWeight) (t := Finset.Icc 1 k)
    (fun s hs ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hs).2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hfib :
      (Finset.univ.filter fun s : Fin N → PauliOp ↦ 1 ≤ pauliWeight s ∧ pauliWeight s ≤ k).filter
        (fun s ↦ pauliWeight s = j) =
      Finset.univ.filter (fun s : Fin N → PauliOp ↦ pauliWeight s = j) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h; exact ⟨⟨h ▸ hj1, h ▸ hjk⟩, h⟩
  rw [hfib]
  -- Partition strings of weight `j` by their support `S ⊆ Fin N` of size `j`.
  let supp : (Fin N → PauliOp) → Finset (Fin N) :=
    fun s ↦ Finset.univ.filter fun i ↦ s i ≠ .I
  have hfib_supp :
      (Finset.univ.filter fun s : Fin N → PauliOp ↦ pauliWeight s = j).card =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
          ((Finset.univ.filter fun s : Fin N → PauliOp ↦ pauliWeight s = j).filter
            (fun s ↦ supp s = S)).card :=
    Finset.card_eq_sum_card_fiberwise (f := supp)
      (s := Finset.univ.filter fun s : Fin N → PauliOp ↦ pauliWeight s = j)
      (t := (Finset.univ : Finset (Fin N)).powersetCard j)
      (fun s hs ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩)
  rw [hfib_supp]
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
      ((Finset.univ.filter fun s : Fin N → PauliOp ↦ pauliWeight s = j).filter
        (fun s ↦ supp s = S)).card = 3 ^ j := by
    intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    let NonId := {p : PauliOp // p ≠ .I}
    have hNonId_card : Fintype.card NonId = 3 := by
      have hset : (Finset.univ : Finset NonId) =
          {⟨.X, by decide⟩, ⟨.Y, by decide⟩, ⟨.Z, by decide⟩} := by
        ext ⟨p, hp⟩
        cases p
        · exact absurd rfl hp
        · simp
        · simp
        · simp
      rw [Fintype.card, hset]
      decide
    let φ : {s : Fin N → PauliOp // supp s = S} ≃ (S → NonId) :=
      { toFun := fun s i ↦ ⟨s.1 i.1, by
          have hi : i.1 ∈ supp s.1 := by rw [s.2]; exact i.2
          exact (Finset.mem_filter.mp hi).2⟩
        invFun := fun f ↦
          ⟨fun i ↦ if hi : i ∈ S then (f ⟨i, hi⟩).1 else .I, by
            ext i
            by_cases hi : i ∈ S
            · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceDIte,
                iff_true]
              exact (f ⟨i, hi⟩).2
            · simp [supp, hi]⟩
        left_inv := fun ⟨s, hs⟩ ↦ by
          apply Subtype.ext
          funext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            have hnot : i ∉ supp s := by rw [hs]; exact hi
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            exact hnot.symm
        right_inv := fun f ↦ by
          funext ⟨i, hi⟩
          simp [hi] }
    have hset_eq :
        ((Finset.univ.filter fun s : Fin N → PauliOp ↦ pauliWeight s = j).filter
          (fun s ↦ supp s = S)) =
        Finset.univ.filter (fun s : Fin N → PauliOp ↦ supp s = S) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h ↦ h.2
      · intro h
        refine ⟨?_, h⟩
        change (supp s).card = j
        rw [h, hScard]
    rw [hset_eq, ← Fintype.card_subtype, Fintype.card_congr φ, Fintype.card_fun, hNonId_card,
      Fintype.card_coe, hScard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Pauli-String Commutation Relation**:
`P(s) P(t) = (-1)^{a(s, t)} P(t) P(s)`, where `a(s, t)` is the number of anticommuting sites. -/
theorem pauliStringMatrix_mul_swap {N : ℕ} (s t : Fin N → PauliOp) :
    pauliStringMatrix s * pauliStringMatrix t =
      ((-1 : ℂ) ^ anticommutingCount s t) • (pauliStringMatrix t * pauliStringMatrix s) := by
  ext x y
  rw [pauliStringMatrix_mul, Matrix.smul_apply, pauliStringMatrix_mul, smul_eq_mul]
  have hsite : ∀ i : Fin N,
      (pauliMatrix (s i) * pauliMatrix (t i)) (x i) (y i) =
        (if pauliAnticommutes (s i) (t i) = true then (-1 : ℂ) else 1) *
          (pauliMatrix (t i) * pauliMatrix (s i)) (x i) (y i) := by
    intro i
    rw [pauliMatrix_mul_swap (s i) (t i), Matrix.smul_apply, smul_eq_mul]
  simp_rw [hsite]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- **Commutation Parity Criterion** (Section 5.2, `main.tex:713`):
two `N`-qubit Pauli strings commute if and only if the number of anticommuting sites is even. -/
theorem pauliStringMatrix_commute_iff_even_anticommuting {N : ℕ} (s t : Fin N → PauliOp) :
    Commute (pauliStringMatrix s) (pauliStringMatrix t) ↔ Even (anticommutingCount s t) := by
  rw [Commute, SemiconjBy, pauliStringMatrix_mul_swap s t]
  have hne : pauliStringMatrix t * pauliStringMatrix s ≠ 0 := by
    intro hzero
    have hu : pauliStringMatrix t * pauliStringMatrix s ∈
        Matrix.unitaryGroup (Fin N → Bool) ℂ :=
      Submonoid.mul_mem _ (pauliStringMatrix_mem_unitaryGroup t)
        (pauliStringMatrix_mem_unitaryGroup s)
    have h1 := (Matrix.mem_unitaryGroup_iff'.mp hu)
    rw [hzero, mul_zero] at h1
    have h01 := congr_fun (congr_fun h1 (fun _ ↦ false)) (fun _ ↦ false)
    simp at h01
  constructor
  · intro h
    have hsub : (((-1 : ℂ) ^ anticommutingCount s t) - 1) •
        (pauliStringMatrix t * pauliStringMatrix s) = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hm
    · have hpow : (-1 : ℂ) ^ anticommutingCount s t = 1 := sub_eq_zero.mp hc
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at hpow
      norm_num at hpow
    · exact absurd hm hne
  · intro heven
    rw [heven.neg_one_pow, one_smul]

end PauliStrings

/-! ### Heavy-Tailed Coefficient Distributions (Section 4 & Appendix B) -/

section CoefficientDistributions

/-- The Pareto type-II (Lomax) probability density function
`Pareto-II(x; a) = a (1 + x)^{-(a + 1)}` on `[0, ∞)` (Section 4 and Appendix B). -/
noncomputable def paretoIIPDF (a x : ℝ) : ℝ :=
  if 0 ≤ x then a * (1 + x) ^ (-(a + 1)) else 0

/-- The lognormal probability density function
`LogNormal(x; μ, σ) = (x σ √(2π))⁻¹ exp(-((ln x - μ)^2 / (2 σ^2)))` on `(0, ∞)`
(Section 4 and Appendix B). -/
noncomputable def logNormalPDF (μ σ x : ℝ) : ℝ :=
  if 0 < x then
    (1 / (x * σ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-((Real.log x - μ) ^ 2 / (2 * σ ^ 2)))
  else 0

lemma paretoIIPDF_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ paretoIIPDF a x := by
  unfold paretoIIPDF
  split_ifs with hx
  · exact mul_nonneg ha.le (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

lemma logNormalPDF_nonneg (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 ≤ logNormalPDF μ σ x := by
  unfold logNormalPDF
  split_ifs with hx
  · positivity
  · exact le_rfl

/-- Normalization of the Pareto type-II (Lomax) density: for every `a > 0`,
`∫ x ∈ (0, ∞), Pareto-II(x; a) dx = 1`. -/
theorem integral_paretoIIPDF_eq_one {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), paretoIIPDF a x = 1 := by
  have heq : Set.EqOn (paretoIIPDF a) (fun x : ℝ ↦ a * (1 + x) ^ (-(a + 1))) (Set.Ioi 0) := by
    intro x hx
    simp only [paretoIIPDF, le_of_lt (Set.mem_Ioi.mp hx), ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  let F : ℝ → ℝ := fun x ↦ -((1 + x) ^ (-a))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (a * (1 + x) ^ (-(a + 1))) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := h1.rpow_const (p := -a) (Or.inl hpos.ne')
    have h3 := h2.neg
    convert h3 using 1
    ring_nf
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ a * (1 + x) ^ (-(a + 1)) := by
    intro x hx
    exact mul_nonneg ha.le (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _)
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (-a)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop ha).comp h1
    simpa [F] using h2.neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint]
  simp [F]

/-- Normalization of the lognormal density: for every `μ ∈ ℝ` and `σ > 0`,
`∫ x ∈ (0, ∞), LogNormal(x; μ, σ) dx = 1`. -/
theorem integral_logNormalPDF_eq_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Set.Ioi (0 : ℝ), logNormalPDF μ σ x = 1 := by
  rw [← integral_comp_exp]
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congr_arg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  have hgauss :
      (fun u : ℝ ↦ Real.exp u • logNormalPDF μ σ (Real.exp u)) =
        ProbabilityTheory.gaussianPDFReal μ v := by
    funext u
    rw [ProbabilityTheory.gaussianPDFReal_def, logNormalPDF]
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    simp only [Real.exp_pos, ↓reduceIte, Real.log_exp, smul_eq_mul, hv_coe]
    have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = σ * Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
    rw [hsqrt]
    have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcoeff :
        Real.exp u * (1 / (Real.exp u * σ * Real.sqrt (2 * Real.pi))) =
          (σ * Real.sqrt (2 * Real.pi))⁻¹ := by
      field_simp [hexp_ne, hσ.ne', hsqrt_ne]
    have hexp_arg : -((u - μ) ^ 2 / (2 * σ ^ 2)) = -(u - μ) ^ 2 / (2 * σ ^ 2) := by ring
    rw [← mul_assoc, hcoeff, hexp_arg]
  rw [hgauss]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv

end CoefficientDistributions

end Papers.arxiv_2604_07448
