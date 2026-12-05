module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Pan, Ruisong Zhou, Haijun Zou,
   Tianyou Li, Zaiwen Wen, "Learning to Solve the Quadratic Assignment Problem with Warm-Started
   MCMC Finetuning", arXiv:2604.20109 (v1), https://arxiv.org/abs/2604.20109. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.QuadraticAssignment
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Perm

/-!
# QAP Formulations, Simplex Equivalence, 2-Swap Local Search, Pushforward, and EBM Core

Foundational results under standard Lean axioms for Koopmans–Beckmann QAPs (`qapFrobeniusCost`,
`IsBinaryDoublyStochastic`, `sInf_qapFrobeniusCost_eq_minKoopmansBeckmann`), simplex relaxation
(`simplexExpectedCost`, `pmfExpectedCost`, `minFunCost`, `thm_eq_minVal`, `thm_eq_minimizer_iff`),
2-swap local search (`twoSwapAction`, `twoSwapDelta`, `localSearchStep`, `localImproveMap`),
pushforward distributions (`pushforwardProbDist`, `pmfExpectedCost_map`), EBM primitives
(`ebmScore`, `ebmPartition`, `ebmProb`, `ebmPMF`, `ebmExpectation`), and `Fin 3` witnesses.
-/

public section

namespace Papers.arxiv_2604_20109

open Finset
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Matrix and permutation QAP formulations -/

section Formulations

variable {ι : Type*} [Fintype ι]

/-- Frobenius inner product QAP objective $\langle F, X D X^{\mathsf{T}} \rangle$. -/
noncomputable def qapFrobeniusCost (F D X : Matrix ι ι ℝ) : ℝ :=
  ⟪F, X * D * Xᵀ⟫_ℝ

/-- Function-level definition of `qapFrobeniusCost`. -/
theorem qapFrobeniusCost_def (F D : Matrix ι ι ℝ) :
    qapFrobeniusCost F D = fun X ↦ ⟪F, X * D * Xᵀ⟫_ℝ := by rfl

/-- Explicit entrywise double-sum formula for `qapFrobeniusCost`. -/
@[simp, grind =]
theorem qapFrobeniusCost_apply (F D X : Matrix ι ι ℝ) :
    qapFrobeniusCost F D X = ∑ i, ∑ j, F i j * (X * D * Xᵀ) i j := by
  exact Matrix.frobenius_real_inner_eq_sum_mul F (X * D * Xᵀ)

/-- Trace formula $\mathrm{tr}(F^{\mathsf{T}} (X D X^{\mathsf{T}}))$ for `qapFrobeniusCost`. -/
theorem qapFrobeniusCost_eq_trace (F D X : Matrix ι ι ℝ) :
    qapFrobeniusCost F D X = (Fᵀ * (X * D * Xᵀ)).trace := by
  rw [qapFrobeniusCost_def]; exact Matrix.frobenius_inner_eq_trace_conjTranspose_mul _ _

/-- Evaluating `qapFrobeniusCost` at `π.permMatrix ℝ` recovers `koopmansBeckmannCost`. -/
theorem qapFrobeniusCost_permMatrix [DecidableEq ι] (F D : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    qapFrobeniusCost F D (π.permMatrix ℝ) = QuadraticAssignment.koopmansBeckmannCost F D π := by
  rw [qapFrobeniusCost_apply, QuadraticAssignment.koopmansBeckmannCost_eq_sum_permMatrix_conj]

/-- Binary doubly stochastic matrix predicate: `{0, 1}` entries and unit row/column sums. -/
def IsBinaryDoublyStochastic (X : Matrix ι ι ℝ) : Prop :=
  (∀ i j, X i j = 0 ∨ X i j = 1) ∧ X *ᵥ 1 = 1 ∧ Xᵀ *ᵥ 1 = 1

/-- Definitional equality for `IsBinaryDoublyStochastic`. -/
theorem isBinaryDoublyStochastic_def (X : Matrix ι ι ℝ) :
    IsBinaryDoublyStochastic X = ((∀ i j, X i j = 0 ∨ X i j = 1) ∧ X *ᵥ 1 = 1 ∧ Xᵀ *ᵥ 1 = 1) := by
  rfl

/-- Characterization of `IsBinaryDoublyStochastic`. -/
@[simp, grind =]
theorem isBinaryDoublyStochastic_iff (X : Matrix ι ι ℝ) :
    IsBinaryDoublyStochastic X ↔ (∀ i j, X i j = 0 ∨ X i j = 1) ∧ X *ᵥ 1 = 1 ∧ Xᵀ *ᵥ 1 = 1 :=
  Iff.rfl

private lemma binary_sum_one_unique {v : ι → ℝ}
    (hbin : ∀ j, v j = 0 ∨ v j = 1) (hsum : ∑ j, v j = 1) :
    ∃ j, v j = 1 ∧ ∀ k, k ≠ j → v k = 0 := by
  classical
  have hnonneg : ∀ j, 0 ≤ v j := fun j ↦ by rcases hbin j with h0 | h1 <;> linarith
  have hex : ∃ j, v j ≠ 0 := by
    by_contra! hzero; have : ∑ j, v j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j; linarith
  obtain ⟨j, hjne⟩ := hex
  refine ⟨j, (hbin j).resolve_left hjne, fun k hkj ↦ ?_⟩
  have hle : v j + v k ≤ ∑ m, v m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    exact add_le_add_right (Finset.single_le_sum (fun m _ ↦ hnonneg m)
      (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)) (v j)
  exact le_antisymm (by linarith [(hbin j).resolve_left hjne]) (hnonneg k)

/-- A real matrix is binary doubly stochastic if and only if it is a permutation matrix. -/
theorem isBinaryDoublyStochastic_iff_isPermutationMatrix [DecidableEq ι] (X : Matrix ι ι ℝ) :
    IsBinaryDoublyStochastic X ↔ Matrix.IsPermutationMatrix X := by
  rw [isBinaryDoublyStochastic_iff, Matrix.isPermutationMatrix_iff_unique_one]
  constructor
  · rintro ⟨hbin, hrow, hcol⟩
    refine ⟨fun i ↦ binary_sum_one_unique (hbin i) ?_,
      fun j ↦ binary_sum_one_unique (fun i ↦ hbin i j) ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using congrFun hrow i
    · simpa [Matrix.mulVec, dotProduct] using congrFun hcol j
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun i j ↦ ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · obtain ⟨j₀, hj₀1, hj₀0⟩ := hrow i
      rcases eq_or_ne j j₀ with rfl | hne
      · exact Or.inr hj₀1
      · exact Or.inl (hj₀0 j hne)
    · obtain ⟨j₀, hj₀1, hj₀0⟩ := hrow i
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀1,
        Finset.sum_eq_zero fun k hk ↦ hj₀0 k (Finset.mem_erase.mp hk).1, add_zero]
    · obtain ⟨i₀, hi₀1, hi₀0⟩ := hcol j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.one_apply, mul_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀1,
        Finset.sum_eq_zero fun k hk ↦ hi₀0 k (Finset.mem_erase.mp hk).1, add_zero]

/-- A real matrix is binary doubly stochastic iff it equals `π.permMatrix ℝ` for some `π`. -/
theorem isBinaryDoublyStochastic_iff_exists_permMatrix [DecidableEq ι] (X : Matrix ι ι ℝ) :
    IsBinaryDoublyStochastic X ↔ ∃ π : Equiv.Perm ι, X = π.permMatrix ℝ :=
  (isBinaryDoublyStochastic_iff_isPermutationMatrix X).trans (Matrix.isPermutationMatrix_def X)

/-- A real matrix is binary doubly stochastic iff its entries lie in `{0, 1}` and it belongs
to Mathlib's `doublyStochastic ℝ ι`. -/
theorem isBinaryDoublyStochastic_iff_mem_doublyStochastic [DecidableEq ι] (X : Matrix ι ι ℝ) :
    IsBinaryDoublyStochastic X ↔
      (∀ i j, X i j = 0 ∨ X i j = 1) ∧ X ∈ doublyStochastic ℝ ι := by
  rw [isBinaryDoublyStochastic_iff, mem_doublyStochastic]
  have hcol : (Xᵀ *ᵥ 1 = 1) ↔ 1 ᵥ* X = 1 := by simp [Matrix.mulVec_transpose]
  refine ⟨fun ⟨hbin, hrow, hcol'⟩ ↦
      ⟨hbin, fun i j ↦ by rcases hbin i j with h0 | h1 <;> linarith, hrow, hcol.mp hcol'⟩,
    fun ⟨hbin, _, hrow, hcol'⟩ ↦ ⟨hbin, hrow, hcol.mpr hcol'⟩⟩

/-- Any binary doubly stochastic matrix belongs to Mathlib's `doublyStochastic ℝ ι`. -/
theorem IsBinaryDoublyStochastic.mem_doublyStochastic [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : IsBinaryDoublyStochastic X) : X ∈ doublyStochastic ℝ ι :=
  ((isBinaryDoublyStochastic_iff_mem_doublyStochastic X).mp hX).2

/-- The infimum of `qapFrobeniusCost` over binary doubly stochastic matrices equals the minimum
Koopmans–Beckmann cost over permutations. -/
theorem sInf_qapFrobeniusCost_eq_minKoopmansBeckmann (F D : Matrix ι ι ℝ) :
    sInf {v | ∃ X, IsBinaryDoublyStochastic X ∧ v = qapFrobeniusCost F D X} =
      sInf (Set.range (QuadraticAssignment.koopmansBeckmannCost F D)) := by
  classical
  have hset : {v | ∃ X, IsBinaryDoublyStochastic X ∧ v = qapFrobeniusCost F D X} =
      Set.range (QuadraticAssignment.koopmansBeckmannCost F D) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range]; constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨π, rfl⟩ := (isBinaryDoublyStochastic_iff_exists_permMatrix X).mp hX
      exact ⟨π, (qapFrobeniusCost_permMatrix F D π).symm⟩
    · rintro ⟨π, rfl⟩
      exact ⟨π.permMatrix ℝ, (isBinaryDoublyStochastic_iff_exists_permMatrix _).mpr ⟨π, rfl⟩,
        (qapFrobeniusCost_permMatrix F D π).symm⟩
  rw [hset]

end Formulations

/-! ### Probabilistic modeling and simplex equivalence -/

section ProbabilisticFormulation

/-- Expected value of `f` under a probability distribution `p` on the simplex. -/
def simplexExpectedCost {α : Type*} [Fintype α] (f : α → ℝ)
    (p : {p : α → ℝ // ProbabilityTheory.IsProbDist p}) : ℝ :=
  ∑ x, f x * p.1 x

/-- Function-level definition of `simplexExpectedCost`. -/
theorem simplexExpectedCost_def {α : Type*} [Fintype α] (f : α → ℝ) :
    simplexExpectedCost f = fun p ↦ ∑ x, f x * p.1 x := by rfl

/-- Evaluation formula for `simplexExpectedCost`. -/
@[simp, grind =]
theorem simplexExpectedCost_apply {α : Type*} [Fintype α] (f : α → ℝ)
    (p : {p : α → ℝ // ProbabilityTheory.IsProbDist p}) :
    simplexExpectedCost f p = ∑ x, f x * p.1 x := by rfl

/-- Expected value of `f` under a probability mass function `p : PMF α`. -/
noncomputable def pmfExpectedCost {α : Type*} [Fintype α] (f : α → ℝ) (p : PMF α) : ℝ :=
  ∑ x, f x * p.toProbDist x

/-- Function-level definition of `pmfExpectedCost`. -/
theorem pmfExpectedCost_def {α : Type*} [Fintype α] (f : α → ℝ) :
    pmfExpectedCost f = fun p ↦ ∑ x, f x * p.toProbDist x := by rfl

/-- Evaluation formula for `pmfExpectedCost`. -/
@[simp, grind =]
theorem pmfExpectedCost_apply {α : Type*} [Fintype α] (f : α → ℝ) (p : PMF α) :
    pmfExpectedCost f p = ∑ x, f x * p.toProbDist x := by rfl

/-- Compatibility between `pmfExpectedCost` and `simplexExpectedCost`. -/
theorem pmfExpectedCost_eq_simplexExpectedCost {α : Type*} [Fintype α]
    (f : α → ℝ) (p : PMF α) :
    pmfExpectedCost f p =
      simplexExpectedCost f ((ProbabilityTheory.probDistEquivPMF α).symm p) := by
  rw [pmfExpectedCost_apply, simplexExpectedCost_apply,
    ProbabilityTheory.probDistEquivPMF_symm_apply]

/-- Infimum $\inf_{x \in \alpha} f(x)$ of a real-valued function `f : α → ℝ`. -/
noncomputable def minFunCost {α : Type*} (f : α → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Function-level definition of `minFunCost`. -/
theorem minFunCost_def {α : Type*} :
    minFunCost (α := α) = fun f ↦ sInf (Set.range f) := by rfl

/-- Evaluation formula for `minFunCost`. -/
@[simp, grind =]
theorem minFunCost_apply {α : Type*} (f : α → ℝ) :
    minFunCost f = sInf (Set.range f) := by rfl

/-- Every value of `f` on a finite type is at least `minFunCost f`. -/
theorem minFunCost_le {α : Type*} [Finite α] (f : α → ℝ) (x : α) :
    minFunCost f ≤ f x :=
  csInf_le (Set.finite_range f).bddBelow ⟨x, rfl⟩

/-- Attainment of `minFunCost f` at some point of a nonempty finite type `α`. -/
theorem exists_eq_minFunCost {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ x : α, f x = minFunCost f := by
  simpa [minFunCost_apply, eq_comm] using
    (Set.finite_range f).isCompact.sInf_mem (Set.range_nonempty f)

/-- The minimum Koopmans–Beckmann cost agrees with `QuadraticAssignment.minQuadAssignmentCost`. -/
theorem minFunCost_koopmansBeckmann {ι : Type*} [Fintype ι] (F D : Matrix ι ι ℝ) :
    minFunCost (QuadraticAssignment.koopmansBeckmannCost F D) =
      QuadraticAssignment.minQuadAssignmentCost (fun i k j l ↦ F i k * D j l) := by
  classical
  exact QuadraticAssignment.sInf_range_koopmansBeckmannCost_eq_minQuadAssignmentCost F D

private lemma minFunCost_le_simplexExpectedCost {α : Type*} [Fintype α]
    (f : α → ℝ) (p : {p : α → ℝ // ProbabilityTheory.IsProbDist p}) :
    minFunCost f ≤ simplexExpectedCost f p := by
  calc minFunCost f = minFunCost f * ∑ x, p.1 x := by rw [p.2.sum_eq_one, mul_one]
    _ = ∑ x, minFunCost f * p.1 x := Finset.mul_sum _ _ _
    _ ≤ ∑ x, f x * p.1 x :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (minFunCost_le f x) (p.2.nonneg x)
    _ = simplexExpectedCost f p := by rw [simplexExpectedCost_apply]

/-- The infimum of expected cost over the probability simplex equals the deterministic minimum. -/
theorem thm_eq_minVal {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    sInf (Set.range (simplexExpectedCost f)) = minFunCost f := by
  classical
  have hle : ∀ p, minFunCost f ≤ simplexExpectedCost f p := minFunCost_le_simplexExpectedCost f
  have hne : (Set.range (simplexExpectedCost f)).Nonempty :=
    ⟨_, ⟨⟨fun x ↦ if x = Classical.arbitrary α then 1 else 0,
      ProbabilityTheory.isProbDist_ite_eq _⟩, rfl⟩⟩
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨p, hp⟩ ↦ hp ▸ hle p)
  obtain ⟨x₀, hx₀⟩ := exists_eq_minFunCost f
  have hp₀ : simplexExpectedCost f
      ⟨fun x ↦ if x = x₀ then 1 else 0, ProbabilityTheory.isProbDist_ite_eq x₀⟩ =
      minFunCost f := by simp [hx₀]
  rw [← hp₀]; exact csInf_le ⟨minFunCost f, fun _ ⟨p, hp⟩ ↦ hp ▸ hle p⟩ ⟨_, rfl⟩

/-- Specialization of `thm_eq_minVal` to the Koopmans–Beckmann QAP objective. -/
theorem qap_prob_min_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (F D : Matrix ι ι ℝ) :
    sInf (Set.range (simplexExpectedCost (QuadraticAssignment.koopmansBeckmannCost F D))) =
      minFunCost (QuadraticAssignment.koopmansBeckmannCost F D) :=
  thm_eq_minVal _

/-- The infimum of expected cost over `PMF α` equals the deterministic minimum. -/
theorem pmfExpectedCost_sInf_eq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    sInf (Set.range (pmfExpectedCost f)) = minFunCost f := by
  have hrange :
      Set.range (pmfExpectedCost f) = Set.range (simplexExpectedCost f) := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(ProbabilityTheory.probDistEquivPMF α).symm p,
        (pmfExpectedCost_eq_simplexExpectedCost f p).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨ProbabilityTheory.probDistEquivPMF α p, ?_⟩
      rw [pmfExpectedCost_eq_simplexExpectedCost, Equiv.symm_apply_apply]
  rw [hrange, thm_eq_minVal]

/-- A simplex distribution minimizes expected cost iff positive-weight points minimize `f`. -/
theorem thm_eq_minimizer_iff {α : Type*} [Fintype α] (f : α → ℝ)
    (p : {p : α → ℝ // ProbabilityTheory.IsProbDist p}) :
    simplexExpectedCost f p = minFunCost f ↔ ∀ x, 0 < p.1 x → f x = minFunCost f := by
  have hdiff : simplexExpectedCost f p - minFunCost f = ∑ x, (f x - minFunCost f) * p.1 x := by
    have hsum : minFunCost f = ∑ x, minFunCost f * p.1 x := by
      rw [← Finset.mul_sum, p.2.sum_eq_one, mul_one]
    conv_lhs => rw [simplexExpectedCost_apply, hsum]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hnonneg : ∀ x ∈ Finset.univ, 0 ≤ (f x - minFunCost f) * p.1 x := fun x _ ↦
    mul_nonneg (sub_nonneg.mpr (minFunCost_le f x)) (p.2.nonneg x)
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]
  refine ⟨fun h x hx ↦ (h x).resolve_right hx.ne', fun h x ↦ ?_⟩
  rcases eq_or_lt_of_le (p.2.nonneg x) with h0 | hpos
  · exact Or.inr h0.symm
  · exact Or.inl (h x hpos)

/-- Characterization of optimal `PMF`s as those supported on minimizers of `f`. -/
theorem pmfExpectedCost_eq_min_iff {α : Type*} [Fintype α] (f : α → ℝ) (p : PMF α) :
    pmfExpectedCost f p = minFunCost f ↔ ∀ x ∈ p.support, f x = minFunCost f := by
  rw [pmfExpectedCost_eq_simplexExpectedCost, thm_eq_minimizer_iff]
  simp only [ProbabilityTheory.probDistEquivPMF_symm_apply, PMF.toProbDist_apply,
    PMF.mem_support_iff]
  refine forall_congr' fun x ↦ ?_
  rw [ENNReal.toReal_pos_iff, pos_iff_ne_zero, lt_top_iff_ne_top, and_iff_left (p.apply_ne_top x)]

/-- A distribution over permutations minimizes expected QAP cost iff positive-weight
permutations are QAP-optimal. -/
theorem qap_prob_minimizer_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (F D : Matrix ι ι ℝ)
    (p : {p : Equiv.Perm ι → ℝ // ProbabilityTheory.IsProbDist p}) :
    simplexExpectedCost (QuadraticAssignment.koopmansBeckmannCost F D) p =
        minFunCost (QuadraticAssignment.koopmansBeckmannCost F D) ↔
      ∀ π, 0 < p.1 π →
        QuadraticAssignment.IsQuadAssignmentMin (fun i k j l ↦ F i k * D j l) π := by
  rw [thm_eq_minimizer_iff]
  simp only [QuadraticAssignment.isQuadAssignmentMin_iff_cost_eq_min,
    ← QuadraticAssignment.koopmansBeckmannCost_eq_quadAssignmentCost, minFunCost_koopmansBeckmann]

end ProbabilisticFormulation

/-! ### 2-swap neighborhood and local improvement map -/

section TwoSwap

variable {ι : Type*} [DecidableEq ι]

/-- A 2-swap action exchanging the assignments at positions `r` and `s` in `π`. -/
def twoSwapAction (π : Equiv.Perm ι) (r s : ι) : Equiv.Perm ι := π * Equiv.swap r s

/-- Definitional equality for `twoSwapAction`. -/
theorem twoSwapAction_def (π : Equiv.Perm ι) (r : ι) :
    twoSwapAction π r = fun s ↦ π * Equiv.swap r s := by rfl

/-- Pointwise evaluation of `twoSwapAction`. -/
theorem twoSwapAction_apply (π : Equiv.Perm ι) (r s i : ι) :
    twoSwapAction π r s i = π (Equiv.swap r s i) := by rfl

/-- Evaluating `twoSwapAction π r s` at `r` yields `π s`. -/
@[simp, grind =]
theorem twoSwapAction_apply_left (π : Equiv.Perm ι) (r s : ι) :
    twoSwapAction π r s r = π s := by simp [twoSwapAction_apply]

/-- Evaluating `twoSwapAction π r s` at `s` yields `π r`. -/
@[simp, grind =]
theorem twoSwapAction_apply_right (π : Equiv.Perm ι) (r s : ι) :
    twoSwapAction π r s s = π r := by simp [twoSwapAction_apply]

/-- Outside `{r, s}`, `twoSwapAction π r s` agrees with `π`. -/
theorem twoSwapAction_apply_of_ne (π : Equiv.Perm ι) {r s i : ι} (hir : i ≠ r) (his : i ≠ s) :
    twoSwapAction π r s i = π i := by
  simp [twoSwapAction_apply, Equiv.swap_apply_of_ne_of_ne hir his]

/-- Symmetry of `twoSwapAction` in `r` and `s`. -/
theorem twoSwapAction_comm (π : Equiv.Perm ι) (r s : ι) :
    twoSwapAction π r s = twoSwapAction π s r := by simp [twoSwapAction_def, Equiv.swap_comm]

/-- Applying the same 2-swap twice restores `π`. -/
@[simp]
theorem twoSwapAction_involutive (π : Equiv.Perm ι) (r s : ι) :
    twoSwapAction (twoSwapAction π r s) r s = π := by simp [twoSwapAction_def, mul_assoc]

/-- Swapping a position with itself leaves `π` unchanged. -/
@[simp]
theorem twoSwapAction_self (π : Equiv.Perm ι) (r : ι) :
    twoSwapAction π r r = π := by ext i; simp [twoSwapAction_apply]

variable [Fintype ι]

/-- Incremental $O(n)$ cost difference formula for applying 2-swap `(r, s)` to `π`. -/
def twoSwapDelta (F D : Matrix ι ι ℝ) (π : Equiv.Perm ι) (r s : ι) : ℝ :=
  (F r r - F s s) * (D (π s) (π s) - D (π r) (π r)) +
    (F r s - F s r) * (D (π s) (π r) - D (π r) (π s)) +
    ∑ k ∈ (Finset.univ.erase r).erase s, (F r k - F s k) * (D (π s) (π k) - D (π r) (π k)) +
    ∑ k ∈ (Finset.univ.erase r).erase s, (F k r - F k s) * (D (π k) (π s) - D (π k) (π r))

/-- Function-level definition of `twoSwapDelta`. -/
theorem twoSwapDelta_def (F D : Matrix ι ι ℝ) (π : Equiv.Perm ι) (r : ι) :
    twoSwapDelta F D π r = fun s ↦
      (F r r - F s s) * (D (π s) (π s) - D (π r) (π r)) +
        (F r s - F s r) * (D (π s) (π r) - D (π r) (π s)) +
        ∑ k ∈ (Finset.univ.erase r).erase s,
          (F r k - F s k) * (D (π s) (π k) - D (π r) (π k)) +
        ∑ k ∈ (Finset.univ.erase r).erase s,
          (F k r - F k s) * (D (π k) (π s) - D (π k) (π r)) := by rfl

/-- Evaluation formula for `twoSwapDelta`. -/
@[simp, grind =]
theorem twoSwapDelta_apply (F D : Matrix ι ι ℝ) (π : Equiv.Perm ι) (r s : ι) :
    twoSwapDelta F D π r s =
      (F r r - F s s) * (D (π s) (π s) - D (π r) (π r)) +
        (F r s - F s r) * (D (π s) (π r) - D (π r) (π s)) +
        ∑ k ∈ (Finset.univ.erase r).erase s,
          (F r k - F s k) * (D (π s) (π k) - D (π r) (π k)) +
        ∑ k ∈ (Finset.univ.erase r).erase s,
          (F k r - F k s) * (D (π k) (π s) - D (π k) (π r)) := by rfl

private lemma double_sum_split_two {r s : ι} (hrs : r ≠ s) (g : ι → ι → ℝ) :
    (∑ i : ι, ∑ j : ι, g i j) =
      (g r r + g r s + g s r + g s s) + (∑ k ∈ (Finset.univ.erase r).erase s, (g r k + g s k)) +
        (∑ k ∈ (Finset.univ.erase r).erase s, (g k r + g k s)) +
        ∑ k ∈ (Finset.univ.erase r).erase s, ∑ l ∈ (Finset.univ.erase r).erase s, g k l := by
  let S := (Finset.univ.erase r).erase s
  have hsplit : ∀ h : ι → ℝ, ∑ i : ι, h i = h r + h s + ∑ k ∈ S, h k := fun h ↦ by
    have hs : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
    rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) h hs, add_assoc]
  rw [hsplit (fun i ↦ ∑ j : ι, g i j), hsplit (g r), hsplit (g s)]
  have hS : (∑ k ∈ S, ∑ j : ι, g k j) =
      (∑ k ∈ S, g k r) + (∑ k ∈ S, g k s) + ∑ k ∈ S, ∑ l ∈ S, g k l := by
    simp_rw [fun k ↦ hsplit (g k), Finset.sum_add_distrib]
  rw [hS]; simp_rw [Finset.sum_add_distrib]; ring

/-- For `r ≠ s`, the change in Koopmans–Beckmann cost under `twoSwapAction π r s` equals
`twoSwapDelta F D π r s`. -/
theorem koopmansBeckmannCost_twoSwap_sub (F D : Matrix ι ι ℝ) (π : Equiv.Perm ι)
    {r s : ι} (hrs : r ≠ s) :
    QuadraticAssignment.koopmansBeckmannCost F D (twoSwapAction π r s) -
      QuadraticAssignment.koopmansBeckmannCost F D π = twoSwapDelta F D π r s := by
  let π' := twoSwapAction π r s
  let S := (Finset.univ.erase r).erase s
  have hπ'r : π' r = π s := twoSwapAction_apply_left π r s
  have hπ's : π' s = π r := twoSwapAction_apply_right π r s
  have hπ'S : ∀ k ∈ S, π' k = π k := fun k hk ↦ twoSwapAction_apply_of_ne π
    (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  have htail : (∑ k ∈ S, ∑ l ∈ S, F k l * D (π' k) (π' l)) =
      ∑ k ∈ S, ∑ l ∈ S, F k l * D (π k) (π l) := Finset.sum_congr rfl fun k hk ↦
    Finset.sum_congr rfl fun l hl ↦ by rw [hπ'S k hk, hπ'S l hl]
  rw [QuadraticAssignment.koopmansBeckmannCost_eq_sum,
    QuadraticAssignment.koopmansBeckmannCost_eq_sum,
    double_sum_split_two hrs (fun i j ↦ F i j * D (π' i) (π' j)),
    double_sum_split_two hrs (fun i j ↦ F i j * D (π i) (π j)),
    twoSwapDelta_apply, hπ'r, hπ's, htail]
  have hrow : (∑ k ∈ S, (F r k * D (π s) (π' k) + F s k * D (π r) (π' k))) -
        ∑ k ∈ S, (F r k * D (π r) (π k) + F s k * D (π s) (π k)) =
      ∑ k ∈ S, (F r k - F s k) * (D (π s) (π k) - D (π r) (π k)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hπ'S k hk]; ring
  have hcol : (∑ k ∈ S, (F k r * D (π' k) (π s) + F k s * D (π' k) (π r))) -
        ∑ k ∈ S, (F k r * D (π k) (π r) + F k s * D (π k) (π s)) =
      ∑ k ∈ S, (F k r - F k s) * (D (π k) (π s) - D (π k) (π r)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hπ'S k hk]; ring
  linarith [hrow, hcol]

private lemma foldl_best_mem (F D : Matrix ι ι ℝ) (π : Equiv.Perm ι)
    (a : ι × ι) (rest : List (ι × ι)) :
    (by
      classical
      exact rest.foldl (fun acc c ↦
        if twoSwapDelta F D π c.1 c.2 < twoSwapDelta F D π acc.1 acc.2 then c else acc) a) ∈
      a :: rest := by
  classical
  induction rest generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp (ih _) with h1 | h1
    · rw [h1]; split_ifs
      · exact List.mem_cons_of_mem a List.mem_cons_self
      · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem hd h1)

/-- One iteration of greedy 2-swap local search over candidate pairs `cands`, filtering out
diagonal pairs and applying the best strictly improving 2-swap if one exists. -/
noncomputable def localSearchStep (F D : Matrix ι ι ℝ)
    (cands : List (ι × ι)) (π : Equiv.Perm ι) : Equiv.Perm ι := by
  classical
  exact match cands.filter (fun p ↦ decide (p.1 ≠ p.2)) with
    | [] => π
    | a :: rest =>
      let best := rest.foldl (fun acc c ↦
        if twoSwapDelta F D π c.1 c.2 < twoSwapDelta F D π acc.1 acc.2 then c else acc) a
      if twoSwapDelta F D π best.1 best.2 < 0 then twoSwapAction π best.1 best.2 else π

/-- Function-level definition of `localSearchStep`. -/
theorem localSearchStep_def (F D : Matrix ι ι ℝ) (cands : List (ι × ι)) :
    localSearchStep F D cands = fun π ↦ by
      classical
      exact match cands.filter (fun p ↦ decide (p.1 ≠ p.2)) with
        | [] => π
        | a :: rest =>
          let best := rest.foldl (fun acc c ↦
            if twoSwapDelta F D π c.1 c.2 < twoSwapDelta F D π acc.1 acc.2 then c else acc) a
          if twoSwapDelta F D π best.1 best.2 < 0 then twoSwapAction π best.1 best.2
          else π := by rfl

/-- Evaluation formula for `localSearchStep`. -/
@[simp, grind =]
theorem localSearchStep_apply (F D : Matrix ι ι ℝ) (cands : List (ι × ι))
    (π : Equiv.Perm ι) :
    localSearchStep F D cands π = by
      classical
      exact match cands.filter (fun p ↦ decide (p.1 ≠ p.2)) with
        | [] => π
        | a :: rest =>
          let best := rest.foldl (fun acc c ↦
            if twoSwapDelta F D π c.1 c.2 < twoSwapDelta F D π acc.1 acc.2 then c else acc) a
          if twoSwapDelta F D π best.1 best.2 < 0 then twoSwapAction π best.1 best.2
          else π := by rfl

/-- A single `localSearchStep` never increases the Koopmans–Beckmann QAP cost. -/
theorem koopmansBeckmannCost_localSearchStep_le (F D : Matrix ι ι ℝ)
    (cands : List (ι × ι)) (π : Equiv.Perm ι) :
    QuadraticAssignment.koopmansBeckmannCost F D (localSearchStep F D cands π) ≤
      QuadraticAssignment.koopmansBeckmannCost F D π := by
  classical
  rw [localSearchStep_apply]
  cases hfilt : cands.filter (fun p ↦ decide (p.1 ≠ p.2)) with
  | nil => exact le_rfl
  | cons a rest =>
    dsimp only; split_ifs with hneg
    · have hmem := foldl_best_mem F D π a rest
      rw [← hfilt] at hmem
      have hne := of_decide_eq_true (List.mem_filter.mp hmem).2
      linarith [koopmansBeckmannCost_twoSwap_sub F D π hne]
    · exact le_rfl

/-- Iterated local improvement map applying `T_ls` steps of `localSearchStep` along `sched`. -/
noncomputable def localImproveMap (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι))
    (T_ls : ℕ) (π : Equiv.Perm ι) : Equiv.Perm ι :=
  Nat.rec π (fun t cur ↦ localSearchStep F D (sched t) cur) T_ls

/-- Function-level definition of `localImproveMap`. -/
theorem localImproveMap_def (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι)) (T_ls : ℕ) :
    localImproveMap F D sched T_ls = fun π ↦
      Nat.rec π (fun t cur ↦ localSearchStep F D (sched t) cur) T_ls := by rfl

/-- Evaluation formula for `localImproveMap`. -/
theorem localImproveMap_apply (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι)) (T_ls : ℕ)
    (π : Equiv.Perm ι) :
    localImproveMap F D sched T_ls π =
      Nat.rec π (fun t cur ↦ localSearchStep F D (sched t) cur) T_ls := by rfl

/-- Zero iterations of `localImproveMap` act as the identity. -/
@[simp, grind =]
theorem localImproveMap_zero (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι))
    (π : Equiv.Perm ι) : localImproveMap F D sched 0 π = π := by rfl

/-- Unfolding `localImproveMap` at `T_ls + 1`. -/
@[simp, grind =]
theorem localImproveMap_succ (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι)) (T_ls : ℕ)
    (π : Equiv.Perm ι) :
    localImproveMap F D sched (T_ls + 1) π =
      localSearchStep F D (sched T_ls) (localImproveMap F D sched T_ls π) := by rfl

/-- Applying `localImproveMap` never increases the Koopmans–Beckmann QAP cost. -/
theorem koopmansBeckmannCost_localImproveMap_le (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι))
    (T_ls : ℕ) (π : Equiv.Perm ι) :
    QuadraticAssignment.koopmansBeckmannCost F D (localImproveMap F D sched T_ls π) ≤
      QuadraticAssignment.koopmansBeckmannCost F D π := by
  induction T_ls with
  | zero => exact le_rfl
  | succ t ih =>
    rw [localImproveMap_succ]
    exact (koopmansBeckmannCost_localSearchStep_le F D (sched t) _).trans ih

end TwoSwap

/-! ### Pushforward distributions and change-of-variables -/

section Pushforward

variable {α β : Type*} [Fintype α]

/-- Pushforward of `p : α → ℝ` along `T : α → β`, summing weights over preimages `T⁻¹(y)`. -/
def pushforwardProbDist [DecidableEq β] (T : α → β) (p : α → ℝ) (y : β) : ℝ :=
  ∑ x with T x = y, p x

/-- Function-level definition of `pushforwardProbDist`. -/
theorem pushforwardProbDist_def [DecidableEq β] (T : α → β) (p : α → ℝ) :
    pushforwardProbDist T p = fun y ↦ ∑ x with T x = y, p x := by rfl

/-- Evaluation formula for `pushforwardProbDist`. -/
@[simp, grind =]
theorem pushforwardProbDist_apply [DecidableEq β] (T : α → β) (p : α → ℝ) (y : β) :
    pushforwardProbDist T p y = ∑ x with T x = y, p x := by rfl

/-- The pushforward of a probability distribution is a probability distribution. -/
theorem isProbDist_pushforwardProbDist [Fintype β] [DecidableEq β] (T : α → β) {p : α → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ProbabilityTheory.IsProbDist (pushforwardProbDist T p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ hp.nonneg x, ?_⟩
  simpa [pushforwardProbDist_apply] using
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) p).trans hp.sum_eq_one

/-- Converting the pushforward distribution to a `PMF` agrees with `PMF.map`. -/
theorem pushforwardProbDist_toPMF [Fintype β] [DecidableEq β] (T : α → β) {p : α → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    (isProbDist_pushforwardProbDist T hp).toPMF = hp.toPMF.map T := by
  ext y
  rw [ProbabilityTheory.IsProbDist.toPMF_apply, pushforwardProbDist_apply,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp.nonneg x, PMF.map_apply, tsum_fintype]
  simp_rw [ProbabilityTheory.IsProbDist.toPMF_apply]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]

/-- Change-of-variables identity for `simplexExpectedCost` under `pushforwardProbDist`. -/
theorem simplexExpectedCost_pushforwardProbDist [Fintype β] [DecidableEq β] (T : α → β)
    (f : β → ℝ) (p : {p : α → ℝ // ProbabilityTheory.IsProbDist p}) :
    simplexExpectedCost f ⟨pushforwardProbDist T p.1, isProbDist_pushforwardProbDist T p.2⟩ =
      simplexExpectedCost (f ∘ T) p := by
  rw [simplexExpectedCost_apply, simplexExpectedCost_apply]
  have h1 : (∑ y : β, f y * pushforwardProbDist T p.1 y) =
      ∑ y : β, ∑ x with T x = y, f (T x) * p.1 x := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pushforwardProbDist_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ f (T x) * p.1 x)

/-- Change-of-variables identity for `pmfExpectedCost` under `PMF.map`. -/
theorem pmfExpectedCost_map [Fintype β] (T : α → β) (f : β → ℝ) (p : PMF α) :
    pmfExpectedCost f (p.map T) = pmfExpectedCost (f ∘ T) p := by
  classical
  have hmap : (isProbDist_pushforwardProbDist T p.isProbDist_toProbDist).toPMF = p.map T := by
    rw [pushforwardProbDist_toPMF T p.isProbDist_toProbDist, p.toPMF_toProbDist]
  have hcv := simplexExpectedCost_pushforwardProbDist T f ⟨p.toProbDist, p.isProbDist_toProbDist⟩
  rw [← hmap, pmfExpectedCost_apply, ProbabilityTheory.IsProbDist.toProbDist_toPMF]
  simpa [simplexExpectedCost_apply, pmfExpectedCost_apply] using hcv

/-- Pushing forward along `localImproveMap` does not increase expected Koopmans–Beckmann cost. -/
theorem pmfExpectedCost_map_localImproveMap_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F D : Matrix ι ι ℝ) (sched : ℕ → List (ι × ι)) (T_ls : ℕ) (p : PMF (Equiv.Perm ι)) :
    pmfExpectedCost (QuadraticAssignment.koopmansBeckmannCost F D)
        (p.map (localImproveMap F D sched T_ls)) ≤
      pmfExpectedCost (QuadraticAssignment.koopmansBeckmannCost F D) p := by
  rw [pmfExpectedCost_map, pmfExpectedCost_apply, pmfExpectedCost_apply]
  exact Finset.sum_le_sum fun π _ ↦
    mul_le_mul_of_nonneg_right (koopmansBeckmannCost_localImproveMap_le F D sched T_ls π)
      (p.toProbDist_nonneg π)

end Pushforward

/-! ### Shared EBM definitions -/

section EBM

variable {ι : Type*} [Fintype ι]

/-- Additive permutation score $\sum_i \varphi_{i, \pi(i)}$ induced by score matrix `φ`. -/
def ebmScore (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ℝ := ∑ i : ι, φ i (π i)

/-- Function-level definition of `ebmScore`. -/
theorem ebmScore_def (φ : Matrix ι ι ℝ) : ebmScore φ = fun π ↦ ∑ i : ι, φ i (π i) := by rfl

/-- Evaluation formula for `ebmScore`. -/
@[simp, grind =]
theorem ebmScore_apply (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmScore φ π = ∑ i : ι, φ i (π i) := by rfl

variable [DecidableEq ι]

/-- Partition function $\sum_\pi \exp(\mathrm{ebmScore}(\varphi, \pi))$ of the EBM. -/
noncomputable def ebmPartition (φ : Matrix ι ι ℝ) : ℝ :=
  ∑ π : Equiv.Perm ι, Real.exp (ebmScore φ π)

/-- Function-level definition of `ebmPartition`. -/
theorem ebmPartition_def :
    ebmPartition (ι := ι) = fun φ ↦ ∑ π : Equiv.Perm ι, Real.exp (ebmScore φ π) := by rfl

/-- Evaluation formula for `ebmPartition`. -/
@[simp, grind =]
theorem ebmPartition_apply (φ : Matrix ι ι ℝ) :
    ebmPartition φ = ∑ π : Equiv.Perm ι, Real.exp (ebmScore φ π) := by rfl

/-- The EBM partition function is strictly positive. -/
theorem ebmPartition_pos (φ : Matrix ι ι ℝ) : 0 < ebmPartition φ := by
  rw [ebmPartition_apply]
  exact Finset.sum_pos (fun π _ ↦ Real.exp_pos (ebmScore φ π)) Finset.univ_nonempty

/-- The EBM partition function is nonzero. -/
theorem ebmPartition_ne_zero (φ : Matrix ι ι ℝ) : ebmPartition φ ≠ 0 := (ebmPartition_pos φ).ne'

/-- Normalized EBM probability assigned to permutation `π`. -/
noncomputable def ebmProb (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ℝ :=
  Real.exp (ebmScore φ π) / ebmPartition φ

/-- Function-level definition of `ebmProb`. -/
theorem ebmProb_def (φ : Matrix ι ι ℝ) :
    ebmProb φ = fun π ↦ Real.exp (ebmScore φ π) / ebmPartition φ := by rfl

/-- Evaluation formula for `ebmProb`. -/
@[simp, grind =]
theorem ebmProb_apply (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmProb φ π = Real.exp (ebmScore φ π) / ebmPartition φ := by rfl

/-- Every EBM permutation probability is strictly positive. -/
theorem ebmProb_pos (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : 0 < ebmProb φ π := by
  rw [ebmProb_apply]; exact div_pos (Real.exp_pos _) (ebmPartition_pos φ)

/-- Every EBM permutation probability is nonzero. -/
theorem ebmProb_ne_zero (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) : ebmProb φ π ≠ 0 :=
  (ebmProb_pos φ π).ne'

/-- The normalized EBM weights form a probability distribution on `Equiv.Perm ι`. -/
theorem isProbDist_ebmProb (φ : Matrix ι ι ℝ) : ProbabilityTheory.IsProbDist (ebmProb φ) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun π ↦ (ebmProb_pos φ π).le, ?_⟩
  simp_rw [ebmProb_apply, ← Finset.sum_div, ← ebmPartition_apply]
  exact div_self (ebmPartition_ne_zero φ)

/-- The EBM distribution packaged as a `PMF (Equiv.Perm ι)`. -/
noncomputable def ebmPMF (φ : Matrix ι ι ℝ) : PMF (Equiv.Perm ι) := (isProbDist_ebmProb φ).toPMF

/-- Function-level definition of `ebmPMF`. -/
theorem ebmPMF_def : ebmPMF (ι := ι) = fun φ ↦ (isProbDist_ebmProb φ).toPMF := by rfl

/-- Evaluation formula for `ebmPMF`. -/
@[simp, grind =]
theorem ebmPMF_apply (φ : Matrix ι ι ℝ) (π : Equiv.Perm ι) :
    ebmPMF φ π = ENNReal.ofReal (ebmProb φ π) := by rfl

/-- Converting `ebmPMF φ` back to a real-valued probability distribution recovers `ebmProb φ`. -/
theorem ebmPMF_toProbDist (φ : Matrix ι ι ℝ) : (ebmPMF φ).toProbDist = ebmProb φ := by
  exact (isProbDist_ebmProb φ).toProbDist_toPMF

/-- Expectation of `g : Equiv.Perm ι → ℝ` under the EBM `ebmProb φ`. -/
noncomputable def ebmExpectation (φ : Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) : ℝ :=
  ∑ π : Equiv.Perm ι, g π * ebmProb φ π

/-- Function-level definition of `ebmExpectation`. -/
theorem ebmExpectation_def (φ : Matrix ι ι ℝ) :
    ebmExpectation φ = fun g ↦ ∑ π : Equiv.Perm ι, g π * ebmProb φ π := by rfl

/-- Evaluation formula for `ebmExpectation`. -/
@[simp, grind =]
theorem ebmExpectation_apply (φ : Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) :
    ebmExpectation φ g = ∑ π : Equiv.Perm ι, g π * ebmProb φ π := by rfl

/-- Compatibility between `ebmExpectation` and `pmfExpectedCost` via `ebmPMF`. -/
theorem ebmExpectation_eq_pmfExpectedCost (φ : Matrix ι ι ℝ) (g : Equiv.Perm ι → ℝ) :
    ebmExpectation φ g = pmfExpectedCost g (ebmPMF φ) := by
  rw [ebmExpectation_apply, pmfExpectedCost_apply, ebmPMF_toProbDist]

/-- Discrete measurable space structure (`⊤`) on `Equiv.Perm ι`, scoped to this paper. -/
scoped instance instMeasurableSpaceEquivPerm (ι : Type*) :
    MeasurableSpace (Equiv.Perm ι) := ⊤

/-- Discrete measurable space instance for `Equiv.Perm ι` under `instMeasurableSpaceEquivPerm`. -/
scoped instance instDiscreteMeasurableSpaceEquivPerm (ι : Type*) :
    DiscreteMeasurableSpace (Equiv.Perm ι) := ⟨fun _ ↦ trivial⟩

end EBM

/-! ### Non-vacuity and concrete Fin 3 sanity checks -/

section Witnesses

/-- Non-identity `Fin 3` permutation matrix witness for `IsBinaryDoublyStochastic`. -/
theorem isBinaryDoublyStochastic_fin_three_swap :
    IsBinaryDoublyStochastic ((Equiv.swap (0 : Fin 3) 1).permMatrix ℝ) ∧
      (Equiv.swap (0 : Fin 3) 1).permMatrix ℝ ≠ 1 := by
  refine ⟨(isBinaryDoublyStochastic_iff_exists_permMatrix _).mpr ⟨Equiv.swap 0 1, rfl⟩, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h00

/-- Concrete `Fin 3` check verifying `twoSwapDelta`, `koopmansBeckmannCost_twoSwap_sub`, and
`localSearchStep` on asymmetric `3 × 3` matrices. -/
theorem twoSwapDelta_fin_three_witness :
    let F : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 0], ![0, 3, 1], ![4, 0, 2]]
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 2], ![3, 4, 0], ![1, 0, 2]]
    twoSwapDelta F D 1 0 1 < 0 ∧
      QuadraticAssignment.koopmansBeckmannCost F D (twoSwapAction 1 0 1) -
        QuadraticAssignment.koopmansBeckmannCost F D 1 = twoSwapDelta F D 1 0 1 ∧
      localSearchStep F D [((0 : Fin 3), (0 : Fin 3)), ((0 : Fin 3), (1 : Fin 3))] 1 =
        Equiv.swap (0 : Fin 3) 1 := by
  intro F D
  have hdelta : twoSwapDelta F D 1 0 1 = -6 := by
    rw [twoSwapDelta_apply]
    have hS : ((Finset.univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
    rw [hS, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [F, D]
  refine ⟨by linarith, koopmansBeckmannCost_twoSwap_sub F D 1 (by decide), ?_⟩
  classical
  rw [localSearchStep_apply]
  have hfilt : ([((0 : Fin 3), (0 : Fin 3)), ((0 : Fin 3), (1 : Fin 3))]).filter
      (fun p ↦ decide (p.1 ≠ p.2)) = [((0 : Fin 3), (1 : Fin 3))] := by decide
  rw [hfilt]; dsimp only [List.foldl_nil]; simp only [hdelta]; norm_num [twoSwapAction_def]

end Witnesses

end Papers.arxiv_2604_20109
