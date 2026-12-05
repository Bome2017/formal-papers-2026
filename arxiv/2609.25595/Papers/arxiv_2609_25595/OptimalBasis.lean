module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roy Hermann,
"Reflection of optimal supports for k-wise independent bits",
arXiv:2609.25595 (v1), https://arxiv.org/abs/2609.25595v1.
Original paper copyright (c) 2026 Roy Hermann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_2609_25595.ExtremalProblem
public import Papers.arxiv_2609_25595.PairedBases

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Bernstein Representation, Finite Weight-Root Set, and Feasible Paired Bases

This module formalizes the polynomial structure of basic weights and the existence of optimal
paired bases for the $k$-wise independent Bernoulli all-ones extremal problem on $\{0, \dots, n\}$:

1. **Degree-$n$ Bernstein polynomial representation of basic weights**: for any finite support
   $I \subseteq \mathbb{N}$ and node $s \in I$, `basicWeightPoly` expresses the
   basic weight $w_s^I(p)$ as the degree-$n$ Bernstein polynomial
   $\sum_{x=0}^n L_s^I(x) \binom{n}{x} X^x (1 - X)^{n - x}$ over `ℝ`. Whenever $I \subseteq
   \{0, \dots, n\}$ and $s \in I$, iterated differentiation at $1$ shows that this polynomial is
   nonzero because its $s$-th Bernstein coefficient is $L_s^I(s) = 1$.
2. **Finiteness of interior root parameters and local sign invariance**:
   `weightRootSet` collects all interior parameters $p \in (0, 1)$ at which some
   paired basis has a vanishing basic weight. Because there are finitely many paired bases and each
   basic weight polynomial is nonzero, `weightRootSet` is finite, and outside it
   all paired-basis weights have locally constant nonzero signs on open intervals around $p$.
3. **Existence of feasible even-$k$ paired bases**: for even $k$ with $2 \le k < n$ and every
   $p \in (0, 1)$, compactness of the count-distribution polytope, standard-form linear programming
   strong duality, real-root parity between positive evaluations of the dual falling-binomial
   polynomial, and recursive paired covering construct a paired basis $I = J \cup \{n\}$ with
   nonnegative basic weights attaining $M(n, k, p)$ (and strictly positive basic weights whenever
   $p \notin \mathrm{weightRootSet}(n, k)$).

## Main declarations

* `Papers.arxiv_2609_25595.basicWeightPoly`, `Papers.arxiv_2609_25595.eval_basicWeightPoly`,
  `Papers.arxiv_2609_25595.basicWeightPoly_ne_zero`
* `Papers.arxiv_2609_25595.weightRootSet`, `Papers.arxiv_2609_25595.mem_weightRootSet_iff`,
  `Papers.arxiv_2609_25595.finite_weightRootSet`,
  `Papers.arxiv_2609_25595.basicWeight_ne_zero_of_notMem_weightRootSet`,
  `Papers.arxiv_2609_25595.basicWeight_pos_of_notMem_weightRootSet`,
  `Papers.arxiv_2609_25595.eventually_basicWeight_same_sign_of_notMem_weightRootSet`,
  `Papers.arxiv_2609_25595.exists_Ioo_isFeasibleAt_of_notMem_weightRootSet`
* `Papers.arxiv_2609_25595.exists_feasible_pairedBasis_eq_maxAllOnesProb`,
  `Papers.arxiv_2609_25595.exists_feasible_pairedBasis`,
  `Papers.arxiv_2609_25595.exists_pos_pairedBasis_of_notMem_weightRootSet`

## Source correspondence

* `reflection-note.tex`, Section 3 (lines 126–128):
  * Bernstein polynomial representation of $w_s^I(p)$ via `\label{eq:expectation}` and
    non-vanishing from $L_s^I(s) = 1$: `Papers.arxiv_2609_25595.basicWeightPoly`,
    `eval_basicWeightPoly`, `basicWeightPoly_ne_zero`.
  * Finiteness of the root set in $(0, 1)$ and local sign constancy outside it:
    `Papers.arxiv_2609_25595.weightRootSet`, `Papers.arxiv_2609_25595.finite_weightRootSet`,
    `Papers.arxiv_2609_25595.eventually_basicWeight_same_sign_of_notMem_weightRootSet`,
    `Papers.arxiv_2609_25595.exists_Ioo_isFeasibleAt_of_notMem_weightRootSet`.
* `reflection-note.tex`, Section 3 (line 130):
  * Attainment of the finite moment linear program `\label{eq:moments}`, existence of a feasible
    paired basis `\label{eq:basis}` at every $p \in (0, 1)$, and strict positivity of its weights
    outside the finite root set:
    `Papers.arxiv_2609_25595.exists_feasible_pairedBasis_eq_maxAllOnesProb`,
    `Papers.arxiv_2609_25595.exists_feasible_pairedBasis`,
    `Papers.arxiv_2609_25595.exists_pos_pairedBasis_of_notMem_weightRootSet`.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2609_25595

/-! ### Bernstein polynomial representation and finite weight-root set -/

/-- The Bernstein polynomial in `ℝ[X]` representing the basic weight $w_s^I(p)$ as a function of
the Bernoulli parameter $p$:
$\sum_{x=0}^n L_s^I(x) \binom{n}{x} X^x (1 - X)^{n - x}$. -/
noncomputable def basicWeightPoly (n : ℕ) (I : Finset ℕ) (s : ℕ) : ℝ[X] :=
  ∑ x ∈ Finset.range (n + 1),
    Polynomial.C ((Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ)) *
      bernsteinPolynomial ℝ n x

/-- Definitional expansion of `Papers.arxiv_2609_25595.basicWeightPoly`. -/
theorem basicWeightPoly_def (n : ℕ) (I : Finset ℕ) (s : ℕ) :
    basicWeightPoly n I s =
      ∑ x ∈ Finset.range (n + 1),
        Polynomial.C ((Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ)) *
          bernsteinPolynomial ℝ n x := by
  rfl

/-- Evaluating `Papers.arxiv_2609_25595.basicWeightPoly n I s` at any `p : ℝ` recovers
`Papers.arxiv_2609_25595.basicWeight n I p s` whenever `s ∈ I`. -/
@[simp]
theorem eval_basicWeightPoly {n : ℕ} {I : Finset ℕ} {s : ℕ} (hs : s ∈ I) (p : ℝ) :
    (basicWeightPoly n I s).eval p = basicWeight n I p s := by
  rw [basicWeightPoly_def, basicWeight_eq_sum_binom_lagrange hs, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast]
  ring

private lemma iterate_derivative_sum_C_mul (d : ℕ) {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ[X]) :
    Polynomial.derivative^[d] (∑ i ∈ S, Polynomial.C (c i) * f i) =
      ∑ i ∈ S, Polynomial.C (c i) * Polynomial.derivative^[d] (f i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    simp_rw [← Polynomial.smul_eq_C_mul, map_sum, map_smul]
    rfl

/-- Whenever `I ⊆ {0, …, n}` and `s ∈ I`, the Bernstein weight polynomial
`Papers.arxiv_2609_25595.basicWeightPoly n I s` is nonzero because its coefficient at `x = s` is
$L_s^I(s) = 1 \neq 0$ and the degree-$n$ Bernstein polynomials are linearly independent. -/
theorem basicWeightPoly_ne_zero {n : ℕ} {I : Finset ℕ} {s : ℕ}
    (hsub : ∀ t ∈ I, t ≤ n) (hs : s ∈ I) :
    basicWeightPoly n I s ≠ 0 := by
  classical
  intro hzero
  let c : ℕ → ℝ := fun x ↦ (Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ)
  have hcs : c s = 1 := Lagrange.eval_basis_self Nat.cast_injective.injOn hs
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun x ↦ c x ≠ 0)
  have hs_mem : s ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub s hs)), by rw [hcs]; exact one_ne_zero⟩
  let m : ℕ := S.max' ⟨s, hs_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨s, hs_mem⟩
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have heval : (Polynomial.derivative^[n - m] (basicWeightPoly n I s)).eval 1 = 0 := by
    rw [hzero, Polynomial.iterate_derivative_zero, Polynomial.eval_zero]
  rw [basicWeightPoly_def, iterate_derivative_sum_C_mul, Polynomial.eval_finsetSum] at heval
  rw [Finset.sum_eq_single m] at heval
  · rw [Polynomial.eval_mul, Polynomial.eval_C] at heval
    exact mul_ne_zero hcm (bernsteinPolynomial.iterate_derivative_at_1_ne_zero ℝ n m hm_le) heval
  · intro x hx hxm
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · rw [bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt ℝ n (by omega), mul_zero]
    · have hcx : c x = 0 := by
        by_contra hne
        exact not_le_of_gt hgt (Finset.le_max' S x (Finset.mem_filter.mpr ⟨hx, hne⟩))
      dsimp only [c] at hcx
      rw [hcx, zero_mul]
  · intro hm_not
    exact False.elim (hm_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)))

/-- The set of interior parameters $p \in (0, 1)$ at which at least one even-$k$ paired basis on
`{0, …, n}` has a vanishing basic weight. -/
def weightRootSet (n k : ℕ) : Set ℝ :=
  {p : ℝ | p ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ I, IsPairedBasis n k I ∧ ∃ s ∈ I, basicWeight n I p s = 0}

/-- Definitional expansion of `Papers.arxiv_2609_25595.weightRootSet`. -/
theorem weightRootSet_def (n k : ℕ) :
    weightRootSet n k =
      {p : ℝ | p ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ I, IsPairedBasis n k I ∧ ∃ s ∈ I, basicWeight n I p s = 0} := by
  rfl

/-- Membership characterization of `Papers.arxiv_2609_25595.weightRootSet`. -/
@[simp, grind =]
theorem mem_weightRootSet_iff {n k : ℕ} {p : ℝ} :
    p ∈ weightRootSet n k ↔
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ I, IsPairedBasis n k I ∧ ∃ s ∈ I, basicWeight n I p s = 0 :=
  Iff.rfl

/-- For fixed `n` and `k`, `weightRootSet n k` is a finite subset of `(0, 1)`. -/
theorem finite_weightRootSet (n k : ℕ) : (weightRootSet n k).Finite := by
  classical
  have hU : (⋃ I ∈ {I : Finset ℕ | IsPairedBasis n k I},
      ⋃ s ∈ (I : Set ℕ), ((basicWeightPoly n I s).roots.toFinset : Set ℝ)).Finite :=
    (finite_isPairedBasis n k).biUnion fun I _ ↦
      I.finite_toSet.biUnion fun s _ ↦ (basicWeightPoly n I s).roots.toFinset.finite_toSet
  refine hU.subset fun p hp ↦ ?_
  rcases mem_weightRootSet_iff.mp hp with ⟨_, I, hI, s, hs, hw0⟩
  refine Set.mem_biUnion hI (Set.mem_biUnion hs ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots (basicWeightPoly_ne_zero hI.le_last hs), Polynomial.IsRoot.def,
    eval_basicWeightPoly hs]
  exact hw0

/-- Outside `Papers.arxiv_2609_25595.weightRootSet n k`, every basic weight of every paired basis is
nonzero at `p ∈ Set.Ioo 0 1`. -/
theorem basicWeight_ne_zero_of_notMem_weightRootSet {n k : ℕ} {p : ℝ} {I : Finset ℕ} {s : ℕ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k)
    (hI : IsPairedBasis n k I) (hs : s ∈ I) :
    basicWeight n I p s ≠ 0 :=
  fun h0 ↦ hnr (mem_weightRootSet_iff.mpr ⟨hp, I, hI, s, hs, h0⟩)

/-- If a paired basis `I` is feasible at `p ∈ Set.Ioo 0 1` and `p ∉ weightRootSet n k`, then all
basic weights of `I` at `p` are strictly positive. -/
theorem basicWeight_pos_of_notMem_weightRootSet {n k : ℕ} {p : ℝ} {I : Finset ℕ} {s : ℕ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k)
    (hI : IsPairedBasis n k I) (hfeas : IsFeasibleAt n I p) (hs : s ∈ I) :
    0 < basicWeight n I p s :=
  lt_of_le_of_ne (isFeasibleAt_iff.mp hfeas s hs)
    (basicWeight_ne_zero_of_notMem_weightRootSet hp hnr hI hs).symm

/-- Outside the finite root set `weightRootSet n k`, there is an open interval
`(p - ε, p + ε) ⊆ (0, 1) \ weightRootSet n k` on which every basic weight of every paired basis has
the same strict sign as at `p`. -/
theorem eventually_basicWeight_same_sign_of_notMem_weightRootSet {n k : ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k) :
    ∃ ε > 0, Set.Ioo (p - ε) (p + ε) ⊆ Set.Ioo (0 : ℝ) 1 \ weightRootSet n k ∧
      ∀ I, IsPairedBasis n k I → ∀ s ∈ I, ∀ q ∈ Set.Ioo (p - ε) (p + ε),
        0 < basicWeight n I q s ↔ 0 < basicWeight n I p s := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 \ weightRootSet n k) :=
    isOpen_Ioo.sdiff (finite_weightRootSet n k).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hp, hnr⟩)
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨ε, hε, hball, fun I hI s hs q hq ↦ ?_⟩
  have hnot0 : (0 : ℝ) ∉
      Set.uIcc ((basicWeightPoly n I s).eval p) ((basicWeightPoly n I s).eval q) := by
    intro h0
    obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_uIcc (basicWeightPoly n I s).continuous.continuousOn h0
    have hr_Ioo : r ∈ Set.Ioo (p - ε) (p + ε) := by
      rcases Set.mem_uIcc.mp hr_mem with ⟨hpr, hrq⟩ | ⟨hqr, hrp⟩
      · exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      · exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    rcases hball hr_Ioo with ⟨hr01, hr_nr⟩
    dsimp only at hr_eq
    rw [eval_basicWeightPoly hs] at hr_eq
    exact basicWeight_ne_zero_of_notMem_weightRootSet hr01 hr_nr hI hs hr_eq
  rw [eval_basicWeightPoly hs, eval_basicWeightPoly hs] at hnot0
  constructor
  · intro hq_pos
    by_contra hp_le
    exact hnot0 (Set.Icc_subset_uIcc ⟨not_lt.mp hp_le, hq_pos.le⟩)
  · intro hp_pos
    by_contra hq_le
    rw [Set.uIcc_comm] at hnot0
    exact hnot0 (Set.Icc_subset_uIcc ⟨not_lt.mp hq_le, hp_pos.le⟩)

/-- If a paired basis `I` is feasible at `p ∈ Set.Ioo 0 1 \ weightRootSet n k`, then `I` remains
strictly positive and feasible throughout an open interval `(p - ε, p + ε)` disjoint from
`weightRootSet n k`. -/
theorem exists_Ioo_isFeasibleAt_of_notMem_weightRootSet {n k : ℕ} {p : ℝ} {I : Finset ℕ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k)
    (hI : IsPairedBasis n k I) (hfeas : IsFeasibleAt n I p) :
    ∃ ε > 0, Set.Ioo (p - ε) (p + ε) ⊆ Set.Ioo (0 : ℝ) 1 \ weightRootSet n k ∧
      ∀ q ∈ Set.Ioo (p - ε) (p + ε), (∀ s ∈ I, 0 < basicWeight n I q s) ∧ IsFeasibleAt n I q := by
  obtain ⟨ε, hε, hsub, hsign⟩ := eventually_basicWeight_same_sign_of_notMem_weightRootSet hp hnr
  refine ⟨ε, hε, hsub, fun q hq ↦ ?_⟩
  have hpos : ∀ s ∈ I, 0 < basicWeight n I q s := fun s hs ↦
    (hsign I hI s hs q hq).mpr (basicWeight_pos_of_notMem_weightRootSet hp hnr hI hfeas hs)
  exact ⟨hpos, isFeasibleAt_iff.mpr fun s hs ↦ (hpos s hs).le⟩

/-! ### Existence of feasible even-$k$ paired bases -/

section FeasiblePairedBasis

private def momentMatrix (n k : ℕ) : Matrix (Fin (k + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r s ↦ ((s : ℕ).choose (r : ℕ) : ℝ)

private def momentRHS (n k : ℕ) (p : ℝ) : Fin (k + 1) → ℝ :=
  fun r ↦ (n.choose (r : ℕ) : ℝ) * p ^ (r : ℕ)

private def negLastCost (n : ℕ) : Fin (n + 1) → ℝ :=
  fun s ↦ if s = Fin.last n then (-1 : ℝ) else 0

private def vecToCountDist {n : ℕ} (x : Fin (n + 1) → ℝ) (s : ℕ) : ℝ :=
  if h : s < n + 1 then x ⟨s, h⟩ else 0

private lemma negLastCost_dotProduct {n : ℕ} (x : Fin (n + 1) → ℝ) :
    negLastCost n ⬝ᵥ x = -x (Fin.last n) := by
  simp [negLastCost, dotProduct]

private lemma isPrimalFeasible_of_isFeasibleCountDist {n k : ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsFeasibleCountDist n k p w) :
    LinearProgramming.IsPrimalFeasible (momentMatrix n k) (momentRHS n k p)
      (fun s : Fin (n + 1) ↦ w s) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun r ↦ ?_, fun s ↦ hw.nonneg s⟩
  simp only [momentMatrix, momentRHS, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ (s.choose (r : ℕ) : ℝ) * w s) (n + 1)]
  simp_rw [mul_comm _ (w _)]
  exact hw.moment_eq (Nat.lt_succ_iff.mp r.isLt)

private lemma isFeasibleCountDist_vecToCountDist {n k : ℕ} {p : ℝ} {x : Fin (n + 1) → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (momentMatrix n k) (momentRHS n k p) x) :
    IsFeasibleCountDist n k p (vecToCountDist x) := by
  rw [isFeasibleCountDist_iff]
  refine ⟨fun s hs ↦ dite_eq_right (by omega), fun s hs ↦ ?_, fun r hr ↦ ?_⟩
  · rw [vecToCountDist, dite_eq_left (Nat.lt_succ_of_le hs)]
    exact hx.nonneg ⟨s, Nat.lt_succ_of_le hs⟩
  · have hrow := congrFun hx.mulVec_eq ⟨r, Nat.lt_succ_of_le hr⟩
    simp only [momentMatrix, momentRHS, Matrix.mulVec, dotProduct, Matrix.of_apply] at hrow
    rw [← Fin.sum_univ_eq_sum_range
      (fun s ↦ vecToCountDist x s * (s.choose r : ℝ)) (n + 1)]
    have hcongr : ∀ s : Fin (n + 1),
        vecToCountDist x s * ((s : ℕ).choose r : ℝ) = ((s : ℕ).choose r : ℝ) * x s := fun s ↦ by
      rw [vecToCountDist, dite_eq_left s.isLt, Fin.eta, mul_comm]
    simp_rw [hcongr]
    exact hrow

private lemma exists_primalOptimal_momentLP {n k : ℕ} {p : ℝ}
    (hk_ge : 2 ≤ k) (hk_lt : k < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x : Fin (n + 1) → ℝ,
      LinearProgramming.IsPrimalOptimal (momentMatrix n k) (momentRHS n k p) (negLastCost n) x ∧
      vecToCountDist x n = maxAllOnesProb n k p ∧
      0 < vecToCountDist x n := by
  let F : Set (Fin (n + 1) → ℝ) :=
    {x | LinearProgramming.IsPrimalFeasible (momentMatrix n k) (momentRHS n k p) x}
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hbin := isFeasibleCountDist_binomial (n := n) (k := k) hp_Icc
  have hF_ne : F.Nonempty := ⟨_, isPrimalFeasible_of_isFeasibleCountDist hbin⟩
  have hF_sub : F ⊆ Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1) := by
    intro x hx s _
    exact ⟨hx.nonneg s, by
      simpa [vecToCountDist, s.isLt] using (isFeasibleCountDist_vecToCountDist hx).le_one s⟩
  have hF_closed : IsClosed F := by
    have hEq : F = (⋂ r : Fin (k + 1),
          {x : Fin (n + 1) → ℝ |
            ∑ s : Fin (n + 1), momentMatrix n k r s * x s = momentRHS n k p r}) ∩
        ⋂ s : Fin (n + 1), {x : Fin (n + 1) → ℝ | 0 ≤ x s} := by
      ext x
      simp [F, LinearProgramming.isPrimalFeasible_iff, funext_iff, Matrix.mulVec, dotProduct]
    rw [hEq]
    refine IsClosed.inter (isClosed_iInter fun r ↦ ?_) (isClosed_iInter fun s ↦ ?_)
    · exact isClosed_eq
        (continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s))
        continuous_const
    · exact isClosed_le continuous_const (continuous_apply s)
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  have hcont : ContinuousOn (fun x : Fin (n + 1) → ℝ ↦ negLastCost n ⬝ᵥ x) F :=
    (continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_apply s)).continuousOn
  obtain ⟨x, hxF, hmin⟩ := hF_compact.exists_isMinOn hF_ne hcont
  have hx_opt : LinearProgramming.IsPrimalOptimal
      (momentMatrix n k) (momentRHS n k p) (negLastCost n) x :=
    LinearProgramming.isPrimalOptimal_iff.mpr ⟨hxF, fun x' hx' ↦ hmin hx'⟩
  have hμ_feas : IsFeasibleCountDist n k p (vecToCountDist x) :=
    isFeasibleCountDist_vecToCountDist hxF
  have hx_last : vecToCountDist x n = x (Fin.last n) := by
    simp [vecToCountDist, Fin.last]
  have hk₁ : 1 ≤ k := Nat.one_le_of_lt hk_ge
  have hmax_eq : vecToCountDist x n = maxAllOnesProb n k p := by
    rw [maxAllOnesProb_eq_sSup_feasibleCountDist hk₁ hk_lt.le]
    apply le_antisymm
    · exact le_csSup ⟨1, fun _ ⟨w, hw, hq⟩ ↦ hq ▸ hw.le_one n⟩ ⟨vecToCountDist x, hμ_feas, rfl⟩
    · refine csSup_le ⟨vecToCountDist x n, vecToCountDist x, hμ_feas, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hle := hx_opt.le_dotProduct (isPrimalFeasible_of_isFeasibleCountDist hw)
      rw [negLastCost_dotProduct, negLastCost_dotProduct, ← hx_last] at hle
      exact neg_le_neg_iff.mp hle
  have hpos : 0 < vecToCountDist x n :=
    lt_of_lt_of_le (pow_pos hp.1 n)
      ((pow_le_maxAllOnesProb hk₁ hk_lt.le hp_Icc).trans_eq hmax_eq.symm)
  exact ⟨x, hx_opt, hmax_eq, hpos⟩

private lemma exists_dual_binomPoly_of_primalOptimal {n k : ℕ} {p : ℝ} {x : Fin (n + 1) → ℝ}
    (hx_opt : LinearProgramming.IsPrimalOptimal
      (momentMatrix n k) (momentRHS n k p) (negLastCost n) x)
    (hpos : 0 < vecToCountDist x n) :
    ∃ Q : ℝ[X],
      Q ≠ 0 ∧
      Q.natDegree ≤ k ∧
      (∀ s < n, 0 ≤ Q.eval (s : ℝ)) ∧
      Q.eval (n : ℝ) = 1 ∧
      ∀ s < n, vecToCountDist x s ≠ 0 → Q.eval (s : ℝ) = 0 := by
  obtain ⟨y, hy, hby⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hx_opt
  let Q : ℝ[X] := ∑ r : Fin (k + 1), Polynomial.C (-y r) * binomPoly r
  have hQ_deg : Q.natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    exact (Polynomial.natDegree_C_mul_le (-y r) (binomPoly r)).trans
      ((natDegree_binomPoly r).trans_le (Nat.lt_succ_iff.mp r.isLt))
  have hQ_eval : ∀ s : ℕ, Q.eval (s : ℝ) = ∑ r : Fin (k + 1), (-y r) * (s.choose r : ℝ) := by
    intro s
    simp [Q, Polynomial.eval_finsetSum]
  have hAy : ∀ s : Fin (n + 1), -Q.eval ((s : ℕ) : ℝ) ≤ negLastCost n s := by
    intro s
    have hle := hy.le s
    simp only [momentMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply] at hle
    have hsum : (∑ r : Fin (k + 1), ((s : ℕ).choose (r : ℕ) : ℝ) * y r) =
        -Q.eval ((s : ℕ) : ℝ) := by
      rw [hQ_eval]
      simp [mul_comm]
    rwa [← hsum]
  have hQ_nonneg : ∀ s < n, 0 ≤ Q.eval (s : ℝ) := by
    intro s hs
    have h := hAy ⟨s, by omega⟩
    have hne : (⟨s, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro heq
      exact hs.ne (congrArg Fin.val heq)
    simp only [negLastCost, hne, ↓reduceIte] at h
    linarith
  have hQ_last_ge : 1 ≤ Q.eval (n : ℝ) := by
    have h := hAy (Fin.last n)
    simp only [negLastCost, ↓reduceIte, Fin.val_last] at h
    linarith
  have hμ_feas : IsFeasibleCountDist n k p (vecToCountDist x) :=
    isFeasibleCountDist_vecToCountDist hx_opt.isPrimalFeasible
  have hx_last : vecToCountDist x n = x (Fin.last n) := by
    simp [vecToCountDist, Fin.last]
  have hmomQ : ∑ s ∈ Finset.range (n + 1), vecToCountDist x s * Q.eval (s : ℝ) =
      vecToCountDist x n := by
    simp_rw [hQ_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ r : Fin (k + 1),
          ∑ s ∈ Finset.range (n + 1), vecToCountDist x s * ((-y r) * (s.choose (r : ℕ) : ℝ)) =
        ∑ r : Fin (k + 1), (-y r) * ((n.choose (r : ℕ) : ℝ) * p ^ (r : ℕ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpull : ∑ s ∈ Finset.range (n + 1),
            vecToCountDist x s * ((-y r) * (s.choose (r : ℕ) : ℝ)) =
          (-y r) * ∑ s ∈ Finset.range (n + 1), vecToCountDist x s * (s.choose (r : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hpull, hμ_feas.moment_eq (Nat.lt_succ_iff.mp r.isLt)]
    rw [hswap]
    have hdot : ∑ r : Fin (k + 1), (-y r) * ((n.choose (r : ℕ) : ℝ) * p ^ (r : ℕ)) =
        -(momentRHS n k p ⬝ᵥ y) := by
      simp [momentRHS, dotProduct, mul_comm]
    rw [hdot, hby, negLastCost_dotProduct, neg_neg, hx_last]
  rw [Finset.sum_range_succ] at hmomQ
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range n, vecToCountDist x s * Q.eval (s : ℝ) :=
    Finset.sum_nonneg fun s hs ↦
      mul_nonneg (hμ_feas.nonneg s) (hQ_nonneg s (Finset.mem_range.mp hs))
  have hlast_nn : 0 ≤ vecToCountDist x n * (Q.eval (n : ℝ) - 1) :=
    mul_nonneg hpos.le (by linarith)
  have hsplit : (∑ s ∈ Finset.range n, vecToCountDist x s * Q.eval (s : ℝ)) +
      vecToCountDist x n * (Q.eval (n : ℝ) - 1) = 0 := by linarith
  have hlast_eq : Q.eval (n : ℝ) = 1 := by
    have hmul0 : vecToCountDist x n * (Q.eval (n : ℝ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h0 | hsub
    · exact absurd h0 hpos.ne'
    · linarith
  have hsum_zero : ∑ s ∈ Finset.range n, vecToCountDist x s * Q.eval (s : ℝ) = 0 := by linarith
  have hcomp : ∀ s < n, vecToCountDist x s ≠ 0 → Q.eval (s : ℝ) = 0 := by
    intro s hs hxs
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t ht ↦
      mul_nonneg (hμ_feas.nonneg t) (hQ_nonneg t (Finset.mem_range.mp ht))).mp
      hsum_zero s (Finset.mem_range.mpr hs)
    exact (mul_eq_zero.mp hterm).resolve_left hxs
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hlast_eq
    exact zero_ne_one hlast_eq
  exact ⟨Q, hQ0, hQ_deg, hQ_nonneg, hlast_eq, hcomp⟩

private lemma sign_mul_eval_of_roots_Ioo {P : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : P.eval a ≠ 0) (hb : P.eval b ≠ 0) :
    0 < (-1 : ℝ) ^ (P.roots.filter (fun r ↦ a < r ∧ r < b)).card * P.eval a * P.eval b := by
  suffices haux : ∀ (d : ℕ) (P : ℝ[X]), P.natDegree = d → P.eval a ≠ 0 → P.eval b ≠ 0 →
      0 < (-1 : ℝ) ^ (P.roots.filter (fun r ↦ a < r ∧ r < b)).card * P.eval a * P.eval b from
    haux P.natDegree P rfl ha hb
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hd ha hb
    have hP0 : P ≠ 0 := fun h0 ↦ ha (by simp [h0])
    by_cases hM : P.roots.filter (fun r ↦ a < r ∧ r < b) = 0
    · rw [hM, Multiset.card_zero, pow_zero, one_mul]
      by_contra hle
      have hlt : P.eval a * P.eval b < 0 := lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero ha hb)
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (P.eval a) (P.eval b) := by
        rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
        · have hb_pos : 0 < P.eval b := by nlinarith
          exact Set.Icc_subset_uIcc ⟨ha_neg.le, hb_pos.le⟩
        · have hb_neg : P.eval b < 0 := by nlinarith
          rw [Set.uIcc_comm]
          exact Set.Icc_subset_uIcc ⟨hb_neg.le, ha_pos.le⟩
      obtain ⟨r, hr_mem, hr_eval⟩ := intermediate_value_uIcc P.continuous.continuousOn h0_mem
      rw [Set.uIcc_of_le hab] at hr_mem
      have har : a < r := lt_of_le_of_ne hr_mem.1 (fun h ↦ ha (h ▸ hr_eval))
      have hrb : r < b := lt_of_le_of_ne hr_mem.2 (fun h ↦ hb (h ▸ hr_eval))
      have hr_filt : r ∈ P.roots.filter (fun x ↦ a < x ∧ x < b) :=
        Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hP0).mpr hr_eval, har, hrb⟩
      rw [hM] at hr_filt
      exact Multiset.notMem_zero r hr_filt
    · obtain ⟨r, hr_filt⟩ := Multiset.exists_mem_of_ne_zero hM
      rcases Multiset.mem_filter.mp hr_filt with ⟨hr_root, har, hrb⟩
      obtain ⟨R, hPR⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hr_root)
      have hXr0 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hR0 : R ≠ 0 := fun h0 ↦ hP0 (by simp [hPR, h0])
      have hdegR : R.natDegree < d := by
        rw [← hd, hPR, Polynomial.natDegree_mul hXr0 hR0, Polynomial.natDegree_X_sub_C]
        omega
      have heval_a : P.eval a = (a - r) * R.eval a := by simp [hPR]
      have heval_b : P.eval b = (b - r) * R.eval b := by simp [hPR]
      have hRa : R.eval a ≠ 0 := right_ne_zero_of_mul (heval_a ▸ ha)
      have hRb : R.eval b ≠ 0 := right_ne_zero_of_mul (heval_b ▸ hb)
      have hcard : (P.roots.filter (fun x ↦ a < x ∧ x < b)).card =
          (R.roots.filter (fun x ↦ a < x ∧ x < b)).card + 1 := by
        rw [hPR, Polynomial.roots_mul (mul_ne_zero hXr0 hR0), Polynomial.roots_X_sub_C,
          Multiset.singleton_add, Multiset.filter_cons_of_pos _ ⟨har, hrb⟩, Multiset.card_cons]
      have hR_pos := ih R.natDegree hdegR R rfl hRa hRb
      rw [hcard, heval_a, heval_b, pow_succ]
      have hrearr : (-1 : ℝ) ^ (R.roots.filter (fun x ↦ a < x ∧ x < b)).card * (-1) *
            ((a - r) * R.eval a) * ((b - r) * R.eval b) =
          ((r - a) * (b - r)) *
            ((-1 : ℝ) ^ (R.roots.filter (fun x ↦ a < x ∧ x < b)).card * R.eval a * R.eval b) := by
        ring
      rw [hrearr]
      exact mul_pos (mul_pos (sub_pos.mpr har) (sub_pos.mpr hrb)) hR_pos

private lemma even_card_roots_Ioo_of_eval_pos {P : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < P.eval a) (hb : 0 < P.eval b) :
    Even (P.roots.filter (fun r ↦ a < r ∧ r < b)).card := by
  have hpos := sign_mul_eval_of_roots_Ioo hab ha.ne' hb.ne'
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hpos
  linarith [mul_pos ha hb]

private def minPairs (Z : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => if 0 ∈ Z then 1 else 0
  | m + 2 => if m + 1 ∈ Z then minPairs Z m + 1 else minPairs Z (m + 1)

private lemma minPairs_of_sub_one_notMem {Z : Finset ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hnot : m - 1 ∉ Z) :
    minPairs Z m = minPairs Z (m - 1) := by
  rcases m with _ | _ | m
  · omega
  · simp [minPairs, hnot]
  · simp only [Nat.add_sub_cancel] at hnot
    simp [minPairs, hnot]

private lemma minPairs_of_sub_one_mem {Z : Finset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hmem : m - 1 ∈ Z) :
    minPairs Z m = minPairs Z (m - 2) + 1 := by
  rcases m with _ | _ | m
  · omega
  · omega
  · simp only [Nat.add_sub_cancel] at hmem
    simp [minPairs, hmem]

private lemma two_mul_minPairs_le_of_forall_mem {Z : Finset ℕ} :
    ∀ m : ℕ, (∀ s < m, s ∈ Z) → 2 * minPairs Z m ≤ m + 1
  | 0, _ => by simp [minPairs]
  | 1, h => by simp [minPairs, h 0 Nat.zero_lt_one]
  | m + 2, h => by
    have hm1 : m + 1 ∈ Z := h (m + 1) (Nat.lt_succ_self _)
    have ih := two_mul_minPairs_le_of_forall_mem m (fun s hs ↦ h s (by omega))
    simp only [minPairs, hm1, ↓reduceIte]
    omega

private lemma minPairs_add_run {Z : Finset ℕ} {w : ℕ} (hw : w ∉ Z) :
    ∀ L : ℕ, (∀ s, w < s → s ≤ w + L → s ∈ Z) →
      minPairs Z (w + 1 + L) = minPairs Z w + (L + 1) / 2
  | 0, _ => by
    simpa using minPairs_of_sub_one_notMem (m := w + 1) (by omega) (by simpa using hw)
  | 1, h => by
    have hw1 : w + 1 ∈ Z := h (w + 1) (by omega) (by omega)
    rw [show w + 1 + 1 = w + 2 by omega]
    simp [minPairs, hw1]
  | L + 2, h => by
    have htop : (w + 1 + L) + 1 ∈ Z := h ((w + 1 + L) + 1) (by omega) (by omega)
    rw [show w + 1 + (L + 2) = (w + 1 + L) + 2 by omega]
    simp only [minPairs, htop, ↓reduceIte]
    rw [minPairs_add_run hw L (fun s hs₁ hs₂ ↦ h s hs₁ (by omega))]
    omega

private lemma card_le_card_roots_filter {P : ℝ[X]} (hP : P ≠ 0) (pred : ℝ → Prop)
    [DecidablePred pred] (S : Finset ℕ)
    (hroot : ∀ s ∈ S, P.eval (s : ℝ) = 0) (hpred : ∀ s ∈ S, pred (s : ℝ)) :
    S.card ≤ (P.roots.filter pred).card := by
  classical
  have hsub : S.image (Nat.cast : ℕ → ℝ) ⊆ (P.roots.filter pred).toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
    rw [Multiset.mem_toFinset, Multiset.mem_filter, Polynomial.mem_roots hP]
    exact ⟨hroot s hs, hpred s hs⟩
  calc S.card
      = (S.image (Nat.cast : ℕ → ℝ)).card :=
          (Finset.card_image_of_injective S Nat.cast_injective).symm
    _ ≤ (P.roots.filter pred).toFinset.card := Finset.card_le_card hsub
    _ ≤ (P.roots.filter pred).card := Multiset.toFinset_card_le _

private lemma card_filter_mono {α : Type*} (R : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x → q x) :
    (R.filter p).card ≤ (R.filter q).card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    by_cases hpa : p a
    · rw [Multiset.filter_cons_of_pos _ hpa, Multiset.filter_cons_of_pos _ (hpq a hpa),
        Multiset.card_cons, Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg _ hpa]
      by_cases hqa : q a
      · rw [Multiset.filter_cons_of_pos _ hqa, Multiset.card_cons]
        omega
      · rw [Multiset.filter_cons_of_neg _ hqa]
        exact ih

private lemma card_filter_add_card_filter_le {α : Type*} (R : Multiset α) (p₁ p₂ q : α → Prop)
    [DecidablePred p₁] [DecidablePred p₂] [DecidablePred q]
    (hdisj : ∀ x, p₁ x → p₂ x → False) (h₁ : ∀ x, p₁ x → q x) (h₂ : ∀ x, p₂ x → q x) :
    (R.filter p₁).card + (R.filter p₂).card ≤ (R.filter q).card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    by_cases hp₁ : p₁ a
    · have hp₂ : ¬p₂ a := hdisj a hp₁
      rw [Multiset.filter_cons_of_pos _ hp₁, Multiset.filter_cons_of_neg _ hp₂,
        Multiset.filter_cons_of_pos _ (h₁ a hp₁), Multiset.card_cons, Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg _ hp₁]
      by_cases hp₂ : p₂ a
      · rw [Multiset.filter_cons_of_pos _ hp₂, Multiset.filter_cons_of_pos _ (h₂ a hp₂),
          Multiset.card_cons, Multiset.card_cons]
        omega
      · rw [Multiset.filter_cons_of_neg _ hp₂]
        by_cases hqa : q a
        · rw [Multiset.filter_cons_of_pos _ hqa, Multiset.card_cons]
          omega
        · rw [Multiset.filter_cons_of_neg _ hqa]
          exact ih

private lemma two_mul_minPairs_le_card_roots_add_one {n : ℕ} {Q : ℝ[X]} (hQ0 : Q ≠ 0)
    (hQ_nonneg : ∀ s < n, 0 ≤ Q.eval (s : ℝ)) :
    ∀ m ≤ n, 0 < Q.eval (m : ℝ) →
      2 * minPairs ((Finset.range n).filter (fun s ↦ Q.eval (s : ℝ) = 0)) m ≤
        (Q.roots.filter (fun r ↦ (0 : ℝ) ≤ r ∧ r < (m : ℝ))).card + 1 := by
  let Z : Finset ℕ := (Finset.range n).filter (fun s ↦ Q.eval (s : ℝ) = 0)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmn hm_pos
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [minPairs]
    · have hm1_ge : 1 ≤ m := Nat.pos_of_ne_zero hm0
      by_cases hm1_mem : m - 1 ∈ Z
      · let Pos : Finset ℕ := (Finset.range m).filter (fun t ↦ 0 < Q.eval (t : ℝ))
        by_cases hPos : Pos.Nonempty
        · let w : ℕ := Pos.max' hPos
          have hw_mem : w ∈ Pos := Finset.max'_mem Pos hPos
          have hw_lt : w < m := Finset.mem_range.mp (Finset.mem_filter.mp hw_mem).1
          have hw_pos : 0 < Q.eval (w : ℝ) := (Finset.mem_filter.mp hw_mem).2
          have hw_notZ : w ∉ Z := fun hwZ ↦ hw_pos.ne' (Finset.mem_filter.mp hwZ).2
          let L : ℕ := m - 1 - w
          have hrun_zero : ∀ s, w < s → s < m → Q.eval (s : ℝ) = 0 := by
            intro s hws hsm
            have hs_nn : 0 ≤ Q.eval (s : ℝ) := hQ_nonneg s (hsm.trans_le hmn)
            by_contra hs_ne
            have hs_pos : 0 < Q.eval (s : ℝ) := lt_of_le_of_ne hs_nn (Ne.symm hs_ne)
            exact not_le_of_gt hws
              (Finset.le_max' Pos s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsm, hs_pos⟩))
          have hmin_eq : minPairs Z m = minPairs Z w + (L + 1) / 2 := by
            have hm_eq : m = w + 1 + L := by omega
            rw [hm_eq]
            exact minPairs_add_run hw_notZ L fun s hws hsL ↦
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrun_zero s hws (by omega)⟩
          have hL_le : L ≤ (Q.roots.filter (fun r ↦ (w : ℝ) < r ∧ r < (m : ℝ))).card := by
            have hcard_Ico : (Finset.Ico (w + 1) m).card = L := by
              rw [Nat.card_Ico]
              omega
            rw [← hcard_Ico]
            refine card_le_card_roots_filter hQ0 (fun r ↦ (w : ℝ) < r ∧ r < (m : ℝ))
              (Finset.Ico (w + 1) m) ?_ ?_
            · intro s hs
              rcases Finset.mem_Ico.mp hs with ⟨hws, hsm⟩
              exact hrun_zero s (by omega) hsm
            · intro s hs
              rcases Finset.mem_Ico.mp hs with ⟨hws, hsm⟩
              exact ⟨by exact_mod_cast (show w < s by omega), by exact_mod_cast hsm⟩
          have heven : Even (Q.roots.filter (fun r ↦ (w : ℝ) < r ∧ r < (m : ℝ))).card :=
            even_card_roots_Ioo_of_eval_pos (by exact_mod_cast hw_lt.le) hw_pos hm_pos
          have hpair_le :
              2 * ((L + 1) / 2) ≤ (Q.roots.filter (fun r ↦ (w : ℝ) < r ∧ r < (m : ℝ))).card := by
            rcases heven with ⟨u, hu⟩
            omega
          have ih_w := ih w hw_lt (hw_lt.le.trans hmn) hw_pos
          have hsplit := card_filter_add_card_filter_le Q.roots
            (fun r ↦ (0 : ℝ) ≤ r ∧ r < (w : ℝ))
            (fun r ↦ (w : ℝ) < r ∧ r < (m : ℝ))
            (fun r ↦ (0 : ℝ) ≤ r ∧ r < (m : ℝ))
            (fun r h₁ h₂ ↦ by linarith [h₁.2, h₂.1])
            (fun r h₁ ↦ ⟨h₁.1, h₁.2.trans (by exact_mod_cast hw_lt)⟩)
            (fun r h₂ ↦ ⟨le_trans (Nat.cast_nonneg w) h₂.1.le, h₂.2⟩)
          change 2 * minPairs Z m ≤ _
          change 2 * minPairs Z w ≤ _ at ih_w
          rw [hmin_eq]
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hPos
          have hall_zero : ∀ s < m, Q.eval (s : ℝ) = 0 := by
            intro s hsm
            have hs_nn : 0 ≤ Q.eval (s : ℝ) := hQ_nonneg s (hsm.trans_le hmn)
            by_contra hs_ne
            have hs_mem : s ∈ Pos := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hsm, lt_of_le_of_ne hs_nn (Ne.symm hs_ne)⟩
            rw [hPos] at hs_mem
            exact Finset.notMem_empty s hs_mem
          have hmin_le : 2 * minPairs Z m ≤ m + 1 :=
            two_mul_minPairs_le_of_forall_mem m fun s hsm ↦
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hsm.trans_le hmn), hall_zero s hsm⟩
          have hm_roots : m ≤ (Q.roots.filter (fun r ↦ (0 : ℝ) ≤ r ∧ r < (m : ℝ))).card := by
            simpa using card_le_card_roots_filter hQ0 (fun r ↦ (0 : ℝ) ≤ r ∧ r < (m : ℝ))
              (Finset.range m)
              (fun s hs ↦ hall_zero s (Finset.mem_range.mp hs))
              (fun s hs ↦ ⟨Nat.cast_nonneg s, Nat.cast_lt.mpr (Finset.mem_range.mp hs)⟩)
          change 2 * minPairs Z m ≤ _
          omega
      · have hm1_lt_n : m - 1 < n := by omega
        have hm1_ne : Q.eval ((m - 1 : ℕ) : ℝ) ≠ 0 := fun h0 ↦
          hm1_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt_n, h0⟩)
        have hm1_pos : 0 < Q.eval ((m - 1 : ℕ) : ℝ) :=
          lt_of_le_of_ne (hQ_nonneg (m - 1) hm1_lt_n) hm1_ne.symm
        have ih_m1 := ih (m - 1) (by omega) hm1_lt_n.le hm1_pos
        have hmono := card_filter_mono Q.roots
          (fun r ↦ (0 : ℝ) ≤ r ∧ r < ((m - 1 : ℕ) : ℝ))
          (fun r ↦ (0 : ℝ) ≤ r ∧ r < (m : ℝ))
          (fun r hr ↦ ⟨hr.1, hr.2.trans_le (Nat.cast_le.mpr (Nat.sub_le m 1))⟩)
        change 2 * minPairs Z m ≤ _
        change 2 * minPairs Z (m - 1) ≤ _ at ih_m1
        rw [minPairs_of_sub_one_notMem hm1_ge hm1_mem]
        omega

private lemma exists_paired_cover (Z : Finset ℕ) :
    ∀ m d : ℕ, 2 * d ≤ m → minPairs Z m ≤ d →
      ∃ a : Fin d → ℕ,
        (∀ i j : Fin d, i < j → a i + 2 ≤ a j) ∧
        (∀ j : Fin d, a j + 1 < m) ∧
        ∀ s ∈ Z, s < m → s ∈ Finset.univ.biUnion fun j ↦ ({a j, a j + 1} : Finset ℕ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d hdm hmin
    rcases eq_or_lt_of_le hdm with hEq | hlt
    · refine ⟨fun j ↦ 2 * j.val, fun i j hij ↦ ?_, fun j ↦ ?_, fun s _ hsm ↦ ?_⟩
      · have hij' : i.val + 1 ≤ j.val := hij
        dsimp only
        omega
      · have hj := j.isLt
        dsimp only
        omega
      · refine Finset.mem_biUnion.mpr ⟨⟨s / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        rcases Nat.even_or_odd' s with ⟨u, rfl | rfl⟩
        · exact Finset.mem_insert.mpr (Or.inl (by omega))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
    · rcases m with _ | _ | m'
      · omega
      · have hd0 : d = 0 := by omega
        subst hd0
        have h0_not : 0 ∉ Z := by
          intro h0
          simp [minPairs, h0] at hmin
        refine ⟨Fin.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, fun s hsZ hsm ↦ ?_⟩
        have hs0 : s = 0 := by omega
        exact False.elim (h0_not (hs0 ▸ hsZ))
      · by_cases hm1 : m' + 1 ∈ Z
        · simp only [minPairs, hm1, ↓reduceIte] at hmin
          have hd1 : 1 ≤ d := by omega
          obtain ⟨a', hsep', hbound', hcov'⟩ := ih m' (by omega) (d - 1) (by omega) (by omega)
          let a : Fin d → ℕ := fun j ↦ if h : j.val < d - 1 then a' ⟨j.val, h⟩ else m'
          refine ⟨a, fun i j hij ↦ ?_, fun j ↦ ?_, fun s hsZ hsm ↦ ?_⟩
          · dsimp only [a]
            split_ifs with hi hj hj
            · exact hsep' ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
            · have hb := hbound' ⟨i.val, hi⟩
              omega
            · omega
            · omega
          · dsimp only [a]
            split_ifs with hj
            · have hb := hbound' ⟨j.val, hj⟩
              omega
            · omega
          · rcases lt_or_ge s m' with hsm' | hge
            · obtain ⟨j', _, hsj'⟩ := Finset.mem_biUnion.mp (hcov' s hsZ hsm')
              refine Finset.mem_biUnion.mpr ⟨⟨j'.val, by omega⟩, Finset.mem_univ _, ?_⟩
              simpa [a, j'.isLt] using hsj'
            · refine Finset.mem_biUnion.mpr ⟨⟨d - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              have ha_last : a ⟨d - 1, by omega⟩ = m' := dite_eq_right (Nat.lt_irrefl _)
              rw [ha_last]
              rcases eq_or_lt_of_le hge with rfl | hgt
              · exact Finset.mem_insert_self m' _
              · have hs_eq : s = m' + 1 := by omega
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hs_eq))
        · simp only [minPairs, hm1, ↓reduceIte] at hmin
          obtain ⟨a, hsep, hbound, hcov⟩ := ih (m' + 1) (by omega) d (by omega) hmin
          refine ⟨a, hsep, fun j ↦ (hbound j).trans (Nat.lt_succ_self _), fun s hsZ hsm ↦ ?_⟩
          have hne : s ≠ m' + 1 := fun heq ↦ hm1 (heq ▸ hsZ)
          exact hcov s hsZ (by omega)

/-- For every even `k` with `2 ≤ k < n` and every `p ∈ Set.Ioo 0 1`, there exists an even-$k$
paired basis `I` that is feasible at `p` and whose top-node basic weight `basicWeight n I p n`
attains `maxAllOnesProb n k p`. -/
theorem exists_feasible_pairedBasis_eq_maxAllOnesProb {n k : ℕ} {p : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ I : Finset ℕ,
      IsPairedBasis n k I ∧ IsFeasibleAt n I p ∧ basicWeight n I p n = maxAllOnesProb n k p := by
  obtain ⟨x, hx_opt, hmax_eq, hpos⟩ := exists_primalOptimal_momentLP hk_ge hk_lt hp
  obtain ⟨Q, hQ0, hQ_deg, hQ_nonneg, hQ_last, hcomp⟩ :=
    exists_dual_binomPoly_of_primalOptimal hx_opt hpos
  let Z : Finset ℕ := (Finset.range n).filter (fun s ↦ Q.eval (s : ℝ) = 0)
  have hmin_roots : 2 * minPairs Z n ≤ k + 1 := by
    have hbound := two_mul_minPairs_le_card_roots_add_one hQ0 hQ_nonneg n le_rfl (by linarith)
    have hcard : (Q.roots.filter (fun r ↦ (0 : ℝ) ≤ r ∧ r < (n : ℝ))).card ≤ k :=
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans (Polynomial.card_roots' Q)).trans
        hQ_deg
    exact hbound.trans (Nat.add_le_add_right hcard 1)
  have hmin_le : minPairs Z n ≤ k / 2 := by
    rcases hk_even with ⟨d, rfl⟩
    omega
  have h2d_le : 2 * (k / 2) ≤ n := by
    rcases hk_even with ⟨d, rfl⟩
    omega
  obtain ⟨a, hsep, hbound, hcov⟩ := exists_paired_cover Z n (k / 2) h2d_le hmin_le
  let I : Finset ℕ := insert n (Finset.univ.biUnion fun j ↦ {a j, a j + 1})
  have hI : IsPairedBasis n k I := isPairedBasis_iff.mpr ⟨hk_even, hk_lt, a, hsep, hbound, rfl⟩
  have hμ_feas : IsFeasibleCountDist n k p (vecToCountDist x) :=
    isFeasibleCountDist_vecToCountDist hx_opt.isPrimalFeasible
  have hsupp : ∀ s ∉ I, vecToCountDist x s = 0 := by
    intro s hsI
    rcases lt_or_ge s n with hsn | hns
    · by_contra hne
      have hsZ : s ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsn, hcomp s hsn hne⟩
      exact hsI (Finset.mem_insert.mpr (Or.inr (hcov s hsZ hsn)))
    · rcases eq_or_lt_of_le hns with rfl | hgt
      · exact False.elim (hsI (Finset.mem_insert_self n _))
      · exact hμ_feas.eq_zero_of_gt hgt
  have hμ_eq : vecToCountDist x = basicWeight n I p :=
    eq_basicWeight_of_moment_range hI.card hI.le_last hsupp fun r hr ↦ hμ_feas.moment_eq hr
  have hfeas : IsFeasibleAt n I p :=
    isFeasibleAt_iff.mpr fun s _ ↦ by
      rw [← hμ_eq]
      exact hμ_feas.nonneg s
  refine ⟨I, hI, hfeas, ?_⟩
  rw [← hμ_eq, hmax_eq]

/-- For every even `k` with `2 ≤ k < n` and every `p ∈ Set.Ioo 0 1`, there exists an even-$k$
paired basis `I` that is feasible at `p`. -/
theorem exists_feasible_pairedBasis {n k : ℕ} {p : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ I : Finset ℕ, IsPairedBasis n k I ∧ IsFeasibleAt n I p := by
  obtain ⟨I, hI, hfeas, _⟩ := exists_feasible_pairedBasis_eq_maxAllOnesProb hk_even hk_ge hk_lt hp
  exact ⟨I, hI, hfeas⟩

/-- Outside `Papers.arxiv_2609_25595.weightRootSet n k`, there exists an even-$k$ paired basis with
strictly positive basic weights at `p ∈ Set.Ioo 0 1`. -/
theorem exists_pos_pairedBasis_of_notMem_weightRootSet {n k : ℕ} {p : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k) :
    ∃ I : Finset ℕ, IsPairedBasis n k I ∧ ∀ s ∈ I, 0 < basicWeight n I p s := by
  obtain ⟨I, hI, hfeas⟩ := exists_feasible_pairedBasis hk_even hk_ge hk_lt hp
  exact ⟨I, hI, fun s hs ↦ basicWeight_pos_of_notMem_weightRootSet hp hnr hI hfeas hs⟩

end FeasiblePairedBasis

end Papers.arxiv_2609_25595

end
