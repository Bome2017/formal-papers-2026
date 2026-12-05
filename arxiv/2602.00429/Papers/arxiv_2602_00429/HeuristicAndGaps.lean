module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zayn Wang, "A Hybrid Relaxation-Heuristic
   Framework for Solving MIP with Binary Variables", arXiv:2602.00429,
   https://arxiv.org/abs/2602.00429. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00429.PrimalAndMV

/-!
# Hybrid Heuristic Framework and Model Gap Formulations

Formalization of Section 3 ("Proposed Solution Approach") and Section 4.4 ("Models Gap Formulation")
of Wang (`arXiv:2602.00429v1`):

1. **Fixed-binary QP fitness function (`f(b) = v`)**: continuous subproblem optimal value
   `primXOptimalVal` obtained by fixing `b` in `(Prim)`, its lower-bound and unique-minimizer
   characterizations, and domination by the global MIQP optimum `primOptimalVal`.
2. **Binary gap and metric properties**: difference vector `binaryDiffVec`, half-$\ell_1$ metric
   `binaryGap` (metric axioms and exact integer-valued cardinality-difference formula on
   equal-cardinality binary vectors).
3. **Genetic Algorithm stopping criterion and crossover**: pool spread ratio `gaFitnessSpreadRatio`,
   stopping criterion `SatisfiesGAStopCriterion`, symmetric difference cardinality identities, and
   cardinality-preserving crossover `gaCrossoverSet`.
4. **Swap mutation and 1-swap neighborhood search**: coordinate swap `swapBinaryVec` preserving
   binarity and cardinality at unit binary gap, symmetric relation `IsOneSwapNeighbor`, and strict
   monotone descent with iterate injectivity for improving neighborhood search sequences.
5. **Relative objective gap**: `objectiveGap` (reflexivity, nonnegativity, monotonicity, and
   nonnegativity against a true global `(Prim)` optimum).

## Main declarations

- **Fixed-binary QP fitness**: `Papers.arxiv_2602_00429.primXOptimalVal`,
  `Papers.arxiv_2602_00429.bddBelow_primXObj`,
  `Papers.arxiv_2602_00429.primXOptimalVal_le_of_xFeasible`,
  `Papers.arxiv_2602_00429.primXOptimalVal_eq_of_unique`,
  `Papers.arxiv_2602_00429.primXOptimalVal_eq_of_posDef`,
  `Papers.arxiv_2602_00429.primOptimalVal_le_primXOptimalVal`.
- **Binary gap metric**: `Papers.arxiv_2602_00429.binaryDiffVec`,
  `Papers.arxiv_2602_00429.binaryGap`,
  `Papers.arxiv_2602_00429.binaryGap_eq_half_sum_abs_diffVec`,
  `Papers.arxiv_2602_00429.binaryGap_nonneg`, `Papers.arxiv_2602_00429.binaryGap_self`,
  `Papers.arxiv_2602_00429.binaryGap_comm`, `Papers.arxiv_2602_00429.binaryGap_eq_zero_iff`,
  `Papers.arxiv_2602_00429.binaryGap_triangle`,
  `Papers.arxiv_2602_00429.binaryGap_finsetIndicator`,
  `Papers.arxiv_2602_00429.binaryGap_finsetIndicator_of_eq_card`,
  `Papers.arxiv_2602_00429.binaryGap_finsetIndicator_le_card`.
- **Genetic Algorithm**: `Papers.arxiv_2602_00429.gaFitnessSpreadRatio`,
  `Papers.arxiv_2602_00429.SatisfiesGAStopCriterion`,
  `Papers.arxiv_2602_00429.gaFitnessSpreadRatio_nonneg`,
  `Papers.arxiv_2602_00429.card_sdiff_eq_of_eq_card`,
  `Papers.arxiv_2602_00429.card_symmDiff_eq_two_mul_of_eq_card`,
  `Papers.arxiv_2602_00429.gaCrossoverSet`, `Papers.arxiv_2602_00429.gaCrossoverSet_card`.
- **Swap mutation and 1-swap neighborhood search**: `Papers.arxiv_2602_00429.swapBinaryVec`,
  `Papers.arxiv_2602_00429.swapBinaryVec_self`, `Papers.arxiv_2602_00429.swapBinaryVec_comm`,
  `Papers.arxiv_2602_00429.swapBinaryVec_swapBinaryVec`,
  `Papers.arxiv_2602_00429.isBinaryVec_swapBinaryVec`,
  `Papers.arxiv_2602_00429.sum_swapBinaryVec`,
  `Papers.arxiv_2602_00429.binaryGap_swapBinaryVec_of_one_zero`,
  `Papers.arxiv_2602_00429.IsOneSwapNeighbor`,
  `Papers.arxiv_2602_00429.IsOneSwapNeighbor.symm`,
  `Papers.arxiv_2602_00429.IsOneSwapNeighbor.isBinaryVec`,
  `Papers.arxiv_2602_00429.IsOneSwapNeighbor.sum_eq`,
  `Papers.arxiv_2602_00429.IsOneSwapNeighbor.binaryGap_eq_one`,
  `Papers.arxiv_2602_00429.neighborhoodSearch_strictAnti`,
  `Papers.arxiv_2602_00429.neighborhoodSearch_injective`,
  `Papers.arxiv_2602_00429.neighborhoodSearch_descent`.
- **Relative objective gap**: `Papers.arxiv_2602_00429.objectiveGap`,
  `Papers.arxiv_2602_00429.objectiveGap_self`,
  `Papers.arxiv_2602_00429.objectiveGap_nonneg_of_le`,
  `Papers.arxiv_2602_00429.objectiveGap_mono`,
  `Papers.arxiv_2602_00429.objectiveGap_primX_nonneg`.

## Source correspondence

Formalizes compiled LaTeX from `paper.tex` (`arXiv:2602.00429v1`):
- Section 3.2: fixed-binary QP fitness $f(\mathbf{b}) = v$ (`primXOptimalVal`),
  GA pool spread ratio (`gaFitnessSpreadRatio`, `SatisfiesGAStopCriterion`), cardinality-preserving
  crossover (`gaCrossoverSet`), and $1$/$0$ swap mutation (`swapBinaryVec`).
- Section 3.3: 1-swap neighborhood search (`IsOneSwapNeighbor`,
  `neighborhoodSearch_strictAnti`, `neighborhoodSearch_injective`, `neighborhoodSearch_descent`).
- Section 4.4.1 (Eq. (30)): binary gap (`binaryDiffVec`, `binaryGap`,
  metric laws, and `finsetIndicator` cardinality formulas).
- Section 4.4.2 (Eq. (31)): objective gap (`objectiveGap`, order laws,
  and `objectiveGap_primX_nonneg`).

## Formalization notes

- In `paper.tex` (`arXiv:2602.00429v1`), Section 4.4.1 writes
  $\mathbf{d}^\mathrm{Relaxed}$ for $\mathbf{g}^\mathrm{Relaxed}$ and uses
  $|\mathbf{g}^\mathrm{Relaxed}|$ for the $\ell_1$-norm; Eq. (30) displays
  $\mathbf{g}^\mathrm{Ours} = \mathbf{b}^\mathrm{Augm} - \mathbf{b}^\mathrm{Gurobi}$, a
  typographical repetition of the preceding line for $\mathbf{b}^\mathrm{Ours} -
  \mathbf{b}^\mathrm{Gurobi}$.
  We formalize `binaryDiffVec bRelax bRef` and `binaryGap bRelax bRef` uniformly for any
  candidate binary vector `bRelax` against `bRef`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2602_00429

/-! ### Fixed-Binary QP Fitness Function -/

section FixedBinaryFitness

variable {ι κa κb : Type*} [Fintype ι]

/-- Continuous QP fitness value $f(\mathbf{b}) = v$ obtained by fixing `b` in `(Prim)` and
minimizing `primObj Q q x` over `IsPrimXFeasible A ca L U b` (`sInf` defaults to `0` on `ℝ` when the
continuous slice is empty; theorems below guard via feasibility hypotheses). -/
noncomputable def primXOptimalVal (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (b : ι → ℝ) : ℝ :=
  sInf {v | ∃ x, IsPrimXFeasible A ca L U b x ∧ v = primObj Q q x}

lemma primXOptimalVal_def (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) (b : ι → ℝ) :
    primXOptimalVal Q q A ca L U b =
      sInf {v | ∃ x, IsPrimXFeasible A ca L U b x ∧ v = primObj Q q x} := rfl

@[simp, grind =] lemma primXOptimalVal_apply (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ)
    (ca : κa → ℝ) (L U : Matrix ι ι ℝ) (b : ι → ℝ) :
    primXOptimalVal Q q A ca L U b =
      sInf {v | ∃ x, IsPrimXFeasible A ca L U b x ∧ v = primObj Q q x} := rfl

private lemma abs_mulVec_le_of_binary (M : Matrix ι ι ℝ) {b : ι → ℝ}
    (hb : IsBinaryVec b) (i : ι) : |(M *ᵥ b) i| ≤ ∑ j : ι, |M i j| := by
  simp only [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hb.nonneg j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb.le_one j)

/-- For any binary vector `b`, the continuous slice objective values are bounded below because the
linking constraints confine `x` to a compact coordinate box. -/
theorem bddBelow_primXObj (Q : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κa ι ℝ) (ca : κa → ℝ)
    (L U : Matrix ι ι ℝ) {b : ι → ℝ} (hb : IsBinaryVec b) :
    BddBelow {v | ∃ x, IsPrimXFeasible A ca L U b x ∧ v = primObj Q q x} := by
  let R : ι → ℝ := fun i ↦ max (∑ j : ι, |L i j|) (∑ j : ι, |U i j|)
  let M : ℝ := ∑ i : ι, ∑ j : ι, |Q i j| * (R i * R j) + ∑ i : ι, |q i| * R i
  refine ⟨-M, ?_⟩
  rintro v ⟨x, hfeas, rfl⟩
  have hxR : ∀ i : ι, |x i| ≤ R i := fun i ↦ by
    have hL := abs_le.mp (abs_mulVec_le_of_binary L hb i)
    have hU := abs_le.mp (abs_mulVec_le_of_binary U hb i)
    exact abs_le.mpr ⟨by linarith [(hfeas.bounds i).1, le_max_left (∑ j, |L i j|) (∑ j, |U i j|)],
      by linarith [(hfeas.bounds i).2, le_max_right (∑ j, |L i j|) (∑ j, |U i j|)]⟩
  have hR_nn : ∀ i : ι, 0 ≤ R i := fun i ↦
    le_trans (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (le_max_left _ _)
  have hquad : |x ⬝ᵥ (Q *ᵥ x)| ≤ ∑ i : ι, ∑ j : ι, |Q i j| * (R i * R j) := by
    have heq : x ⬝ᵥ (Q *ᵥ x) = ∑ i : ι, ∑ j : ι, Q i j * (x i * x j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hxR i) (hxR j) (abs_nonneg _) (hR_nn i)) (abs_nonneg _)
  have hlin : |q ⬝ᵥ x| ≤ ∑ i : ι, |q i| * R i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hxR i) (abs_nonneg _)
  have hobj : |primObj Q q x| ≤ M := by
    rw [primObj_apply]
    exact (abs_add_le _ _).trans (add_le_add hquad hlin)
  linarith [neg_abs_le (primObj Q q x)]

/-- Every continuously feasible `x` for a binary vector `b` has objective at least
`primXOptimalVal Q q A ca L U b`. -/
theorem primXOptimalVal_le_of_xFeasible {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {b x : ι → ℝ}
    (hb : IsBinaryVec b) (hx : IsPrimXFeasible A ca L U b x) :
    primXOptimalVal Q q A ca L U b ≤ primObj Q q x :=
  csInf_le (bddBelow_primXObj Q q A ca L U hb) ⟨x, hx, rfl⟩

/-- When `xStar` minimizes `primObj Q q` over the continuous slice for a binary vector `b`,
`primXOptimalVal Q q A ca L U b` equals `primObj Q q xStar`. -/
theorem primXOptimalVal_eq_of_unique {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {b xStar : ι → ℝ}
    (hb : IsBinaryVec b) (hxStar : IsPrimXFeasible A ca L U b xStar)
    (hmin : ∀ x', IsPrimXFeasible A ca L U b x' → primObj Q q xStar ≤ primObj Q q x') :
    primXOptimalVal Q q A ca L U b = primObj Q q xStar := by
  refine le_antisymm (primXOptimalVal_le_of_xFeasible hb hxStar) ?_
  refine le_csInf ⟨primObj Q q xStar, xStar, hxStar, rfl⟩ ?_
  rintro v ⟨x', hx', rfl⟩
  exact hmin x' hx'

/-- When `Q` is positive definite, `b` is binary, and the continuous slice for `b` is nonempty,
`primXOptimalVal Q q A ca L U b` equals the objective of the unique QP minimizer. -/
theorem primXOptimalVal_eq_of_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (q : ι → ℝ)
    (A : Matrix κa ι ℝ) (ca : κa → ℝ) (L U : Matrix ι ι ℝ) {b : ι → ℝ}
    (hb : IsBinaryVec b) (hfeas : ∃ x, IsPrimXFeasible A ca L U b x) :
    ∃! xStar, IsPrimXFeasible A ca L U b xStar ∧
      primXOptimalVal Q q A ca L U b = primObj Q q xStar := by
  obtain ⟨xStar, ⟨hxStar, hmin⟩, huniq⟩ :=
    existsUnique_isMinOn_primX_of_posDef hQ q A ca L U b hfeas
  refine ⟨xStar, ⟨hxStar, primXOptimalVal_eq_of_unique hb hxStar hmin⟩, ?_⟩
  rintro x ⟨hx, heq⟩
  apply huniq
  refine ⟨hx, fun x' hx' ↦ ?_⟩
  rw [← heq]
  exact primXOptimalVal_le_of_xFeasible hb hx'

/-- Any binary vector `b` satisfying `B *ᵥ b = cb` with nonempty continuous slice has fitness
`primXOptimalVal Q q A ca L U b` bounded below by `primOptimalVal Q q A ca L U B cb`. -/
theorem primOptimalVal_le_primXOptimalVal {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ}
    {ca : κa → ℝ} {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ} {b : ι → ℝ}
    (hb : IsBinaryVec b) (hBb : B *ᵥ b = cb) (hfeas : ∃ x, IsPrimXFeasible A ca L U b x) :
    primOptimalVal Q q A ca L U B cb ≤ primXOptimalVal Q q A ca L U b := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  refine le_csInf ⟨primObj Q q x₀, x₀, hx₀, rfl⟩ ?_
  rintro v ⟨x, hx, rfl⟩
  exact primOptimalVal_le_of_feasible (isPrimFeasible_iff_xFeasible.mpr ⟨hx, hBb, hb⟩)

end FixedBinaryFitness

/-! ### Binary Gap and Metric Properties -/

section BinaryGap

variable {ι : Type*}

/-- Coordinatewise difference vector $\mathbf{g} = \mathbf{b}^{\mathrm{Relaxed}} -
\mathbf{b}^{\mathrm{Ref}}$ between a candidate binary vector and a reference binary vector. -/
def binaryDiffVec (bRelax bRef : ι → ℝ) : ι → ℝ := bRelax - bRef

lemma binaryDiffVec_def (bRelax bRef : ι → ℝ) : binaryDiffVec bRelax bRef = bRelax - bRef := rfl

@[simp, grind =] lemma binaryDiffVec_apply (bRelax bRef : ι → ℝ) (i : ι) :
    binaryDiffVec bRelax bRef i = bRelax i - bRef i := rfl

/-- Binary gap $g = \frac{1}{2} \sum_i |b^{\mathrm{Relaxed}}_i - b^{\mathrm{Ref}}_i|$ measuring
the half-$\ell_1$ discrepancy between two binary vectors. -/
noncomputable def binaryGap [Fintype ι] (bRelax bRef : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, |bRelax i - bRef i|

lemma binaryGap_def [Fintype ι] (bRelax bRef : ι → ℝ) :
    binaryGap bRelax bRef = (1 / 2 : ℝ) * ∑ i : ι, |bRelax i - bRef i| := rfl

@[simp, grind =] lemma binaryGap_apply [Fintype ι] (bRelax bRef : ι → ℝ) :
    binaryGap bRelax bRef = (1 / 2 : ℝ) * ∑ i : ι, |bRelax i - bRef i| := rfl

/-- Expression of `binaryGap` in terms of the $\ell_1$-norm of `binaryDiffVec`. -/
theorem binaryGap_eq_half_sum_abs_diffVec [Fintype ι] (bRelax bRef : ι → ℝ) :
    binaryGap bRelax bRef = (1 / 2 : ℝ) * ∑ i : ι, |binaryDiffVec bRelax bRef i| := rfl

/-- The binary gap is always nonnegative. -/
theorem binaryGap_nonneg [Fintype ι] (bRelax bRef : ι → ℝ) :
    0 ≤ binaryGap bRelax bRef := by
  rw [binaryGap_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- The binary gap of a vector with itself is zero. -/
theorem binaryGap_self [Fintype ι] (b : ι → ℝ) :
    binaryGap b b = 0 := by
  simp [binaryGap_apply]

/-- Symmetry of the binary gap. -/
theorem binaryGap_comm [Fintype ι] (b₁ b₂ : ι → ℝ) :
    binaryGap b₁ b₂ = binaryGap b₂ b₁ := by
  simp only [binaryGap_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (b₁ i) (b₂ i)

/-- Identity of indiscernibles: `binaryGap b₁ b₂ = 0` if and only if `b₁ = b₂`. -/
theorem binaryGap_eq_zero_iff [Fintype ι] (b₁ b₂ : ι → ℝ) :
    binaryGap b₁ b₂ = 0 ↔ b₁ = b₂ := by
  rw [binaryGap_apply, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [hhalf, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero, funext_iff]

/-- Triangle inequality for the binary gap. -/
theorem binaryGap_triangle [Fintype ι] (b₁ b₂ b₃ : ι → ℝ) :
    binaryGap b₁ b₃ ≤ binaryGap b₁ b₂ + binaryGap b₂ b₃ := by
  simp only [binaryGap_apply, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
  exact abs_sub_le (b₁ i) (b₂ i) (b₃ i)

/-- Exact subset-difference formula for the binary gap between two finset indicator vectors. -/
theorem binaryGap_finsetIndicator [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    binaryGap (finsetIndicator S) (finsetIndicator T) =
      ((S \ T).card + (T \ S).card : ℝ) / 2 := by
  rw [binaryGap_apply]
  have hterm : ∀ i : ι,
      |finsetIndicator S i - finsetIndicator T i| =
        (if i ∈ S \ T then (1 : ℝ) else 0) + (if i ∈ T \ S then (1 : ℝ) else 0) := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      simp [finsetIndicator_apply, Finset.mem_sdiff, hS, hT]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  ring

/-- Between two subsets `S` and `T` of equal cardinality, the binary gap equals the integer
difference count `(S \ T).card`. -/
theorem binaryGap_finsetIndicator_of_eq_card [Fintype ι] [DecidableEq ι] {S T : Finset ι}
    (hcard : S.card = T.card) :
    binaryGap (finsetIndicator S) (finsetIndicator T) = ((S \ T).card : ℝ) := by
  rw [binaryGap_finsetIndicator]
  have hdiff : (T \ S).card = (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  rw [hdiff]
  ring

/-- For equal-cardinality subsets `S` and `T`, the binary gap is bounded above by `S.card`. -/
theorem binaryGap_finsetIndicator_le_card [Fintype ι] [DecidableEq ι] {S T : Finset ι}
    (hcard : S.card = T.card) :
    binaryGap (finsetIndicator S) (finsetIndicator T) ≤ (S.card : ℝ) := by
  rw [binaryGap_finsetIndicator_of_eq_card hcard]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

end BinaryGap

/-! ### Genetic Algorithm Stopping Criterion and Cardinality-Preserving Crossover -/

section GeneticAlgorithm

/-- Relative fitness spread ratio $(\max f - \min f) / \min f$ over a nonempty finite pool of
fitness values. -/
noncomputable def gaFitnessSpreadRatio (vals : Finset ℝ) (hne : vals.Nonempty) : ℝ :=
  (vals.max' hne - vals.min' hne) / vals.min' hne

lemma gaFitnessSpreadRatio_def (vals : Finset ℝ) (hne : vals.Nonempty) :
    gaFitnessSpreadRatio vals hne = (vals.max' hne - vals.min' hne) / vals.min' hne := rfl

@[simp, grind =] lemma gaFitnessSpreadRatio_apply (vals : Finset ℝ) (hne : vals.Nonempty) :
    gaFitnessSpreadRatio vals hne = (vals.max' hne - vals.min' hne) / vals.min' hne := rfl

/-- Genetic Algorithm stopping criterion $l \ge \mathrm{gaFitnessSpreadRatio}(\mathrm{vals})$. -/
def SatisfiesGAStopCriterion (l : ℝ) (vals : Finset ℝ) (hne : vals.Nonempty) : Prop :=
  gaFitnessSpreadRatio vals hne ≤ l

lemma satisfiesGAStopCriterion_def (l : ℝ) (vals : Finset ℝ) (hne : vals.Nonempty) :
    SatisfiesGAStopCriterion l vals hne = (gaFitnessSpreadRatio vals hne ≤ l) := rfl

@[simp, grind =] lemma satisfiesGAStopCriterion_iff {l : ℝ} {vals : Finset ℝ}
    {hne : vals.Nonempty} :
    SatisfiesGAStopCriterion l vals hne ↔ gaFitnessSpreadRatio vals hne ≤ l := Iff.rfl

/-- Whenever the minimum pool fitness is strictly positive, the fitness spread ratio is
nonnegative. -/
theorem gaFitnessSpreadRatio_nonneg {vals : Finset ℝ} (hne : vals.Nonempty)
    (hmin : 0 < vals.min' hne) :
    0 ≤ gaFitnessSpreadRatio vals hne := by
  rw [gaFitnessSpreadRatio_apply]
  have hle : vals.min' hne ≤ vals.max' hne := Finset.le_max' vals _ (vals.min'_mem hne)
  exact div_nonneg (sub_nonneg.mpr hle) hmin.le

/-- Any two finite subsets `F` and `M` of equal cardinality satisfy
`(F \ M).card = (M \ F).card`. -/
theorem card_sdiff_eq_of_eq_card {ι : Type*} [DecidableEq ι] {F M : Finset ι}
    (hcard : F.card = M.card) :
    (F \ M).card = (M \ F).card := by
  have h1 := Finset.card_sdiff_add_card_inter F M
  have h2 := Finset.card_sdiff_add_card_inter M F
  rw [Finset.inter_comm] at h2
  omega

/-- The symmetric difference of two equal-cardinality finite subsets `F` and `M` has even
cardinality `2 * (F \ M).card`. -/
theorem card_symmDiff_eq_two_mul_of_eq_card {ι : Type*} [DecidableEq ι] {F M : Finset ι}
    (hcard : F.card = M.card) :
    (symmDiff F M).card = 2 * (F \ M).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    card_sdiff_eq_of_eq_card hcard, two_mul]

/-- Genetic Algorithm crossover support set `(F ∩ M) ∪ D`, retaining common parent elements `F ∩ M`
and adjoining a chosen subset `D` from the symmetric difference. -/
def gaCrossoverSet {ι : Type*} [DecidableEq ι] (F M D : Finset ι) : Finset ι :=
  (F ∩ M) ∪ D

lemma gaCrossoverSet_def {ι : Type*} [DecidableEq ι] (F M D : Finset ι) :
    gaCrossoverSet F M D = (F ∩ M) ∪ D := rfl

@[simp, grind =] lemma gaCrossoverSet_apply {ι : Type*} [DecidableEq ι] (F M D : Finset ι) :
    gaCrossoverSet F M D = (F ∩ M) ∪ D := rfl

/-- Cardinality preservation and support inclusions for Genetic Algorithm crossover. -/
theorem gaCrossoverSet_card {ι : Type*} [DecidableEq ι] {F M D : Finset ι} {k : ℕ}
    (hF : F.card = k) (hM : M.card = k) (hD_sub : D ⊆ symmDiff F M)
    (hD_card : D.card = (F \ M).card) :
    (gaCrossoverSet F M D).card = k ∧
      F ∩ M ⊆ gaCrossoverSet F M D ∧
      gaCrossoverSet F M D ⊆ F ∪ M := by
  have hdisj : Disjoint (F ∩ M) D := by
    refine Finset.disjoint_left.mpr fun x hxInter hxD ↦ ?_
    have hxSymm := hD_sub hxD
    rw [Finset.mem_symmDiff] at hxSymm
    rw [Finset.mem_inter] at hxInter
    tauto
  have hdiff_eq : (F \ M).card = (M \ F).card := card_sdiff_eq_of_eq_card (hF.trans hM.symm)
  have hsum : (F ∩ M).card + (M \ F).card = k := by
    have h2 := Finset.card_sdiff_add_card_inter M F
    rw [Finset.inter_comm] at h2
    omega
  refine ⟨?_, Finset.subset_union_left, ?_⟩
  · rw [gaCrossoverSet_apply, Finset.card_union_of_disjoint hdisj, hD_card, hdiff_eq, hsum]
  · rw [gaCrossoverSet_apply]
    refine Finset.union_subset (Finset.inter_subset_left.trans Finset.subset_union_left) ?_
    exact hD_sub.trans Finset.symmDiff_subset_union

end GeneticAlgorithm

/-! ### Swap Mutation and 1-Swap Neighborhood Search -/

section NeighborhoodSearch

variable {ι : Type*}

/-- Swap the coordinates `i` and `j` of a vector `b : ι → ℝ`. -/
def swapBinaryVec [DecidableEq ι] (b : ι → ℝ) (i j : ι) : ι → ℝ :=
  fun r ↦ if r = i then b j else if r = j then b i else b r

lemma swapBinaryVec_def [DecidableEq ι] (b : ι → ℝ) (i j : ι) :
    swapBinaryVec b i j = fun r ↦ if r = i then b j else if r = j then b i else b r := rfl

@[simp, grind =] lemma swapBinaryVec_apply [DecidableEq ι] (b : ι → ℝ) (i j r : ι) :
    swapBinaryVec b i j r = if r = i then b j else if r = j then b i else b r := rfl

private lemma swapBinaryVec_eq_comp_swap [DecidableEq ι] (b : ι → ℝ) (i j : ι) :
    swapBinaryVec b i j = b ∘ Equiv.swap i j := by
  ext r
  by_cases hri : r = i
  · subst hri; simp [swapBinaryVec_apply]
  · by_cases hrj : r = j
    · subst hrj; simp [swapBinaryVec_apply, hri]
    · simp [swapBinaryVec_apply, hri, hrj, Equiv.swap_apply_of_ne_of_ne]

/-- Swapping an index with itself leaves `b` unchanged. -/
@[simp, grind =] theorem swapBinaryVec_self [DecidableEq ι] (b : ι → ℝ) (i : ι) :
    swapBinaryVec b i i = b := by
  ext r
  by_cases h : r = i <;> simp [swapBinaryVec_apply, h]

/-- Symmetry of coordinate swap in the swapped indices. -/
theorem swapBinaryVec_comm [DecidableEq ι] (b : ι → ℝ) (i j : ι) :
    swapBinaryVec b i j = swapBinaryVec b j i := by
  rw [swapBinaryVec_eq_comp_swap, swapBinaryVec_eq_comp_swap, Equiv.swap_comm]

/-- Swapping the same pair of coordinates twice restores `b`. -/
@[simp, grind =] theorem swapBinaryVec_swapBinaryVec [DecidableEq ι] (b : ι → ℝ) (i j : ι) :
    swapBinaryVec (swapBinaryVec b i j) i j = b := by
  ext r
  rw [swapBinaryVec_eq_comp_swap, swapBinaryVec_eq_comp_swap]
  simp

/-- Coordinate swap preserves binarity. -/
theorem isBinaryVec_swapBinaryVec [DecidableEq ι] {b : ι → ℝ} (hb : IsBinaryVec b) (i j : ι) :
    IsBinaryVec (swapBinaryVec b i j) := by
  rw [swapBinaryVec_eq_comp_swap]
  exact fun r ↦ hb (Equiv.swap i j r)

/-- Coordinate swap preserves the total coordinate sum $\sum_r b_r$. -/
theorem sum_swapBinaryVec [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (i j : ι) :
    ∑ r : ι, swapBinaryVec b i j r = ∑ r : ι, b r := by
  rw [swapBinaryVec_eq_comp_swap]
  exact Equiv.sum_comp (Equiv.swap i j) b

/-- Swapping an active coordinate (`b i = 1`) with an inactive coordinate (`b j = 0`) produces a
vector at binary gap `1` from `b`. -/
theorem binaryGap_swapBinaryVec_of_one_zero [Fintype ι] [DecidableEq ι] {b : ι → ℝ} {i j : ι}
    (hi : b i = 1) (hj : b j = 0) :
    binaryGap (swapBinaryVec b i j) b = 1 := by
  have hij : i ≠ j := by rintro rfl; linarith
  rw [binaryGap_apply]
  have hterm : ∀ r : ι,
      |swapBinaryVec b i j r - b r| =
        (if r = i then (1 : ℝ) else 0) + (if r = j then (1 : ℝ) else 0) := by
    intro r
    by_cases hri : r = i
    · subst hri; simp [swapBinaryVec_apply, hi, hj, hij]
    · by_cases hrj : r = j
      · subst hrj; simp [swapBinaryVec_apply, hi, hj, hri]
      · simp [swapBinaryVec_apply, hri, hrj]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- Two vectors `b` and `b'` are 1-swap neighbors if `b'` is obtained from `b` by swapping one
coordinate equal to `1` with one coordinate equal to `0`. -/
def IsOneSwapNeighbor [DecidableEq ι] (b b' : ι → ℝ) : Prop :=
  ∃ i j, b i = 1 ∧ b j = 0 ∧ b' = swapBinaryVec b i j

lemma isOneSwapNeighbor_def [DecidableEq ι] (b b' : ι → ℝ) :
    IsOneSwapNeighbor b b' = ∃ i j, b i = 1 ∧ b j = 0 ∧ b' = swapBinaryVec b i j := rfl

@[simp, grind =] lemma isOneSwapNeighbor_iff [DecidableEq ι] {b b' : ι → ℝ} :
    IsOneSwapNeighbor b b' ↔ ∃ i j, b i = 1 ∧ b j = 0 ∧ b' = swapBinaryVec b i j := Iff.rfl

/-- Symmetry of the 1-swap neighborhood relation. -/
theorem IsOneSwapNeighbor.symm [DecidableEq ι] {b b' : ι → ℝ}
    (h : IsOneSwapNeighbor b b') : IsOneSwapNeighbor b' b := by
  obtain ⟨i, j, hi, hj, rfl⟩ := h
  have hij : i ≠ j := by rintro rfl; linarith
  refine ⟨j, i, ?_, ?_, ?_⟩
  · simp [swapBinaryVec_apply, hij.symm, hi]
  · simp [swapBinaryVec_apply, hj]
  · rw [swapBinaryVec_comm, swapBinaryVec_swapBinaryVec]

/-- 1-swap neighbors of a binary vector remain binary. -/
theorem IsOneSwapNeighbor.isBinaryVec [DecidableEq ι] {b b' : ι → ℝ}
    (h : IsOneSwapNeighbor b b') (hb : IsBinaryVec b) : IsBinaryVec b' := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  exact isBinaryVec_swapBinaryVec hb i j

/-- 1-swap neighbors preserve the coordinate sum (asset cardinality). -/
theorem IsOneSwapNeighbor.sum_eq [Fintype ι] [DecidableEq ι] {b b' : ι → ℝ}
    (h : IsOneSwapNeighbor b b') : ∑ r : ι, b' r = ∑ r : ι, b r := by
  obtain ⟨i, j, _, _, rfl⟩ := h
  exact sum_swapBinaryVec b i j

/-- 1-swap neighbors are at binary gap `1` from each other. -/
theorem IsOneSwapNeighbor.binaryGap_eq_one [Fintype ι] [DecidableEq ι] {b b' : ι → ℝ}
    (h : IsOneSwapNeighbor b b') : binaryGap b' b = 1 := by
  obtain ⟨i, j, hi, hj, rfl⟩ := h
  exact binaryGap_swapBinaryVec_of_one_zero hi hj

/-- Along any improving 1-swap neighborhood search sequence `seq` of length `m`, fitness is
strictly decreasing in step index (`a < b ≤ m → f (seq b) < f (seq a)`). -/
theorem neighborhoodSearch_strictAnti [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (seq : ℕ → (ι → ℝ)) (m : ℕ)
    (hstep : ∀ t < m, IsOneSwapNeighbor (seq t) (seq (t + 1)) ∧ f (seq (t + 1)) < f (seq t)) :
    ∀ ⦃a b : ℕ⦄, a < b → b ≤ m → f (seq b) < f (seq a) := by
  intro a b hab hbm
  induction b with
  | zero => omega
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_le hbm
    have hstep_k : f (seq (k + 1)) < f (seq k) := (hstep k hk_lt).2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact hstep_k.trans (ih hlt hk_lt.le)
    · exact hstep_k

/-- Any improving 1-swap neighborhood search trajectory visits pairwise distinct vectors. -/
theorem neighborhoodSearch_injective [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (seq : ℕ → (ι → ℝ)) (m : ℕ)
    (hstep : ∀ t < m, IsOneSwapNeighbor (seq t) (seq (t + 1)) ∧ f (seq (t + 1)) < f (seq t)) :
    Function.Injective (fun k : Fin (m + 1) ↦ seq k.1) := by
  intro a b heq
  dsimp only at heq
  rcases lt_trichotomy a.1 b.1 with hlt | heq' | hgt
  · have hlt_f := neighborhoodSearch_strictAnti f seq m hstep hlt (Nat.le_of_lt_succ b.2)
    rw [heq] at hlt_f
    exact False.elim (lt_irrefl _ hlt_f)
  · exact Fin.ext heq'
  · have hgt_f := neighborhoodSearch_strictAnti f seq m hstep hgt (Nat.le_of_lt_succ a.2)
    rw [heq] at hgt_f
    exact False.elim (lt_irrefl _ hgt_f)

/-- Combined monotone descent and non-cycling guarantee for iterative 1-swap neighborhood search:
for `0 < m`, `f (seq m) < f (seq 0)` and the `m + 1` iterates are pairwise distinct. -/
theorem neighborhoodSearch_descent [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (seq : ℕ → (ι → ℝ)) (m : ℕ)
    (hstep : ∀ t < m, IsOneSwapNeighbor (seq t) (seq (t + 1)) ∧ f (seq (t + 1)) < f (seq t)) :
    (0 < m → f (seq m) < f (seq 0)) ∧
      Function.Injective (fun k : Fin (m + 1) ↦ seq k.1) :=
  ⟨fun hm ↦ neighborhoodSearch_strictAnti f seq m hstep hm le_rfl,
    neighborhoodSearch_injective f seq m hstep⟩

end NeighborhoodSearch

/-! ### Relative Objective Gap -/

section ObjectiveGap

/-- Relative objective gap $g^A = (obj^A - obj^{\mathrm{Ref}}) / obj^{\mathrm{Ref}}$ comparing a
candidate model objective `objModel` against a reference objective `objRef`. -/
noncomputable def objectiveGap (objModel objRef : ℝ) : ℝ := (objModel - objRef) / objRef

lemma objectiveGap_def (objModel objRef : ℝ) :
    objectiveGap objModel objRef = (objModel - objRef) / objRef := rfl

@[simp, grind =] lemma objectiveGap_apply (objModel objRef : ℝ) :
    objectiveGap objModel objRef = (objModel - objRef) / objRef := rfl

/-- Zero relative objective gap when the model objective equals a nonzero reference objective. -/
theorem objectiveGap_self {objRef : ℝ} (hne : objRef ≠ 0) :
    objectiveGap objRef objRef = 0 := by
  calc
    objectiveGap objRef objRef = (0 * objRef) / objRef := by
      rw [objectiveGap_apply]
      ring
    _ = 0 := mul_div_cancel_right₀ 0 hne

/-- Nonnegativity of the relative objective gap when `0 < objRef` and `objRef ≤ objModel`. -/
theorem objectiveGap_nonneg_of_le {objModel objRef : ℝ} (href : 0 < objRef)
    (hle : objRef ≤ objModel) :
    0 ≤ objectiveGap objModel objRef :=
  div_nonneg (sub_nonneg.mpr hle) href.le

/-- Monotonicity of the relative objective gap in the candidate objective when `0 < objRef`. -/
theorem objectiveGap_mono {obj₁ obj₂ objRef : ℝ} (href : 0 < objRef) (hle : obj₁ ≤ obj₂) :
    objectiveGap obj₁ objRef ≤ objectiveGap obj₂ objRef :=
  div_le_div_of_nonneg_right (sub_le_sub_right hle objRef) href.le

/-- Nonnegativity of the fixed-binary QP relative objective gap against a true global `(Prim)`
optimum `(xStar, bStar)` with strictly positive optimal objective value.

Note: Negative objective gaps reported empirically against a time-limited solver correspond to
feasible solutions outperforming a suboptimal solver incumbent rather than a true global optimum. -/
theorem objectiveGap_primX_nonneg {ι κa κb : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κa ι ℝ} {ca : κa → ℝ}
    {L U : Matrix ι ι ℝ} {B : Matrix κb ι ℝ} {cb : κb → ℝ}
    {xStar bStar x b : ι → ℝ}
    (hopt : IsPrimOptimal Q q A ca L U B cb xStar bStar)
    (href : 0 < primObj Q q xStar)
    (hfeas : IsPrimFeasible A ca L U B cb x b) :
    0 ≤ objectiveGap (primXOptimalVal Q q A ca L U b) (primObj Q q xStar) := by
  refine objectiveGap_nonneg_of_le href ?_
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, IsPrimXFeasible A ca L U b x₀ := ⟨x, hfeas.xFeasible⟩
  refine le_csInf ⟨primObj Q q x₀, x₀, hx₀, rfl⟩ ?_
  rintro v ⟨x', hx', rfl⟩
  exact hopt.le_of_feasible
    (isPrimFeasible_iff_xFeasible.mpr ⟨hx', hfeas.mulVec_b_eq, hfeas.binary⟩)

end ObjectiveGap

end Papers.arxiv_2602_00429
