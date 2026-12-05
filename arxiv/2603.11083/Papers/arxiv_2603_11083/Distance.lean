module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kuznetsov, "Probabilistic
   Disjunctive Normal Forms in Temporal Logic and Automata Theory", arXiv:2603.11083 (v1),
   https://arxiv.org/abs/2603.11083v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2603_11083.Basic
public import Papers.arxiv_2603_11083.Measure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Hamming Metric, Distance Generating Function, Moments, and Applications

Formalizes the weighted Hamming metric on the space $\mathcal{V}(m, n)$ of deterministic
venjunctions, the probability generating function (PGF) and exact closed-ball probability law
under $\mu_\Xi$, the exact expectation and variance of the distance variable, and the paper's
worked examples on narrative hypothesis generation, sensor distance distributions, and uncertain
threshold control systems. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11083.literalWeight` and `Papers.arxiv_2603_11083.venjunctionDist`:
  pairwise literal misalignment weight $w(a, b) \in \{0, 1, 2\}$ and weighted Hamming distance
  $d(v, v') \in \{0, \dots, 2nm\}$ equipping `Venjunction m n` with a `MetricSpace` structure.
- `Papers.arxiv_2603_11083.localDistProb` and `Papers.arxiv_2603_11083.distancePGF`:
  positional distance probabilities $p_{ij}^{(0)}, p_{ij}^{(1)}, p_{ij}^{(2)}$ and the
  probability generating polynomial $G(t) \in \mathbb{R}[t]$.
- `Papers.arxiv_2603_11083.pgf_coeff_eq_prob_dist_eq` and
  `Papers.arxiv_2603_11083.prob_venjunctionDist_le_eq_sum_pgf_coeff`: exact sphere and
  closed-ball probabilities $\mathbb{P}_\Xi\{d(v, v') = k\} = c_k$ and
  $\mathbb{P}_\Xi\{d(v, v') \le \varrho\} = \sum_{k=0}^\varrho c_k$.
- `Papers.arxiv_2603_11083.meanDistance`, `Papers.arxiv_2603_11083.varianceDistance`,
  `Papers.arxiv_2603_11083.expectation_venjunctionDist_eq`, and
  `Papers.arxiv_2603_11083.variance_venjunctionDist_eq`: exact mean $\mu_S$ and variance
  $\sigma_S^2$ of $S = d(v, v')$ under $\mu_\Xi$.
- `Papers.arxiv_2603_11083.sovietWeightFamily`, `Papers.arxiv_2603_11083.sovietPDNF`,
  `Papers.arxiv_2603_11083.sovietStory_ivan_oral_imprisoned_prob`,
  `Papers.arxiv_2603_11083.exampleDistWeightFamily`,
  `Papers.arxiv_2603_11083.uniformSensorProb`, and
  `Papers.arxiv_2603_11083.sensorWeightFamily`: formal verification of the worked examples.

## Source correspondence

In `author220226.tex` (`arXiv:2603.11083v1`):
- Appendix E (`\label{app:close}`, lines 750–768):
  `literalWeight`, `venjunctionDist`, `instMetricSpaceVenjunction`, `venjunctionDist_le_two_mul`.
- Appendix E, Table 1 and Theorem 4 (lines 769–825):
  `localDistProb`, `distancePGF`, `pgf_coeff_eq_prob_dist_eq`,
  `prob_venjunctionDist_le_eq_sum_pgf_coeff`, `pdnfMeasure_closedBall`.
- Appendix E, normal-approximation moments (lines 836–846):
  `meanDistance`, `varianceDistance`, `expectation_venjunctionDist_eq`,
  `variance_venjunctionDist_eq`.
- Appendix E, Worked Example (lines 852–918):
  `exampleDistWeightFamily`, `exampleTargetVenjunction`, `exampleDist_pgf_coeffs`,
  `exampleDist_cumulative_probs`, `exampleDist_mean`, `exampleDist_variance`.
- Section 4, Worked Example "A Soviet Story" (lines 284–322, Figure 1 `\label{fig:llp}`):
  `sovietWeightFamily`, `sovietPDNF`, `sovietStory_ivan_oral_imprisoned_prob`.
- Appendix F, Worked Example "A simple control system with uncertainty" (`\label{app:samples}`,
  `\label{eq:FFun01}`–`\label{eq:FFun03}`, lines 921–1008):
  `uniformSensorProb`, `uniformSensorProb_nonneg`, `uniformSensorProb_sum_eq_one`,
  `sensorWeightFamily`, `sensorWeightFamily_monotone_pos`, `sensorWeightFamily_antitone_neg`,
  `sensorWeightFamily_safety_margin_iff`.

## Formalization Notes

- In Table 1 (`\label{tab:weights}`, line 789), the first column header is printed as $v_{ij}$
  whereas the caption and surrounding text (lines 769–783 and the worked example on lines
  858–870) specify that the rows are indexed by the fixed target literal $v'_{ij}$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_11083

/-! ### 1. Weighted Hamming Metric on Deterministic Venjunctions -/

/-- Pairwise misalignment weight $w(a, b) \in \{0, 1, 2\}$ between two literal realizations:
$0$ when $a = b$, $1$ when one literal is `absent` and the other is `pos` or `neg`, and $2$
when one is `pos` and the other is `neg`. -/
def literalWeight : Literal → Literal → ℕ
  | .neg, .neg => 0
  | .absent, .absent => 0
  | .pos, .pos => 0
  | .absent, .pos => 1
  | .absent, .neg => 1
  | .pos, .absent => 1
  | .neg, .absent => 1
  | .pos, .neg => 2
  | .neg, .pos => 2

/-- The literal weight $w(a, b)$ agrees with the absolute difference $|a - b|$ of integer codes
in $\{-1, 0, 1\}$. -/
theorem literalWeight_eq_natAbs_sub (a b : Literal) :
    literalWeight a b = (a.toInt - b.toInt).natAbs := by
  cases a <;> cases b <;> rfl

/-- Zero self-distance $w(a, a) = 0$ on literals. -/
@[simp] theorem literalWeight_self (a : Literal) : literalWeight a a = 0 := by
  cases a <;> rfl

/-- Symmetry $w(a, b) = w(b, a)$ of the literal weight. -/
theorem literalWeight_comm (a b : Literal) : literalWeight a b = literalWeight b a := by
  cases a <;> cases b <;> rfl

/-- Positivity characterization $w(a, b) = 0 \iff a = b$. -/
@[simp] theorem literalWeight_eq_zero_iff {a b : Literal} :
    literalWeight a b = 0 ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Triangle inequality $w(a, c) \le w(a, b) + w(b, c)$ on literals. -/
theorem literalWeight_triangle (a b c : Literal) :
    literalWeight a c ≤ literalWeight a b + literalWeight b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Upper bound $w(a, b) \le 2$ on literal misalignment weight. -/
theorem literalWeight_le_two (a b : Literal) : literalWeight a b ≤ 2 := by
  cases a <;> cases b <;> decide

/-- Weighted Hamming distance $d(v, v') = \sum_{i=1}^n \sum_{j=1}^m w(v_{ij}, v'_{ij})$ on
$\mathcal{V}(m, n)$. -/
def venjunctionDist {m n : ℕ} (v v' : Venjunction m n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin m, literalWeight (v i j) (v' i j)

/-- Definitional unfolding of `venjunctionDist`. -/
theorem venjunctionDist_def {m n : ℕ} (v v' : Venjunction m n) :
    venjunctionDist v v' = ∑ i : Fin n, ∑ j : Fin m, literalWeight (v i j) (v' i j) := rfl

/-- Zero self-distance $d(v, v) = 0$ for venjunctions. -/
@[simp] theorem venjunctionDist_self {m n : ℕ} (v : Venjunction m n) :
    venjunctionDist v v = 0 := by
  simp [venjunctionDist_def]

/-- Symmetry $d(v, v') = d(v', v)$ of the weighted Hamming distance. -/
theorem venjunctionDist_comm {m n : ℕ} (v v' : Venjunction m n) :
    venjunctionDist v v' = venjunctionDist v' v :=
  Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ literalWeight_comm (v i j) (v' i j)

/-- Identity of indiscernibles $d(v, v') = 0 \iff v = v'$ on $\mathcal{V}(m, n)$. -/
@[simp] theorem venjunctionDist_eq_zero_iff {m n : ℕ} {v v' : Venjunction m n} :
    venjunctionDist v v' = 0 ↔ v = v' := by
  constructor
  · intro h
    rw [venjunctionDist_def, Finset.sum_eq_zero_iff] at h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff] at hi
    exact literalWeight_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · rintro rfl
    exact venjunctionDist_self v

/-- Triangle inequality $d(u, w) \le d(u, v) + d(v, w)$ on $\mathcal{V}(m, n)$. -/
theorem venjunctionDist_triangle {m n : ℕ} (u v w : Venjunction m n) :
    venjunctionDist u w ≤ venjunctionDist u v + venjunctionDist v w := by
  rw [venjunctionDist_def, venjunctionDist_def, venjunctionDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ literalWeight_triangle (u i j) (v i j) (w i j)

/-- The weighted Hamming distance on $\mathcal{V}(m, n)$ takes integer values at most $2nm$. -/
theorem venjunctionDist_le_two_mul {m n : ℕ} (v v' : Venjunction m n) :
    venjunctionDist v v' ≤ 2 * n * m := by
  calc venjunctionDist v v'
      ≤ ∑ _i : Fin n, ∑ _j : Fin m, 2 :=
        Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ literalWeight_le_two (v i j) (v' i j)
    _ = n * (m * 2) := by simp
    _ = 2 * n * m := by ring

/-- Metric space structure on `Venjunction m n` induced by the weighted Hamming distance. -/
noncomputable instance instMetricSpaceVenjunction {m n : ℕ} :
    MetricSpace (Venjunction m n) where
  dist v v' := (venjunctionDist v v' : ℝ)
  dist_self v := by simp
  dist_comm v v' := by exact_mod_cast venjunctionDist_comm v v'
  dist_triangle u v w := by exact_mod_cast venjunctionDist_triangle u v w
  edist_dist v v' := (ENNReal.ofReal_eq_coe_nnreal (Nat.cast_nonneg _)).symm
  eq_of_dist_eq_zero {v v'} h :=
    venjunctionDist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h)

/-- Real metric distance on `Venjunction m n` equals the cast of `venjunctionDist`. -/
theorem dist_venjunction_eq {m n : ℕ} (v v' : Venjunction m n) :
    dist v v' = (venjunctionDist v v' : ℝ) := rfl

/-! ### 2. Probability Generating Function and Exact Ball Probabilities -/

section DistancePGF

variable {m n : ℕ}

/-- Positional distance probability $p_{ij}^{(k)} = \mathbb{P}_\Xi\{w(v_{ij}, v'_{ij}) = k\}$ for
$k \in \{0, 1, 2\}$ relative to a fixed target venjunction $v'$. -/
def localDistProb (F : ParametricWeightFamily m) (Z : PDNF m n) (v' : Venjunction m n)
    (i : Fin n) (j : Fin m) (k : Fin 3) : ℝ :=
  match v' i j, k.1 with
  | .pos, 0 => F.prob .pos j (Z.weights i j)
  | .pos, 1 => F.prob .absent j (Z.weights i j)
  | .pos, _ => F.prob .neg j (Z.weights i j)
  | .neg, 0 => F.prob .neg j (Z.weights i j)
  | .neg, 1 => F.prob .absent j (Z.weights i j)
  | .neg, _ => F.prob .pos j (Z.weights i j)
  | .absent, 0 => F.prob .absent j (Z.weights i j)
  | .absent, 1 => F.prob .pos j (Z.weights i j) + F.prob .neg j (Z.weights i j)
  | .absent, _ => 0

/-- Nonnegativity of local distance probabilities $p_{ij}^{(k)} \ge 0$. -/
theorem localDistProb_nonneg (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (i : Fin n) (j : Fin m) (k : Fin 3) :
    0 ≤ localDistProb F Z v' i j k := by
  fin_cases k <;> cases h : v' i j <;> simp only [localDistProb, h]
  all_goals
    first
    | exact F.nonneg _ _ _
    | exact add_nonneg (F.nonneg _ _ _) (F.nonneg _ _ _)
    | norm_num

/-- Normalization $p_{ij}^{(0)} + p_{ij}^{(1)} + p_{ij}^{(2)} = 1$ at every position $(i, j)$. -/
@[simp] theorem localDistProb_sum_eq_one (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (i : Fin n) (j : Fin m) :
    ∑ k : Fin 3, localDistProb F Z v' i j k = 1 := by
  rw [Fin.sum_univ_three]
  cases h : v' i j <;>
    simp only [localDistProb, h, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    linarith [F.sum_eq_one j (Z.weights i j)]

/-- Probability generating polynomial
$G(t) = \prod_{i=1}^n \prod_{j=1}^m (p_{ij}^{(0)} + p_{ij}^{(1)} t + p_{ij}^{(2)} t^2)$
of the distance $d(v, v')$ under $\mu_\Xi$. -/
noncomputable def distancePGF (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) : Polynomial ℝ :=
  ∏ i : Fin n, ∏ j : Fin m,
    (Polynomial.C (localDistProb F Z v' i j 0) +
      Polynomial.C (localDistProb F Z v' i j 1) * Polynomial.X +
      Polynomial.C (localDistProb F Z v' i j 2) * Polynomial.X ^ 2)

/-- Definitional unfolding of `distancePGF`. -/
theorem distancePGF_def (F : ParametricWeightFamily m) (Z : PDNF m n) (v' : Venjunction m n) :
    distancePGF F Z v' =
      ∏ i : Fin n, ∏ j : Fin m,
        (Polynomial.C (localDistProb F Z v' i j 0) +
          Polynomial.C (localDistProb F Z v' i j 1) * Polynomial.X +
          Polynomial.C (localDistProb F Z v' i j 2) * Polynomial.X ^ 2) := rfl

private lemma localPGF_eq_sum_literal (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (i : Fin n) (j : Fin m) :
    Polynomial.C (localDistProb F Z v' i j 0) +
      Polynomial.C (localDistProb F Z v' i j 1) * Polynomial.X +
      Polynomial.C (localDistProb F Z v' i j 2) * Polynomial.X ^ 2 =
    ∑ ℓ : Literal,
      Polynomial.C (F.prob ℓ j (Z.weights i j)) *
        Polynomial.X ^ literalWeight ℓ (v' i j) := by
  rw [Literal.sum_literal]
  cases h : v' i j <;>
    simp only [localDistProb, h, Fin.val_zero, Fin.val_one, Fin.val_two, literalWeight,
      pow_zero, pow_one, mul_one, map_add, map_zero, zero_mul, add_zero] <;>
    ring

private lemma prod_sum_venjunction {R : Type*} [CommSemiring R]
    (h : Fin n → Fin m → Literal → R) :
    (∏ i : Fin n, ∏ j : Fin m, ∑ ℓ : Literal, h i j ℓ) =
      ∑ v : Venjunction m n, ∏ i : Fin n, ∏ j : Fin m, h i j (v i j) := by
  have hinner : ∀ i : Fin n,
      (∏ j : Fin m, ∑ ℓ : Literal, h i j ℓ) =
        ∑ row : Fin m → Literal, ∏ j : Fin m, h i j (row j) :=
    fun i ↦ Fintype.prod_sum (f := fun (j : Fin m) (ℓ : Literal) ↦ h i j ℓ)
  simp_rw [hinner]
  exact Fintype.prod_sum (f := fun (i : Fin n) (row : Fin m → Literal) ↦
    ∏ j : Fin m, h i j (row j))

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Expansion of the generating polynomial $G(t)$ over all deterministic venjunctions
$\langle v \rangle \in \mathcal{V}(m, n)$. -/
theorem distancePGF_eq_sum_venjunction (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) :
    distancePGF F Z v' =
      ∑ v : Venjunction m n,
        Polynomial.C (pdnfPMF F Z v).toReal * Polynomial.X ^ venjunctionDist v v' := by
  rw [distancePGF_def]
  simp_rw [localPGF_eq_sum_literal]
  rw [prod_sum_venjunction]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hrow : ∀ i : Fin n,
      (∏ j : Fin m, Polynomial.C (F.prob (v i j) j (Z.weights i j)) *
          Polynomial.X ^ literalWeight (v i j) (v' i j)) =
        Polynomial.C (∏ j : Fin m, F.prob (v i j) j (Z.weights i j)) *
          Polynomial.X ^ (∑ j : Fin m, literalWeight (v i j) (v' i j)) := by
    intro i
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    pdnfPMF_apply_toReal, venjunctionDist_def]

/-- Exact formula for the $k$-th coefficient $c_k$ of $G(t)$ as the total probability mass of the
sphere $\{v \mid d(v, v') = k\}$. -/
theorem distancePGF_coeff (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (k : ℕ) :
    (distancePGF F Z v').coeff k =
      ∑ v : Venjunction m n,
        if venjunctionDist v v' = k then (pdnfPMF F Z v).toReal else 0 := by
  rw [distancePGF_eq_sum_venjunction, coeff_finset_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : venjunctionDist v v' = k
  · simp [hk]
  · have hk' : k ≠ venjunctionDist v v' := Ne.symm hk
    simp [hk, hk']

/-- Every coefficient $c_k$ of the distance PGF is nonnegative. -/
theorem distancePGF_coeff_nonneg (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (k : ℕ) :
    0 ≤ (distancePGF F Z v').coeff k := by
  rw [distancePGF_coeff]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Degree bound $\deg G(t) \le 2nm$ for the distance generating polynomial. -/
theorem distancePGF_natDegree_le (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) :
    (distancePGF F Z v').natDegree ≤ 2 * n * m := by
  rw [distancePGF_eq_sum_venjunction]
  refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ) _ fun v _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (venjunctionDist_le_two_mul v v')

private lemma measurableSet_venjunction (s : Set (Venjunction m n)) : MeasurableSet s :=
  s.toFinite.measurableSet

/-- Each coefficient $c_k$ of $G(t)$ equals the probability $\mathbb{P}_\Xi\{d(v, v') = k\}$
under `(pdnfPMF F Z).toMeasure`. -/
theorem pgf_coeff_eq_prob_dist_eq (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (k : ℕ) :
    (pdnfPMF F Z).toMeasure {v | venjunctionDist v v' = k} =
      ENNReal.ofReal ((distancePGF F Z v').coeff k) := by
  rw [PMF.toMeasure_apply (pdnfPMF F Z) (measurableSet_venjunction _), tsum_fintype,
    distancePGF_coeff, ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ by
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Set.indicator_apply]
  by_cases hv : venjunctionDist v v' = k
  · have hmem : v ∈ {u : Venjunction m n | venjunctionDist u v' = k} := hv
    simp only [hmem, hv, ↓reduceIte]
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top (pdnfPMF F Z) v)).symm
  · have hnmem : v ∉ {u : Venjunction m n | venjunctionDist u v' = k} := hv
    simp [hnmem, hv]

/-- Exact probability that a randomly generated venjunction lies within weighted Hamming distance
$\varrho$ of a target venjunction $v'$:
$\mathbb{P}_\Xi\{d(v, v') \le \varrho\} = \sum_{k=0}^\varrho c_k$. -/
theorem prob_venjunctionDist_le_eq_sum_pgf_coeff (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (ρ : ℕ) :
    (pdnfPMF F Z).toMeasure {v | venjunctionDist v v' ≤ ρ} =
      ENNReal.ofReal (∑ k ∈ Finset.range (ρ + 1), (distancePGF F Z v').coeff k) := by
  have hset : {v : Venjunction m n | venjunctionDist v v' ≤ ρ} =
      ⋃ k ∈ Finset.range (ρ + 1), {v : Venjunction m n | venjunctionDist v v' = k} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro h
      exact ⟨venjunctionDist v v', by omega, rfl⟩
    · rintro ⟨k, hk, heq⟩
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (ρ + 1)) : Set ℕ)
      (fun k ↦ {v : Venjunction m n | venjunctionDist v v' = k}) := by
    intro k₁ _ k₂ _ hne
    exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (hv₁.symm.trans hv₂)
  rw [hset, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_venjunction _)]
  simp_rw [pgf_coeff_eq_prob_dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ distancePGF_coeff_nonneg F Z v' k)]

/-- Closed-ball formulation of the exact distance distribution under `pdnfMeasure` in the metric
space `Venjunction m n`. -/
theorem pdnfMeasure_closedBall (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (ρ : ℕ) :
    pdnfMeasure F Z (Metric.closedBall v' (ρ : ℝ)) =
      ENNReal.ofReal (∑ k ∈ Finset.range (ρ + 1), (distancePGF F Z v').coeff k) := by
  have hball : Metric.closedBall v' (ρ : ℝ) = {v : Venjunction m n | venjunctionDist v v' ≤ ρ} := by
    ext v
    simp only [Metric.mem_closedBall, dist_venjunction_eq, Set.mem_ofPred_eq, Nat.cast_le]
  change (pdnfPMF F Z).toMeasure (Metric.closedBall v' (ρ : ℝ)) = _
  rw [hball, prob_venjunctionDist_le_eq_sum_pgf_coeff]

end DistancePGF

/-! ### 3. Mean and Variance of the Distance Variable -/

section Moments

variable {m n : ℕ}

/-- Theoretical mean distance
$\mu_S = \sum_{i=1}^n \sum_{j=1}^m (p_{ij}^{(1)} + 2 p_{ij}^{(2)})$. -/
def meanDistance (F : ParametricWeightFamily m) (Z : PDNF m n) (v' : Venjunction m n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m,
    (localDistProb F Z v' i j 1 + 2 * localDistProb F Z v' i j 2)

/-- Definitional unfolding of `meanDistance`. -/
theorem meanDistance_def (F : ParametricWeightFamily m) (Z : PDNF m n) (v' : Venjunction m n) :
    meanDistance F Z v' =
      ∑ i : Fin n, ∑ j : Fin m,
        (localDistProb F Z v' i j 1 + 2 * localDistProb F Z v' i j 2) := rfl

/-- Theoretical distance variance
$\sigma_S^2 = \sum_{i=1}^n \sum_{j=1}^m ((p_{ij}^{(1)} + 4 p_{ij}^{(2)}) -
(p_{ij}^{(1)} + 2 p_{ij}^{(2)})^2)$. -/
def varianceDistance (F : ParametricWeightFamily m) (Z : PDNF m n) (v' : Venjunction m n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m,
    ((localDistProb F Z v' i j 1 + 4 * localDistProb F Z v' i j 2) -
      (localDistProb F Z v' i j 1 + 2 * localDistProb F Z v' i j 2) ^ 2)

/-- Definitional unfolding of `varianceDistance`. -/
theorem varianceDistance_def (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) :
    varianceDistance F Z v' =
      ∑ i : Fin n, ∑ j : Fin m,
        ((localDistProb F Z v' i j 1 + 4 * localDistProb F Z v' i j 2) -
          (localDistProb F Z v' i j 1 + 2 * localDistProb F Z v' i j 2) ^ 2) := rfl

private lemma measurable_venjunction {α : Type*} [MeasurableSpace α]
    (f : Venjunction m n → α) : Measurable f :=
  fun _ _ ↦ measurableSet_venjunction _

private lemma integrable_venjunction (F : ParametricWeightFamily m) (Z : PDNF m n)
    (f : Venjunction m n → ℝ) :
    Integrable f (pdnfPMF F Z).toMeasure := by
  have : IsProbabilityMeasure (pdnfPMF F Z).toMeasure := PMF.toMeasure.isProbabilityMeasure _
  exact Integrable.of_finite

private lemma memLp_two_venjunction (F : ParametricWeightFamily m) (Z : PDNF m n)
    (f : Venjunction m n → ℝ) :
    MemLp f 2 (pdnfPMF F Z).toMeasure := by
  have : IsProbabilityMeasure (pdnfPMF F Z).toMeasure := PMF.toMeasure.isProbabilityMeasure _
  obtain ⟨C, hC⟩ := Finite.exists_le (fun v ↦ ‖f v‖)
  exact MemLp.of_bound (measurable_venjunction f).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

private lemma integral_venjunction_eq_sum (F : ParametricWeightFamily m) (Z : PDNF m n)
    (f : Venjunction m n → ℝ) :
    ∫ v, f v ∂(pdnfPMF F Z).toMeasure =
      ∑ v : Venjunction m n, (pdnfPMF F Z v).toReal * f v := by
  rw [integral_fintype (integrable_venjunction F Z f)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_venjunction _), smul_eq_mul]

private lemma integral_prod_venjunction (F : ParametricWeightFamily m) (Z : PDNF m n)
    (g : Fin n → Fin m → Literal → ℝ) :
    ∫ v, (∏ i : Fin n, ∏ j : Fin m, g i j (v i j)) ∂(pdnfPMF F Z).toMeasure =
      ∏ i : Fin n, ∏ j : Fin m, ∑ ℓ : Literal, F.prob ℓ j (Z.weights i j) * g i j ℓ := by
  rw [integral_venjunction_eq_sum, prod_sum_venjunction]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [pdnfPMF_apply_toReal, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib.symm

private lemma prod_ite_coord_eq (p : Fin n × Fin m) (f : Literal → ℝ) (v : Venjunction m n) :
    (∏ i : Fin n, ∏ j : Fin m, if (i, j) = p then f (v i j) else 1) = f (v p.1 p.2) := by
  rw [← Fintype.prod_prod_type' (fun i j ↦ if (i, j) = p then f (v i j) else 1),
    Finset.prod_eq_single p]
  · simp
  · intro r _ hr; simp [hr]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma integral_coord_eq (F : ParametricWeightFamily m) (Z : PDNF m n)
    (i₀ : Fin n) (j₀ : Fin m) (g : Literal → ℝ) :
    ∫ v, g (v i₀ j₀) ∂(pdnfPMF F Z).toMeasure =
      ∑ ℓ : Literal, F.prob ℓ j₀ (Z.weights i₀ j₀) * g ℓ := by
  have heq : (fun v : Venjunction m n ↦ g (v i₀ j₀)) =
      fun v ↦ ∏ i : Fin n, ∏ j : Fin m, if (i, j) = (i₀, j₀) then g (v i j) else 1 := by
    ext v; exact (prod_ite_coord_eq (i₀, j₀) g v).symm
  rw [heq, integral_prod_venjunction F Z (fun i j ℓ ↦ if (i, j) = (i₀, j₀) then g ℓ else 1),
    ← Fintype.prod_prod_type', Finset.prod_eq_single (i₀, j₀)]
  · simp
  · intro r _ hr
    simp only [hr, ↓reduceIte, mul_one]
    exact F.sum_fintype_eq_one r.2 (Z.weights r.1 r.2)
  · intro h0; exact absurd (Finset.mem_univ (i₀, j₀)) h0

private lemma integral_mul_coord_ne (F : ParametricWeightFamily m) (Z : PDNF m n)
    {p q : Fin n × Fin m} (hpq : p ≠ q) (g₁ g₂ : Literal → ℝ) :
    ∫ v, g₁ (v p.1 p.2) * g₂ (v q.1 q.2) ∂(pdnfPMF F Z).toMeasure =
      (∫ v, g₁ (v p.1 p.2) ∂(pdnfPMF F Z).toMeasure) *
        (∫ v, g₂ (v q.1 q.2) ∂(pdnfPMF F Z).toMeasure) := by
  have heq : (fun v : Venjunction m n ↦ g₁ (v p.1 p.2) * g₂ (v q.1 q.2)) =
      fun v ↦ ∏ i : Fin n, ∏ j : Fin m,
        (if (i, j) = p then g₁ (v i j) else 1) * (if (i, j) = q then g₂ (v i j) else 1) := by
    ext v
    simp only [Finset.prod_mul_distrib, prod_ite_coord_eq]
  rw [heq,
    integral_prod_venjunction F Z (fun i j ℓ ↦
      (if (i, j) = p then g₁ ℓ else 1) * (if (i, j) = q then g₂ ℓ else 1)),
    integral_coord_eq F Z p.1 p.2 g₁, integral_coord_eq F Z q.1 q.2 g₂,
    ← Fintype.prod_prod_type', ← Finset.prod_subset (s₁ := {p, q}) (Finset.subset_univ _)]
  · rw [Finset.prod_pair hpq]
    congr 1
    · exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [hpq]
    · exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [hpq.symm]
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp only [hr.1, hr.2, ↓reduceIte, mul_one]
    exact F.sum_fintype_eq_one r.2 (Z.weights r.1 r.2)

private lemma localWeight_first_moment (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (i : Fin n) (j : Fin m) :
    ∫ v, (literalWeight (v i j) (v' i j) : ℝ) ∂(pdnfPMF F Z).toMeasure =
      localDistProb F Z v' i j 1 + 2 * localDistProb F Z v' i j 2 := by
  rw [integral_coord_eq F Z i j (fun ℓ ↦ (literalWeight ℓ (v' i j) : ℝ)), Literal.sum_literal]
  cases h : v' i j <;>
    simp only [localDistProb, h, Fin.val_one, Fin.val_two, literalWeight,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
    ring

private lemma localWeight_second_moment (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) (i : Fin n) (j : Fin m) :
    ∫ v, ((literalWeight (v i j) (v' i j) : ℝ) ^ 2) ∂(pdnfPMF F Z).toMeasure =
      localDistProb F Z v' i j 1 + 4 * localDistProb F Z v' i j 2 := by
  rw [integral_coord_eq F Z i j (fun ℓ ↦ (literalWeight ℓ (v' i j) : ℝ) ^ 2), Literal.sum_literal]
  cases h : v' i j <;>
    simp only [localDistProb, h, Fin.val_one, Fin.val_two, literalWeight,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
    ring

/-- Expectation of the weighted Hamming distance $d(v, v')$ under `(pdnfPMF F Z).toMeasure`
equals `meanDistance F Z v'`. -/
theorem expectation_venjunctionDist_eq (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) :
    ∫ v, (venjunctionDist v v' : ℝ) ∂(pdnfPMF F Z).toMeasure = meanDistance F Z v' := by
  rw [integral_venjunction_eq_sum, meanDistance_def]
  simp_rw [venjunctionDist_def, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_venjunction_eq_sum, localWeight_first_moment]

/-- Variance of the weighted Hamming distance $d(v, v')$ under `(pdnfPMF F Z).toMeasure`
equals `varianceDistance F Z v'`. -/
theorem variance_venjunctionDist_eq (F : ParametricWeightFamily m) (Z : PDNF m n)
    (v' : Venjunction m n) :
    variance (fun v ↦ (venjunctionDist v v' : ℝ)) (pdnfPMF F Z).toMeasure =
      varianceDistance F Z v' := by
  let μ := (pdnfPMF F Z).toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let ζ : Fin n × Fin m → Venjunction m n → ℝ :=
    fun p v ↦ (literalWeight (v p.1 p.2) (v' p.1 p.2) : ℝ)
  have hsum : (fun v : Venjunction m n ↦ (venjunctionDist v v' : ℝ)) =
      fun v ↦ ∑ p : Fin n × Fin m, ζ p v := by
    ext v
    rw [venjunctionDist_def, Nat.cast_sum]
    simp_rw [Nat.cast_sum]
    exact (Fintype.sum_prod_type' (fun i j ↦ (literalWeight (v i j) (v' i j) : ℝ))).symm
  have hrhs : varianceDistance F Z v' =
      ∑ p : Fin n × Fin m,
        ((localDistProb F Z v' p.1 p.2 1 + 4 * localDistProb F Z v' p.1 p.2 2) -
          (localDistProb F Z v' p.1 p.2 1 + 2 * localDistProb F Z v' p.1 p.2 2) ^ 2) := by
    rw [varianceDistance_def, ← Fintype.sum_prod_type']
  rw [hsum, variance_fun_sum (fun p ↦ memLp_two_venjunction F Z (ζ p)), hrhs]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · rw [covariance_self (measurable_venjunction (ζ p)).aemeasurable,
      variance_eq_sub (memLp_two_venjunction F Z (ζ p))]
    have hsq : μ[ζ p ^ 2] = ∫ v, (literalWeight (v p.1 p.2) (v' p.1 p.2) : ℝ) ^ 2 ∂μ := rfl
    rw [hsq, localWeight_second_moment, localWeight_first_moment]
  · intro q _ hqp
    rw [covariance_eq_sub (memLp_two_venjunction F Z (ζ p)) (memLp_two_venjunction F Z (ζ q))]
    have hmul : μ[ζ p * ζ q] =
        ∫ v, (literalWeight (v p.1 p.2) (v' p.1 p.2) : ℝ) *
          (literalWeight (v q.1 q.2) (v' q.1 q.2) : ℝ) ∂μ := rfl
    have hind := integral_mul_coord_ne F Z hqp.symm
      (fun ℓ ↦ (literalWeight ℓ (v' p.1 p.2) : ℝ))
      (fun ℓ ↦ (literalWeight ℓ (v' q.1 q.2) : ℝ))
    rw [hmul]
    dsimp only [μ, ζ] at *
    linarith [hind]
  · intro hp; exact absurd (Finset.mem_univ p) hp

end Moments

/-! ### 4. Worked Examples -/

section WorkedExamples

/-! #### 4.1 Exact Distance Distribution and Cumulative Ball Probabilities ($m = 1, n = 2$) -/

/-- Constant weight family for a single sensor ($m = 1$) with realization probabilities
$F_1 = 3/5$, $F_0 = 3/10$, and $F_{-1} = 1/10$. -/
noncomputable def exampleDistWeightFamily : ParametricWeightFamily 1 where
  prob
    | .neg, _, _ => 1 / 10
    | .absent, _, _ => 3 / 10
    | .pos, _, _ => 3 / 5
  nonneg ℓ _ _ := by cases ℓ <;> norm_num
  sum_eq_one _ _ := by norm_num

/-- Target venjunction $\langle v' \rangle = x_1 \angle x_1$ in $\mathcal{V}(1, 2)$. -/
def exampleTargetVenjunction : Venjunction 1 2 := fun _ _ ↦ .pos

/-- Closed-form quadratic factorization $G_S(t) = (3/5 + (3/10) t + (1/10) t^2)^2$ for the
worked distance example. -/
theorem exampleDist_pgf_eq (Z : PDNF 1 2) :
    distancePGF exampleDistWeightFamily Z exampleTargetVenjunction =
      (Polynomial.C (3 / 5 : ℝ) + Polynomial.C (3 / 10 : ℝ) * Polynomial.X +
        Polynomial.C (1 / 10 : ℝ) * Polynomial.X ^ 2) ^ 2 := by
  rw [distancePGF_def, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [localDistProb, exampleTargetVenjunction, exampleDistWeightFamily,
    Fin.val_zero, Fin.val_one, Fin.val_two, sq]

/-- Expanded quartic generating polynomial
$G_S(t) = 9/25 + (9/25) t + (21/100) t^2 + (3/50) t^3 + (1/100) t^4$. -/
theorem exampleDist_pgf_expanded (Z : PDNF 1 2) :
    distancePGF exampleDistWeightFamily Z exampleTargetVenjunction =
      Polynomial.C (9 / 25 : ℝ) +
        Polynomial.C (9 / 25 : ℝ) * Polynomial.X +
        Polynomial.C (21 / 100 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (3 / 50 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (1 / 100 : ℝ) * Polynomial.X ^ 4 := by
  rw [exampleDist_pgf_eq]
  have hc0 : Polynomial.C (9 / 25 : ℝ) = Polynomial.C (3 / 5 : ℝ) ^ 2 := by
    rw [← map_pow]; norm_num
  have hc1 : Polynomial.C (9 / 25 : ℝ) =
      2 * Polynomial.C (3 / 5 : ℝ) * Polynomial.C (3 / 10 : ℝ) := by
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, ← map_mul, ← map_mul]; norm_num
  have hc2 : Polynomial.C (21 / 100 : ℝ) =
      2 * Polynomial.C (3 / 5 : ℝ) * Polynomial.C (1 / 10 : ℝ) +
        Polynomial.C (3 / 10 : ℝ) ^ 2 := by
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, ← map_mul, ← map_mul,
      ← map_pow, ← map_add]; norm_num
  have hc3 : Polynomial.C (3 / 50 : ℝ) =
      2 * Polynomial.C (3 / 10 : ℝ) * Polynomial.C (1 / 10 : ℝ) := by
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, ← map_mul, ← map_mul]; norm_num
  have hc4 : Polynomial.C (1 / 100 : ℝ) = Polynomial.C (1 / 10 : ℝ) ^ 2 := by
    rw [← map_pow]; norm_num
  nth_rw 1 [hc0]
  rw [hc1, hc2, hc3, hc4]
  ring

/-- Exact PGF coefficients $c_0 = 9/25$, $c_1 = 9/25$, $c_2 = 21/100$, $c_3 = 3/50$, and
$c_4 = 1/100$ for the $m = 1, n = 2$ example. -/
theorem exampleDist_pgf_coeffs (Z : PDNF 1 2) :
    (distancePGF exampleDistWeightFamily Z exampleTargetVenjunction).coeff 0 = 9 / 25 ∧
    (distancePGF exampleDistWeightFamily Z exampleTargetVenjunction).coeff 1 = 9 / 25 ∧
    (distancePGF exampleDistWeightFamily Z exampleTargetVenjunction).coeff 2 = 21 / 100 ∧
    (distancePGF exampleDistWeightFamily Z exampleTargetVenjunction).coeff 3 = 3 / 50 ∧
    (distancePGF exampleDistWeightFamily Z exampleTargetVenjunction).coeff 4 = 1 / 100 := by
  simp_rw [exampleDist_pgf_expanded]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Exact cumulative closed-ball probabilities $0.36, 0.72, 0.93, 0.99, 1.00$ for radii
$\varrho = 0, 1, 2, 3, 4$ in the $m = 1, n = 2$ example. -/
theorem exampleDist_cumulative_probs (Z : PDNF 1 2) :
    (pdnfPMF exampleDistWeightFamily Z).toMeasure
        {v | venjunctionDist v exampleTargetVenjunction ≤ 0} = ENNReal.ofReal (9 / 25) ∧
    (pdnfPMF exampleDistWeightFamily Z).toMeasure
        {v | venjunctionDist v exampleTargetVenjunction ≤ 1} = ENNReal.ofReal (18 / 25) ∧
    (pdnfPMF exampleDistWeightFamily Z).toMeasure
        {v | venjunctionDist v exampleTargetVenjunction ≤ 2} = ENNReal.ofReal (93 / 100) ∧
    (pdnfPMF exampleDistWeightFamily Z).toMeasure
        {v | venjunctionDist v exampleTargetVenjunction ≤ 3} = ENNReal.ofReal (99 / 100) ∧
    (pdnfPMF exampleDistWeightFamily Z).toMeasure
        {v | venjunctionDist v exampleTargetVenjunction ≤ 4} = 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := exampleDist_pgf_coeffs Z
  simp_rw [prob_venjunctionDist_le_eq_sum_pgf_coeff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_range_one, h0]
  · rw [show (1 + 1 : ℕ) = 2 from rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, h1]
    norm_num
  · rw [show (2 + 1 : ℕ) = 3 from rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, h1, h2]
    norm_num
  · rw [show (3 + 1 : ℕ) = 4 from rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      h0, h1, h2, h3]
    norm_num
  · rw [show (4 + 1 : ℕ) = 5 from rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      h0, h1, h2, h3, h4]
    norm_num

/-- Exact mean $\mu_S = 1$ for the $m = 1, n = 2$ worked example. -/
theorem exampleDist_mean (Z : PDNF 1 2) :
    ∫ v, (venjunctionDist v exampleTargetVenjunction : ℝ)
        ∂(pdnfPMF exampleDistWeightFamily Z).toMeasure = 1 := by
  rw [expectation_venjunctionDist_eq, meanDistance_def, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [localDistProb, exampleTargetVenjunction, exampleDistWeightFamily,
    Fin.val_one, Fin.val_two]
  norm_num

/-- Exact variance $\sigma_S^2 = 9/10$ for the $m = 1, n = 2$ worked example. -/
theorem exampleDist_variance (Z : PDNF 1 2) :
    variance (fun v ↦ (venjunctionDist v exampleTargetVenjunction : ℝ))
        (pdnfPMF exampleDistWeightFamily Z).toMeasure = 9 / 10 := by
  rw [variance_venjunctionDist_eq, varianceDistance_def, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [localDistProb, exampleTargetVenjunction, exampleDistWeightFamily,
    Fin.val_one, Fin.val_two]
  norm_num

/-! #### 4.2 Narrative Hypothesis Generation: "A Soviet Story" ($m = 8, n = 3$) -/

/-- Piecewise-linear weight family encoding active literal probabilities $p \in [0, 1]$ at
weight $\xi = 1 + p$ (with $F_1(1 + p) = p$, $F_{-1}(1 + p) = 1 - p$, $F_0(1 + p) = 0$) and
inactive variables at weight $\xi = 0$ (with $F_0(0) = 1$). -/
noncomputable def sovietWeightFamily : ParametricWeightFamily 8 where
  prob ℓ _ ξ :=
    if ξ ≤ 0 then
      match ℓ with | .absent => 1 | _ => 0
    else if ξ ≤ 1 then
      match ℓ with | .neg => ξ | .absent => 1 - ξ | .pos => 0
    else if ξ ≤ 2 then
      match ℓ with | .neg => 2 - ξ | .absent => 0 | .pos => ξ - 1
    else
      match ℓ with | .pos => 1 | _ => 0
  nonneg ℓ _ ξ := by
    split_ifs <;> cases ℓ <;> linarith
  sum_eq_one _ ξ := by
    split_ifs <;> linarith

/-- Weight matrix $U_S \in \mathbb{R}^{3 \times 8}$ for "A Soviet Story" over variables
$(V, I, P, W, O, F, J, D)$: step $0$ encodes author probabilities $(1/2, 1/3, 1/6)$, step $1$
encodes medium probabilities $(1/3, 2/3)$, and step $2$ encodes consequence probabilities
$(1/3, 1/3, 1/3)$. -/
noncomputable def sovietPDNF : PDNF 8 3 where
  weights i j :=
    match i.1, j.1 with
    | 0, 0 => 3 / 2
    | 0, 1 => 4 / 3
    | 0, 2 => 7 / 6
    | 1, 3 => 4 / 3
    | 1, 4 => 5 / 3
    | 2, 5 => 4 / 3
    | 2, 6 => 4 / 3
    | 2, 7 => 4 / 3
    | _, _ => 0

/-- Event in $\mathcal{V}(8, 3)$ representing the narrative "Ivan wrote an oral report, and I
was imprisoned": variable $I$ ($j = 1$) at step $0$, variable $O$ ($j = 4$) at step $1$, and
variable $J$ ($j = 6$) at step $2$ are realized positively. -/
def sovietIvanOralImprisonedEvent : Set (Venjunction 8 3) :=
  {v | v 0 1 = .pos ∧ v 1 4 = .pos ∧ v 2 6 = .pos}

/-- Joint probability under `pdnfMeasure` that three distinct coordinates realize prescribed
literals factors into the product of their marginal probabilities. -/
theorem pdnfMeasure_three_coords {m n : ℕ} (F : ParametricWeightFamily m) (Z : PDNF m n)
    {p₀ p₁ p₂ : Fin n × Fin m} (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (ℓ₀ ℓ₁ ℓ₂ : Literal) :
    pdnfMeasure F Z
        {v | v p₀.1 p₀.2 = ℓ₀ ∧ v p₁.1 p₁.2 = ℓ₁ ∧ v p₂.1 p₂.2 = ℓ₂} =
      ENNReal.ofReal
        (F.prob ℓ₀ p₀.2 (Z.weights p₀.1 p₀.2) *
          F.prob ℓ₁ p₁.2 (Z.weights p₁.1 p₁.2) *
          F.prob ℓ₂ p₂.2 (Z.weights p₂.1 p₂.2)) := by
  let E : Set (Venjunction m n) :=
    {v | v p₀.1 p₀.2 = ℓ₀ ∧ v p₁.1 p₁.2 = ℓ₁ ∧ v p₂.1 p₂.2 = ℓ₂}
  let indAt : Fin n × Fin m → Literal → Fin n → Fin m → Literal → ℝ :=
    fun p ℓ_t i j ℓ ↦ if (i, j) = p then (if ℓ = ℓ_t then 1 else 0) else 1
  let g : Fin n → Fin m → Literal → ℝ :=
    fun i j ℓ ↦ indAt p₀ ℓ₀ i j ℓ * indAt p₁ ℓ₁ i j ℓ * indAt p₂ ℓ₂ i j ℓ
  have hsingle : ∀ (p : Fin n × Fin m) (ℓ_t : Literal) (v : Venjunction m n),
      (∏ i : Fin n, ∏ j : Fin m, indAt p ℓ_t i j (v i j)) =
        if v p.1 p.2 = ℓ_t then 1 else 0 :=
    fun p ℓ_t v ↦ prod_ite_coord_eq p (fun ℓ ↦ if ℓ = ℓ_t then 1 else 0) v
  have hreal : (pdnfMeasure F Z E).toReal = ∫ v, (∏ i : Fin n, ∏ j : Fin m, g i j (v i j))
      ∂(pdnfPMF F Z).toMeasure := by
    change ((pdnfPMF F Z).toMeasure E).toReal = _
    rw [PMF.toMeasure_apply (pdnfPMF F Z) (measurableSet_venjunction E),
      tsum_fintype, integral_venjunction_eq_sum,
      ENNReal.toReal_sum (fun v _ ↦ ne_of_lt (lt_of_le_of_lt (Set.indicator_le_self _ _ v)
        (PMF.apply_lt_top _ _)))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [g, Finset.prod_mul_distrib, hsingle, Set.indicator_apply]
    by_cases hv : v ∈ E
    · have hmem : v p₀.1 p₀.2 = ℓ₀ ∧ v p₁.1 p₁.2 = ℓ₁ ∧ v p₂.1 p₂.2 = ℓ₂ := hv
      rcases hmem with ⟨hv0, hv1, hv2⟩
      simp [hv, hv0, hv1, hv2]
    · simp only [hv, ↓reduceIte, ENNReal.toReal_zero]
      have hnmem : ¬ (v p₀.1 p₀.2 = ℓ₀ ∧ v p₁.1 p₁.2 = ℓ₁ ∧ v p₂.1 p₂.2 = ℓ₂) := hv
      push Not at hnmem
      by_cases hv0 : v p₀.1 p₀.2 = ℓ₀
      · by_cases hv1 : v p₁.1 p₁.2 = ℓ₁
        · have hv2 : v p₂.1 p₂.2 ≠ ℓ₂ := hnmem hv0 hv1
          simp [hv0, hv1, hv2]
        · simp [hv0, hv1]
      · simp [hv0]
  have hprod : ∫ v, (∏ i : Fin n, ∏ j : Fin m, g i j (v i j)) ∂(pdnfPMF F Z).toMeasure =
      F.prob ℓ₀ p₀.2 (Z.weights p₀.1 p₀.2) *
        F.prob ℓ₁ p₁.2 (Z.weights p₁.1 p₁.2) *
        F.prob ℓ₂ p₂.2 (Z.weights p₂.1 p₂.2) := by
    rw [integral_prod_venjunction,
      ← Fintype.prod_prod_type' (fun i j ↦ ∑ ℓ : Literal, F.prob ℓ j (Z.weights i j) * g i j ℓ),
      ← Finset.prod_subset (s₁ := {p₀, p₁, p₂}) (Finset.subset_univ _)]
    · have hm0 : p₀ ∉ ({p₁, p₂} : Finset (Fin n × Fin m)) := by simp [h01, h02]
      rw [Finset.prod_insert hm0, Finset.prod_pair h12, ← mul_assoc]
      congr 1
      · congr 1
        · rw [Finset.sum_eq_single ℓ₀]
          · simp [g, indAt, h01, h02]
          · intro ℓ _ hℓ; simp [g, indAt, hℓ]
          · intro hℓ; exact absurd (Finset.mem_univ ℓ₀) hℓ
        · rw [Finset.sum_eq_single ℓ₁]
          · simp [g, indAt, h01.symm, h12]
          · intro ℓ _ hℓ; simp [g, indAt, hℓ]
          · intro hℓ; exact absurd (Finset.mem_univ ℓ₁) hℓ
      · rw [Finset.sum_eq_single ℓ₂]
        · simp [g, indAt, h02.symm, h12.symm]
        · intro ℓ _ hℓ; simp [g, indAt, hℓ]
        · intro hℓ; exact absurd (Finset.mem_univ ℓ₂) hℓ
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp only [g, indAt, hr.1, hr.2.1, hr.2.2, ↓reduceIte, mul_one]
      exact F.sum_fintype_eq_one r.2 (Z.weights r.1 r.2)
  have hne_top : pdnfMeasure F Z E ≠ ⊤ := measure_ne_top _ _
  change pdnfMeasure F Z E = _
  rw [← ENNReal.ofReal_toReal hne_top, hreal, hprod]

/-- In the "Soviet Story" PDNF, the narrative "Ivan wrote an oral report, and I was imprisoned"
has exact probability $(1/3) \cdot (2/3) \cdot (1/3) = 2/27$. -/
theorem sovietStory_ivan_oral_imprisoned_prob :
    pdnfMeasure sovietWeightFamily sovietPDNF sovietIvanOralImprisonedEvent =
      ENNReal.ofReal (2 / 27) := by
  rw [sovietIvanOralImprisonedEvent,
    pdnfMeasure_three_coords sovietWeightFamily sovietPDNF
      (p₀ := (0, 1)) (p₁ := (1, 4)) (p₂ := (2, 6)) (by decide) (by decide) (by decide)]
  congr 1
  norm_num [sovietWeightFamily, sovietPDNF]

/-! #### 4.3 Uncertain Threshold Control System -/

/-- Uniform interval output probabilities for a threshold sensor over
$(\theta_{\min}, \theta_{\max})$ with false-trigger threshold $\theta_x$ and true-trigger
threshold $\theta_0$. -/
noncomputable def uniformSensorProb (θ_min θ_x θ_0 θ_max : ℝ) : Literal → ℝ
  | .pos => (θ_max - θ_0) / (θ_max - θ_min)
  | .absent => (θ_0 - θ_x) / (θ_max - θ_min)
  | .neg => (θ_x - θ_min) / (θ_max - θ_min)

/-- Nonnegativity of the uniform interval sensor probabilities when
$\theta_{\min} \le \theta_x \le \theta_0 \le \theta_{\max}$ and $\theta_{\min} < \theta_{\max}$. -/
theorem uniformSensorProb_nonneg {θ_min θ_x θ_0 θ_max : ℝ}
    (h₁ : θ_min ≤ θ_x) (h₂ : θ_x ≤ θ_0) (h₃ : θ_0 ≤ θ_max) (hstrict : θ_min < θ_max)
    (ℓ : Literal) :
    0 ≤ uniformSensorProb θ_min θ_x θ_0 θ_max ℓ := by
  have hden : 0 < θ_max - θ_min := sub_pos.mpr hstrict
  cases ℓ <;> simp only [uniformSensorProb] <;> exact div_nonneg (by linarith) hden.le

/-- Exact normalization
$\frac{\theta_{\max} - \theta_0}{\theta_{\max} - \theta_{\min}} +
\frac{\theta_0 - \theta_x}{\theta_{\max} - \theta_{\min}} +
\frac{\theta_x - \theta_{\min}}{\theta_{\max} - \theta_{\min}} = 1$. -/
theorem uniformSensorProb_sum_eq_one {θ_min θ_max : ℝ} (θ_x θ_0 : ℝ)
    (hstrict : θ_min < θ_max) :
    uniformSensorProb θ_min θ_x θ_0 θ_max .pos +
      uniformSensorProb θ_min θ_x θ_0 θ_max .absent +
      uniformSensorProb θ_min θ_x θ_0 θ_max .neg = 1 := by
  have hne : θ_max - θ_min ≠ 0 := sub_ne_zero.mpr hstrict.ne'
  simp only [uniformSensorProb, ← add_div]
  have hnum : θ_max - θ_0 + (θ_0 - θ_x) + (θ_x - θ_min) = θ_max - θ_min := by ring
  rw [hnum, div_self hne]

/-- Piecewise-linear sensor response family $(F_{-1}^x, F_0^x, F_1^x)$ with dubious interval
$[\theta_x, \theta_0)$ for $\theta_x < \theta_0$. -/
noncomputable def sensorWeightFamily (θ_x θ_0 : ℝ) (hθ : θ_x < θ_0) :
    ParametricWeightFamily 1 where
  prob ℓ _ θ :=
    match ℓ with
    | .neg =>
        if θ < θ_x then 1
        else if θ < θ_0 then -(θ - θ_x) / (θ_0 - θ_x) + 1
        else 0
    | .absent =>
        if θ < θ_x then 0
        else if θ < θ_0 then (θ - θ_x) / (θ_0 - θ_x)
        else 0
    | .pos =>
        if θ < θ_0 then 0 else 1
  nonneg ℓ _ θ := by
    have hden : 0 < θ_0 - θ_x := sub_pos.mpr hθ
    cases ℓ <;> simp only
    · split_ifs with h1 h2
      · norm_num
      · have hle : θ - θ_x ≤ θ_0 - θ_x := by linarith
        have hdiv : (θ - θ_x) / (θ_0 - θ_x) ≤ 1 := (div_le_one hden).mpr hle
        have heq : -(θ - θ_x) / (θ_0 - θ_x) + 1 = 1 - (θ - θ_x) / (θ_0 - θ_x) := by ring
        linarith
      · norm_num
    · split_ifs with h1 h2
      · norm_num
      · exact div_nonneg (by linarith) hden.le
      · norm_num
    · split_ifs <;> norm_num
  sum_eq_one _ θ := by
    simp only
    by_cases h1 : θ < θ_x
    · have h2 : θ < θ_0 := h1.trans hθ
      simp [h1, h2]
    · by_cases h2 : θ < θ_0
      · simp only [h1, h2, ↓reduceIte]
        ring
      · simp [h1, h2]

/-- Monotonicity of the positive triggering component $F_1^x$ of `sensorWeightFamily`. -/
theorem sensorWeightFamily_monotone_pos (θ_x θ_0 : ℝ) (hθ : θ_x < θ_0) :
    Monotone ((sensorWeightFamily θ_x θ_0 hθ).prob .pos 0) := by
  intro a b hab
  simp only [sensorWeightFamily]
  split_ifs with ha hb hb
  · exact le_rfl
  · norm_num
  · exfalso; linarith
  · exact le_rfl

/-- Antitonicity of the non-triggering component $F_{-1}^x$ of `sensorWeightFamily`. -/
theorem sensorWeightFamily_antitone_neg (θ_x θ_0 : ℝ) (hθ : θ_x < θ_0) :
    Antitone ((sensorWeightFamily θ_x θ_0 hθ).prob .neg 0) := by
  have hden : 0 < θ_0 - θ_x := sub_pos.mpr hθ
  intro a b hab
  by_cases hb1 : b < θ_x
  · have ha1 : a < θ_x := lt_of_le_of_lt hab hb1
    simp [sensorWeightFamily, hb1, ha1]
  · by_cases hb2 : b < θ_0
    · by_cases ha1 : a < θ_x
      · simp only [sensorWeightFamily, hb1, hb2, ha1, ↓reduceIte]
        have hnn : 0 ≤ (b - θ_x) / (θ_0 - θ_x) := div_nonneg (by linarith) hden.le
        linarith [show -(b - θ_x) / (θ_0 - θ_x) + 1 = 1 - (b - θ_x) / (θ_0 - θ_x) by ring]
      · have ha2 : a < θ_0 := lt_of_le_of_lt hab hb2
        simp only [sensorWeightFamily, hb1, hb2, ha1, ha2, ↓reduceIte]
        have hdiv : (a - θ_x) / (θ_0 - θ_x) ≤ (b - θ_x) / (θ_0 - θ_x) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        linarith [show -(a - θ_x) / (θ_0 - θ_x) + 1 = 1 - (a - θ_x) / (θ_0 - θ_x) by ring,
          show -(b - θ_x) / (θ_0 - θ_x) + 1 = 1 - (b - θ_x) / (θ_0 - θ_x) by ring]
    · have h0 : (sensorWeightFamily θ_x θ_0 hθ).prob .neg 0 b = 0 := by
        simp [sensorWeightFamily, hb1, hb2]
      rw [h0]
      exact (sensorWeightFamily θ_x θ_0 hθ).nonneg .neg 0 a

/-- Safety-margin decision equivalence: the shifted response
$F_1^x(\tilde{\theta} - \mathrm{margin})$ equals $1$ if and only if the perceived reading
exceeds the threshold plus safety margin, $\tilde{\theta} \ge \theta_0 + \mathrm{margin}$. -/
theorem sensorWeightFamily_safety_margin_iff (θ_x θ_0 : ℝ) (hθ : θ_x < θ_0)
    (θ_tilde margin : ℝ) :
    (sensorWeightFamily θ_x θ_0 hθ).prob .pos 0 (θ_tilde - margin) = 1 ↔
      θ_0 + margin ≤ θ_tilde := by
  simp only [sensorWeightFamily]
  split_ifs with h
  · constructor
    · intro h01; norm_num at h01
    · intro hle; exfalso; linarith
  · constructor
    · intro _; linarith
    · intro _; rfl

end WorkedExamples

end Papers.arxiv_2603_11083
