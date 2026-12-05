module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles", arXiv:2607.22211,
   https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2607_22211.Framework

/-!
# The OneMax Test Problem and Univariate Marginal Learning Kernel

Formalization of Section 2.4 (`\S 2.4`) of Konstantin Fackeldey and
Christof Schütte, *Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles*
(`arXiv:2607.22211`): `OneMax` on `Fin n → Bool`, exact fitness-level and escape-set binomial
cardinalities, and the univariate marginal learning kernel with floor $\alpha' \in (0, 1/2)$ in
single-step, $m$-step, full-memory, and uniform baseline regimes.

## Main declarations

- **OneMax landscape**: `oneMaxWeight`, `oneMaxFitness`, `oneMaxWeight_le`,
  `exists_oneMaxWeight_eq`, `optimalFitness_oneMax`, `oneMaxFitness_eq_optimal_iff`,
  `fitnessImage_oneMax`, `numLevels_oneMax`, `levelVal_oneMax`, `card_boolFun`,
  `card_levelSet_oneMax`, `ncard_levelSet_oneMax`, `card_escapeSet_oneMax`,
  `ncard_escapeSet_oneMax`.
- **Marginal learning kernel**: `marginalCoord`, `marginalCoord_mem_Icc`, `marginalProb`,
  `sum_marginalProb_eq_one`, `isProbDist_marginalProb`, `marginalProbDist`, `marginalPMF`,
  `marginalPMF_uniform`, `hasUniformFloor_marginalPMF`, `empiricalBitFreq`,
  `empiricalBitFreq_mem_Icc`, `oneMaxSingleKernel`, `oneMaxWindowKernel`, `oneMaxFullKernel`,
  `oneMaxUniformKernel`, `oneMaxUniformGenKernel`, `toReal_oneMaxUniformKernel_escapeSet`,
  uniform-floor bounds, and measurability.

## Formalization Notes

None (fitness-level indices are $0$-based in `Fin (n + 1)` rather than $1$-based).
-/

public section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_22211

/-! ### 1. OneMax landscape on `Fin n → Bool` -/

section OneMaxLandscape

/-- Hamming weight $\sum_{i=1}^n x_i$ of a binary string $x \in \{0, 1\}^n$. -/
def oneMaxWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i ↦ x i = true)).card
/-- Unfolding formula for `oneMaxWeight`. -/
lemma oneMaxWeight_def {n : ℕ} :
    (oneMaxWeight (n := n)) = fun x ↦ (Finset.univ.filter (fun i ↦ x i = true)).card := by
  ext x; rw [oneMaxWeight]
/-- Pointwise evaluation of `oneMaxWeight`. -/
@[simp] lemma oneMaxWeight_apply {n : ℕ} (x : Fin n → Bool) :
    oneMaxWeight x = (Finset.univ.filter (fun i ↦ x i = true)).card := by rw [oneMaxWeight]

/-- Every binary string of length $n$ has Hamming weight at most $n$. -/
theorem oneMaxWeight_le {n : ℕ} (x : Fin n → Bool) : oneMaxWeight x ≤ n := by
  simpa [oneMaxWeight_apply] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i = true)
/-- The all-ones string `fun _ ↦ true` has Hamming weight $n$. -/
theorem oneMaxWeight_all_true (n : ℕ) : oneMaxWeight (fun _ : Fin n ↦ true) = n := by
  simp [oneMaxWeight_apply]
/-- The all-zeros string `fun _ ↦ false` has Hamming weight $0$. -/
theorem oneMaxWeight_all_false (n : ℕ) : oneMaxWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [oneMaxWeight_apply]
/-- A binary string of length $n$ has Hamming weight $n$ iff it is the all-ones string. -/
theorem oneMaxWeight_eq_iff {n : ℕ} (x : Fin n → Bool) :
    oneMaxWeight x = n ↔ x = fun _ ↦ true := by
  constructor
  · intro hx
    have heq : Finset.univ.filter (fun i ↦ x i = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by simpa [Finset.card_fin, oneMaxWeight_apply] using hx.ge)
    ext i
    have hi : i ∈ Finset.univ.filter (fun j ↦ x j = true) := by
      rw [heq]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · rintro rfl; exact oneMaxWeight_all_true n

/-- For every $k \le n$, there exists $x \in \{0, 1\}^n$ with Hamming weight $k$. -/
theorem exists_oneMaxWeight_eq {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    ∃ x : Fin n → Bool, oneMaxWeight x = k := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hk)
  refine ⟨fun i ↦ decide (i ∈ s), ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ s) = true) = s := by
    ext i; simp
  rw [oneMaxWeight_apply, hfilt, hs]

/-- Real-valued `OneMax` fitness $\varphi(x) = \sum_{i=1}^n x_i$ on `Fin n → Bool`. -/
def oneMaxFitness {n : ℕ} (x : Fin n → Bool) : ℝ := (oneMaxWeight x : ℝ)
/-- Unfolding formula for `oneMaxFitness`. -/
lemma oneMaxFitness_def {n : ℕ} :
    (oneMaxFitness (n := n)) = fun x ↦ (oneMaxWeight x : ℝ) := by
  ext x; rw [oneMaxFitness]
/-- Pointwise evaluation of `oneMaxFitness`. -/
@[simp] lemma oneMaxFitness_apply {n : ℕ} (x : Fin n → Bool) :
    oneMaxFitness x = (oneMaxWeight x : ℝ) := by rw [oneMaxFitness]

/-- `OneMax` fitness is nonnegative everywhere. -/
theorem oneMaxFitness_nonneg {n : ℕ} (x : Fin n → Bool) : 0 ≤ oneMaxFitness x := by
  rw [oneMaxFitness_apply]; exact Nat.cast_nonneg _
/-- `OneMax` fitness is bounded above by $n$. -/
theorem oneMaxFitness_le {n : ℕ} (x : Fin n → Bool) : oneMaxFitness x ≤ (n : ℝ) := by
  rw [oneMaxFitness_apply]; exact Nat.cast_le.mpr (oneMaxWeight_le x)

/-- The global maximum `OneMax` fitness is $\varphi^* = n$. -/
theorem optimalFitness_oneMax (n : ℕ) :
    optimalFitness (oneMaxFitness (n := n)) = (n : ℝ) := by
  apply le_antisymm (optimalFitness_le_iff.mpr fun x ↦ oneMaxFitness_le x)
  have h := le_optimalFitness (oneMaxFitness (n := n)) (fun _ ↦ true)
  simpa [oneMaxFitness_apply, oneMaxWeight_all_true] using h

/-- The all-ones string is the unique global maximizer of `OneMax`. -/
theorem oneMaxFitness_eq_optimal_iff {n : ℕ} (x : Fin n → Bool) :
    oneMaxFitness x = (n : ℝ) ↔ x = fun _ ↦ true := by
  rw [oneMaxFitness_apply, Nat.cast_inj, oneMaxWeight_eq_iff]

/-- The image of `oneMaxFitness` is $\{0, 1, \dots, n\} \subseteq \mathbb{R}$. -/
theorem fitnessImage_oneMax (n : ℕ) :
    fitnessImage (oneMaxFitness (n := n)) =
      (Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ) := by
  classical
  ext v; simp only [mem_fitnessImage_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨oneMaxWeight x, Nat.lt_succ_of_le (oneMaxWeight_le x), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx⟩ := exists_oneMaxWeight_eq k (Nat.lt_succ_iff.mp hk)
    exact ⟨x, by rw [oneMaxFitness_apply, hx]⟩

/-- `OneMax` has exactly $n + 1$ distinct fitness levels. -/
theorem numLevels_oneMax (n : ℕ) : numLevels (oneMaxFitness (n := n)) = n + 1 := by
  rw [numLevels_def, fitnessImage_oneMax, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range]

/-- The $k$-th fitness level value of `OneMax` is $(k : \mathbb{R})$. -/
theorem levelVal_oneMax {n : ℕ} (k : Fin (numLevels (oneMaxFitness (n := n)))) :
    levelVal (oneMaxFitness (n := n)) k = (k.1 : ℝ) := by
  have hcard : (fitnessImage (oneMaxFitness (n := n))).card =
      numLevels (oneMaxFitness (n := n)) := rfl
  let f : Fin (numLevels (oneMaxFitness (n := n))) → ℝ := fun j ↦ (j.1 : ℝ)
  have hmem : ∀ j, f j ∈ fitnessImage (oneMaxFitness (n := n)) := fun j ↦ by
    rw [fitnessImage_oneMax]
    exact Finset.mem_image.mpr
      ⟨j.1, Finset.mem_range.mpr (by simpa [numLevels_oneMax] using j.2), rfl⟩
  have heq : f = ⇑((fitnessImage (oneMaxFitness (n := n))).orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard hmem fun _ _ hij ↦ Nat.cast_lt.mpr hij
  exact (congrFun heq k).symm

/-- Exact target level value for $\varepsilon = 0$ on `OneMax`: $v_{K(0)} = n$. -/
theorem levelVal_targetLevel_oneMax_zero (n : ℕ) :
    levelVal (oneMaxFitness (n := n)) (targetLevel (oneMaxFitness (n := n)) 0) = (n : ℝ) := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := levelVal_mem_range (oneMaxFitness (n := n))
      (targetLevel (oneMaxFitness (n := n)) 0)
    rw [← hx]; exact oneMaxFitness_le x
  · have h := optimalFitness_sub_le_levelVal_targetLevel (oneMaxFitness (n := n))
      (le_refl (0 : ℝ))
    simpa [optimalFitness_oneMax] using h

/-- Cardinality of the binary string space $\{0, 1\}^n$: $|\{0, 1\}^n| = 2^n$. -/
theorem card_boolFun (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- Exact count of strings in $\{0, 1\}^n$ with Hamming weight $k$: $\binom{n}{k}$. -/
theorem card_filter_oneMaxWeight_eq (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ oneMaxWeight x = k)).card = Nat.choose n k := by
  have hcard :
      (Finset.univ.filter (fun x : Fin n → Bool ↦ oneMaxWeight x = k)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter (fun i ↦ x i = true)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx; rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by simpa [oneMaxWeight_apply] using hx.2⟩
    · intro x₁ _ x₂ _ h12; ext i
      have hi : i ∈ Finset.univ.filter (fun j ↦ x₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j ↦ x₂ j = true) := by rw [h12]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro s hs; rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∈ s), ?_, by ext i; simp⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ s) = true) = s := by
        ext i; simp
      rw [oneMaxWeight_apply, hfilt, hs.2]
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

/-- Exact cardinality of the `OneMax` level $\{x \in \{0, 1\}^n : \varphi(x) = k\}$:
$|L_k| = \binom{n}{k}$. -/
theorem card_levelSet_oneMax (n k : ℕ)
    [DecidablePred (fun x : Fin n → Bool ↦ oneMaxFitness x = (k : ℝ))] :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ oneMaxFitness x = (k : ℝ))).card =
      Nat.choose n k := by
  have hfilt : Finset.univ.filter (fun x : Fin n → Bool ↦ oneMaxFitness x = (k : ℝ)) =
      Finset.univ.filter (fun x : Fin n → Bool ↦ oneMaxWeight x = k) := by
    ext x; simp [oneMaxFitness_apply]
  rw [hfilt, card_filter_oneMaxWeight_eq]

/-- `Set.ncard` cardinality of the `OneMax` level set $L_k$: $|L_k| = \binom{n}{k}$. -/
theorem ncard_levelSet_oneMax {n : ℕ} (k : Fin (numLevels (oneMaxFitness (n := n)))) :
    (levelSet (oneMaxFitness (n := n)) k).ncard = Nat.choose n k.1 := by
  classical
  have hset : levelSet (oneMaxFitness (n := n)) k =
      ↑(Finset.univ.filter (fun x : Fin n → Bool ↦ oneMaxFitness x = (k.1 : ℝ))) := by
    ext x; simp [mem_levelSet_iff, levelVal_oneMax]
  rw [hset, Set.ncard_coe_finset, card_levelSet_oneMax]

/-- Exact cardinality of the escape set $\{y \in \{0, 1\}^n : \varphi(y) > k\}$:
$|A_k^+| = \sum_{j = k + 1}^n \binom{n}{j}$. -/
theorem card_escapeSet_oneMax (n k : ℕ)
    [DecidablePred (fun y : Fin n → Bool ↦ (k : ℝ) < oneMaxFitness y)] :
    (Finset.univ.filter (fun y : Fin n → Bool ↦ (k : ℝ) < oneMaxFitness y)).card =
      ∑ j ∈ Finset.Ioc k n, Nat.choose n j := by
  have hbi : Finset.univ.filter (fun y : Fin n → Bool ↦ (k : ℝ) < oneMaxFitness y) =
      (Finset.Ioc k n).biUnion
        (fun j ↦ Finset.univ.filter (fun y : Fin n → Bool ↦ oneMaxWeight y = j)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ioc,
      oneMaxFitness_apply, Nat.cast_lt]
    exact ⟨fun hy ↦ ⟨oneMaxWeight y, ⟨hy, oneMaxWeight_le y⟩, rfl⟩,
      fun ⟨_, ⟨hkj, _⟩, hy⟩ ↦ hy ▸ hkj⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ioc k n) : Set ℕ)
      (fun j ↦ Finset.univ.filter (fun y : Fin n → Bool ↦ oneMaxWeight y = j)) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ ↦ card_filter_oneMaxWeight_eq n j

/-- `Set.ncard` cardinality of the `OneMax` escape set $A_k^+$:
$|A_k^+| = \sum_{j = k + 1}^n \binom{n}{j}$. -/
theorem ncard_escapeSet_oneMax {n : ℕ} (k : Fin (numLevels (oneMaxFitness (n := n)))) :
    (escapeSet (oneMaxFitness (n := n)) k).ncard = ∑ j ∈ Finset.Ioc k.1 n, Nat.choose n j := by
  classical
  have hset : escapeSet (oneMaxFitness (n := n)) k =
      ↑(Finset.univ.filter (fun y : Fin n → Bool ↦ (k.1 : ℝ) < oneMaxFitness y)) := by
    ext y; simp [mem_escapeSet_iff, levelVal_oneMax]
  rw [hset, Set.ncard_coe_finset, card_escapeSet_oneMax]

end OneMaxLandscape

/-! ### 2. Univariate marginal model and uniform floor -/

section MarginalKernel

/-- Floored marginal coordinate $\theta_i = \alpha' + (1 - 2\alpha') \widehat{\theta}_i$. -/
def marginalCoord (α' θhat : ℝ) : ℝ := α' + (1 - 2 * α') * θhat
/-- Unfolding formula for `marginalCoord`. -/
lemma marginalCoord_def :
    marginalCoord = fun α' θhat : ℝ ↦ α' + (1 - 2 * α') * θhat := by
  ext α' θhat; rw [marginalCoord]
/-- Pointwise evaluation of `marginalCoord`. -/
@[simp] lemma marginalCoord_apply (α' θhat : ℝ) :
    marginalCoord α' θhat = α' + (1 - 2 * α') * θhat := by rw [marginalCoord]

/-- When $\alpha' \le 1/2$ and $\widehat{\theta} \in [0, 1]$, `marginalCoord α' θhat` lies in
$[\alpha', 1 - \alpha']$. -/
theorem marginalCoord_mem_Icc {α' θhat : ℝ} (h12 : α' ≤ 1 / 2)
    (hθ : θhat ∈ Set.Icc (0 : ℝ) 1) : marginalCoord α' θhat ∈ Set.Icc α' (1 - α') := by
  rw [marginalCoord_apply]
  exact ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩

/-- Under $\alpha' \in [0, 1/2]$ and $\widehat{\theta} \in [0, 1]$, `marginalCoord α' θhat` lies
in $[0, 1]$. -/
theorem marginalCoord_mem_unit_Icc {α' θhat : ℝ} (h0 : 0 ≤ α') (h12 : α' ≤ 1 / 2)
    (hθ : θhat ∈ Set.Icc (0 : ℝ) 1) : marginalCoord α' θhat ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem := marginalCoord_mem_Icc h12 hθ
  exact ⟨le_trans h0 hmem.1, le_trans hmem.2 (by linarith)⟩

/-- Under $\alpha' \le 1/2$ and $\widehat{\theta} \in [0, 1]$, the complement probability
$1 - \mathrm{marginalCoord}\,\alpha'\,\widehat{\theta}$ is at least $\alpha'$. -/
theorem one_sub_marginalCoord_ge {α' θhat : ℝ} (h12 : α' ≤ 1 / 2)
    (hθ : θhat ∈ Set.Icc (0 : ℝ) 1) : α' ≤ 1 - marginalCoord α' θhat := by
  linarith [(marginalCoord_mem_Icc h12 hθ).2]

/-- At $\widehat{\theta} = 1 / 2$, `marginalCoord α' (1 / 2) = 1 / 2` for every $\alpha'$. -/
theorem marginalCoord_half (α' : ℝ) : marginalCoord α' (1 / 2) = 1 / 2 := by
  rw [marginalCoord_apply]; ring
/-- At floor $\alpha' = 1 / 2$, `marginalCoord (1 / 2) θhat = 1 / 2` identically. -/
theorem marginalCoord_half_left (θhat : ℝ) : marginalCoord (1 / 2) θhat = 1 / 2 := by
  rw [marginalCoord_apply]; ring

/-- Independent Bernoulli product probability
$\prod_{i=1}^n \theta_i^{y_i} (1 - \theta_i)^{1 - y_i}$ on `Fin n → Bool`. -/
def marginalProb {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if y i then θ i else 1 - θ i
/-- Unfolding formula for `marginalProb`. -/
lemma marginalProb_def {n : ℕ} (θ : Fin n → ℝ) :
    marginalProb θ = fun y ↦ ∏ i : Fin n, if y i then θ i else 1 - θ i := by
  ext y; rw [marginalProb]
/-- Pointwise evaluation of `marginalProb`. -/
@[simp] lemma marginalProb_apply {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → Bool) :
    marginalProb θ y = ∏ i : Fin n, if y i then θ i else 1 - θ i := by rw [marginalProb]

/-- Every $\theta \in [0, 1]^n$ induces nonnegative product weights. -/
theorem marginalProb_nonneg {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin n → Bool) : 0 ≤ marginalProb θ y := by
  rw [marginalProb_apply]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases y i <;> [simpa using sub_nonneg.mpr (hθ i).2; simpa using (hθ i).1]

/-- Product-Bernoulli weights sum to $1$ over $\{0, 1\}^n$ for any $\theta$. -/
theorem sum_marginalProb_eq_one {n : ℕ} (θ : Fin n → ℝ) :
    ∑ y : Fin n → Bool, marginalProb θ y = 1 := by
  simp only [marginalProb_apply]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then θ i else 1 - θ i)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool]; simp

/-- When $\theta_i \in [0, 1]$ for all $i$, `marginalProb θ` is a probability distribution. -/
theorem isProbDist_marginalProb {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsProbDist (marginalProb θ) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨marginalProb_nonneg hθ, sum_marginalProb_eq_one θ⟩

/-- Bundled `ProbDistSpace (Fin n → Bool)` element induced by marginals $\theta \in [0, 1]^n$. -/
def marginalProbDist {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) :
    ProbDistSpace (Fin n → Bool) := ⟨marginalProb θ, isProbDist_marginalProb hθ⟩
/-- Unfolding formula for `marginalProbDist`. -/
lemma marginalProbDist_def {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) :
    marginalProbDist θ hθ = ⟨marginalProb θ, isProbDist_marginalProb hθ⟩ := by
  rw [marginalProbDist]
/-- Pointwise coordinate evaluation of `marginalProbDist`. -/
@[simp] lemma marginalProbDist_apply {n : ℕ} (θ : Fin n → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) (y : Fin n → Bool) :
    (marginalProbDist θ hθ).1 y = marginalProb θ y := by rw [marginalProbDist]

/-- Probability mass function on `Fin n → Bool` induced by marginals $\theta \in [0, 1]^n$. -/
noncomputable def marginalPMF {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) :
    PMF (Fin n → Bool) := (isProbDist_marginalProb hθ).toPMF
/-- Unfolding formula for `marginalPMF`. -/
lemma marginalPMF_def {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) :
    marginalPMF θ hθ = (isProbDist_marginalProb hθ).toPMF := by rw [marginalPMF]
/-- Pointwise evaluation of `marginalPMF`. -/
@[simp] lemma marginalPMF_apply {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin n → Bool) : marginalPMF θ hθ y = ENNReal.ofReal (marginalProb θ y) := by
  rw [marginalPMF, IsProbDist.toPMF_apply]

/-- Real-valued probability assigned by `marginalPMF θ hθ` at $y$. -/
theorem toReal_marginalPMF_apply {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin n → Bool) : (marginalPMF θ hθ y).toReal = marginalProb θ y := by
  rw [marginalPMF_def, (isProbDist_marginalProb hθ).toReal_toPMF_apply]
/-- Converting `marginalProbDist θ hθ` via `IsProbDist.toPMF` gives `marginalPMF θ hθ`. -/
theorem toPMF_marginalProbDist {n : ℕ} (θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) :
    (marginalProbDist θ hθ).2.toPMF = marginalPMF θ hθ := by
  rw [marginalProbDist_def, marginalPMF_def]

/-- At constant marginals $\theta \equiv 1 / 2$, `marginalProb` equals $2^{-n}$ everywhere. -/
theorem marginalProb_const_half (n : ℕ) (y : Fin n → Bool) :
    marginalProb (fun _ : Fin n ↦ (1 / 2 : ℝ)) y = (1 / 2 : ℝ) ^ n := by
  rw [marginalProb_apply]
  have hterm : ∀ i : Fin n, (if y i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun i ↦ by
    cases y i <;> norm_num
  simp_rw [hterm]; simp

/-- At $\theta \equiv 1 / 2$, `marginalPMF` equals the uniform distribution `uniformPMF`. -/
theorem marginalPMF_uniform (n : ℕ) (hθ : ∀ _ : Fin n, (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    marginalPMF (fun _ : Fin n ↦ (1 / 2 : ℝ)) hθ = uniformPMF (Fin n → Bool) := by
  ext y
  rw [marginalPMF_apply, marginalProb_const_half, uniformPMF_apply, card_boolFun]
  have hcast : ((1 / 2 : ℝ) ^ n) = (((2 ^ n : ℕ) : ℝ)⁻¹) := by
    rw [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Real-valued point mass $(1 / 2)^n$ of `marginalPMF` at $\theta \equiv 1 / 2$. -/
theorem toReal_marginalPMF_uniform (n : ℕ) (hθ : ∀ _ : Fin n, (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin n → Bool) :
    (marginalPMF (fun _ : Fin n ↦ (1 / 2 : ℝ)) hθ y).toReal = (1 / 2 : ℝ) ^ n := by
  rw [toReal_marginalPMF_apply, marginalProb_const_half]

/-- For $\alpha' \in (0, 1/2]$ and $\widehat{\theta} \in [0, 1]^n$, the floored marginal PMF
satisfies `HasUniformFloor ((α') ^ n)`. -/
theorem hasUniformFloor_marginalPMF {n : ℕ} {α' : ℝ} (h0 : 0 < α') (h12 : α' ≤ 1 / 2)
    {θhat : Fin n → ℝ} (hθhat : ∀ i, θhat i ∈ Set.Icc (0 : ℝ) 1)
    {hθ : ∀ i, marginalCoord α' (θhat i) ∈ Set.Icc (0 : ℝ) 1} :
    HasUniformFloor (α' ^ n) (marginalPMF (fun i ↦ marginalCoord α' (θhat i)) hθ) := by
  refine hasUniformFloor_iff.mpr ⟨pow_pos h0 n, fun y ↦ ?_⟩
  rw [toReal_marginalPMF_apply, marginalProb_apply]
  calc
    α' ^ n = ∏ _ : Fin n, α' := by simp
    _ ≤ ∏ i : Fin n, if y i then marginalCoord α' (θhat i)
        else 1 - marginalCoord α' (θhat i) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ h0.le) fun i _ ↦ ?_
      cases y i
      · simpa using one_sub_marginalCoord_ge h12 (hθhat i)
      · simpa using (marginalCoord_mem_Icc h12 (hθhat i)).1

end MarginalKernel

/-! ### 3. Empirical bit frequencies and adaptive OneMax kernels -/

section AdaptiveOneMaxKernels

/-- Empirical frequency $\widehat{\theta}_i$ of bit $i$ being `true` across a list of elite pools
(defaults to $1 / 2$ when the list is empty). -/
noncomputable def empiricalBitFreq {n N : ℕ}
    (pools : List (Population (Fin n → Bool) N)) (i : Fin n) : ℝ :=
  if pools.isEmpty then 1 / 2
  else (pools.map (fun P ↦ ((P.1.filter (fun x ↦ x i = true)).card : ℝ) / (N : ℝ))).sum /
    (pools.length : ℝ)
/-- Unfolding formula for `empiricalBitFreq`. -/
lemma empiricalBitFreq_def {n N : ℕ} (pools : List (Population (Fin n → Bool) N)) :
    empiricalBitFreq pools = fun i ↦
      if pools.isEmpty then 1 / 2
      else (pools.map (fun P ↦ ((P.1.filter (fun x ↦ x i = true)).card : ℝ) / (N : ℝ))).sum /
        (pools.length : ℝ) := by ext i; rw [empiricalBitFreq]
/-- Pointwise evaluation of `empiricalBitFreq`. -/
@[simp] lemma empiricalBitFreq_apply {n N : ℕ}
    (pools : List (Population (Fin n → Bool) N)) (i : Fin n) :
    empiricalBitFreq pools i =
      if pools.isEmpty then 1 / 2
      else (pools.map (fun P ↦ ((P.1.filter (fun x ↦ x i = true)).card : ℝ) / (N : ℝ))).sum /
        (pools.length : ℝ) := by rw [empiricalBitFreq]

/-- Empirical bit frequency on an empty list of pools equals $1 / 2$. -/
theorem empiricalBitFreq_nil {n N : ℕ} (i : Fin n) :
    empiricalBitFreq (n := n) (N := N) [] i = 1 / 2 := by simp [empiricalBitFreq_apply]
/-- Empirical bit frequency on `[P]` equals the bit-$i$ fraction in `P`. -/
theorem empiricalBitFreq_singleton {n N : ℕ}
    (P : Population (Fin n → Bool) N) (i : Fin n) :
    empiricalBitFreq [P] i = ((P.1.filter (fun x ↦ x i = true)).card : ℝ) / (N : ℝ) := by
  simp [empiricalBitFreq_apply]
/-- Empirical bit frequency on `List.ofFn S` for a nonempty window `S : Fin (m + 1) → ...`. -/
theorem empiricalBitFreq_ofFn_succ {n N m : ℕ}
    (S : Fin (m + 1) → Population (Fin n → Bool) N) (i : Fin n) :
    empiricalBitFreq (List.ofFn S) i =
      (∑ j : Fin (m + 1),
        ((S j).1.filter (fun x ↦ x i = true)).card / (N : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
  rw [empiricalBitFreq_apply]
  have hne : (List.ofFn S).isEmpty = false := by simp
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_ofFn, List.sum_ofFn,
    List.length_ofFn, Function.comp_def]

private theorem popBitFreq_mem_Icc {n N : ℕ} [NeZero N]
    (P : Population (Fin n → Bool) N) (i : Fin n) :
    ((P.1.filter (fun x ↦ x i = true)).card : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact ⟨by positivity, div_le_one_of_le₀
    (Nat.cast_le.mpr ((Finset.card_filter_le P.1 _).trans P.card_val.le)) hNpos.le⟩

/-- Every empirical bit frequency `empiricalBitFreq pools i` lies in $[0, 1]$. -/
theorem empiricalBitFreq_mem_Icc {n N : ℕ} [NeZero N]
    (pools : List (Population (Fin n → Bool) N)) (i : Fin n) :
    empiricalBitFreq pools i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalBitFreq_apply]; split_ifs with h
  · exact ⟨by norm_num, by norm_num⟩
  · have hlen : (0 : ℝ) < pools.length := Nat.cast_pos.mpr
      (List.length_pos_of_ne_nil (by simpa [List.isEmpty_iff] using h))
    let f : Population (Fin n → Bool) N → ℝ :=
      fun P ↦ ((P.1.filter (fun x ↦ x i = true)).card : ℝ) / (N : ℝ)
    have hnonneg : 0 ≤ (pools.map f).sum := List.sum_nonneg fun r hr ↦ by
      obtain ⟨P, _, rfl⟩ := List.mem_map.mp hr; exact (popBitFreq_mem_Icc P i).1
    have hle : (pools.map f).sum ≤ (pools.length : ℝ) := by
      have hbound : ∀ r ∈ pools.map f, r ≤ (1 : ℝ) := fun r hr ↦ by
        obtain ⟨P, _, rfl⟩ := List.mem_map.mp hr; exact (popBitFreq_mem_Icc P i).2
      simpa [List.length_map, nsmul_eq_mul] using
        List.sum_le_length_nsmul (pools.map f) (1 : ℝ) hbound
    exact ⟨div_nonneg hnonneg hlen.le, (div_le_one hlen).mpr hle⟩

/-- Single-step ($m = 1$) univariate marginal learning kernel on `Fin n → Bool`. -/
noncomputable def oneMaxSingleKernel {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) : GenKernelSpace (Fin n → Bool) N :=
  fun P ↦ marginalProbDist (fun i ↦ marginalCoord α' (empiricalBitFreq [P] i))
    fun i ↦ marginalCoord_mem_unit_Icc h0 h12 (empiricalBitFreq_mem_Icc [P] i)
/-- Unfolding formula for `oneMaxSingleKernel`. -/
lemma oneMaxSingleKernel_def {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α') (h12 : α' ≤ 1 / 2) :
    oneMaxSingleKernel (n := n) (N := N) α' h0 h12 =
      fun P ↦ marginalProbDist (fun i ↦ marginalCoord α' (empiricalBitFreq [P] i))
        fun i ↦ marginalCoord_mem_unit_Icc h0 h12 (empiricalBitFreq_mem_Icc [P] i) := by
  ext P y; rw [oneMaxSingleKernel]
/-- Pointwise evaluation of `oneMaxSingleKernel`. -/
@[simp] lemma oneMaxSingleKernel_apply {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) (P : Population (Fin n → Bool) N) :
    oneMaxSingleKernel α' h0 h12 P =
      marginalProbDist (fun i ↦ marginalCoord α' (empiricalBitFreq [P] i))
        fun i ↦ marginalCoord_mem_unit_Icc h0 h12 (empiricalBitFreq_mem_Icc [P] i) := by
  rw [oneMaxSingleKernel]

/-- $m$-step windowed univariate marginal learning kernel on `Fin n → Bool`. -/
noncomputable def oneMaxWindowKernel {n N : ℕ} [NeZero N] (m : ℕ) (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) :
    (Fin m → Population (Fin n → Bool) N) → GenKernelSpace (Fin n → Bool) N :=
  fun S _ ↦ marginalProbDist (fun i ↦ marginalCoord α' (empiricalBitFreq (List.ofFn S) i))
    fun i ↦ marginalCoord_mem_unit_Icc h0 h12 (empiricalBitFreq_mem_Icc (List.ofFn S) i)
/-- Unfolding formula for `oneMaxWindowKernel`. -/
lemma oneMaxWindowKernel_def {n N : ℕ} [NeZero N] (m : ℕ) (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) :
    oneMaxWindowKernel (n := n) (N := N) m α' h0 h12 =
      fun S _ ↦ marginalProbDist (fun i ↦ marginalCoord α' (empiricalBitFreq (List.ofFn S) i))
        fun i ↦ marginalCoord_mem_unit_Icc h0 h12 (empiricalBitFreq_mem_Icc (List.ofFn S) i) := by
  ext S P y; rw [oneMaxWindowKernel]
/-- Pointwise evaluation of `oneMaxWindowKernel`. -/
@[simp] lemma oneMaxWindowKernel_apply {n N : ℕ} [NeZero N] (m : ℕ) (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) (S : Fin m → Population (Fin n → Bool) N)
    (P : Population (Fin n → Bool) N) :
    oneMaxWindowKernel m α' h0 h12 S P =
      marginalProbDist (fun i ↦ marginalCoord α' (empiricalBitFreq (List.ofFn S) i))
        fun i ↦ marginalCoord_mem_unit_Icc h0 h12
          (empiricalBitFreq_mem_Icc (List.ofFn S) i) := by rw [oneMaxWindowKernel]

/-- For $m = 1$, `oneMaxWindowKernel 1` agrees with `oneMaxSingleKernel` at `S 0`. -/
theorem oneMaxWindowKernel_one {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α') (h12 : α' ≤ 1 / 2)
    (S : Fin 1 → Population (Fin n → Bool) N) (P : Population (Fin n → Bool) N) :
    oneMaxWindowKernel 1 α' h0 h12 S P = oneMaxSingleKernel α' h0 h12 (S 0) := by
  ext y; simp [List.ofFn_succ]

/-- Full-memory adaptive univariate marginal kernel averaging all past pools $P_0, \dots, P_t$. -/
noncomputable def oneMaxFullKernel {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) :
    (t : ℕ) → (Fin (t + 1) → Population (Fin n → Bool) N) →
      Population (Fin n → Bool) N → PMF (Fin n → Bool) :=
  fun _ hist _ ↦
    marginalPMF (fun i ↦ marginalCoord α' (empiricalBitFreq (List.ofFn hist) i))
      fun i ↦ marginalCoord_mem_unit_Icc h0 h12 (empiricalBitFreq_mem_Icc (List.ofFn hist) i)
/-- Unfolding formula for `oneMaxFullKernel`. -/
lemma oneMaxFullKernel_def {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α') (h12 : α' ≤ 1 / 2) :
    oneMaxFullKernel (n := n) (N := N) α' h0 h12 =
      fun _ hist _ ↦
        marginalPMF (fun i ↦ marginalCoord α' (empiricalBitFreq (List.ofFn hist) i))
          fun i ↦ marginalCoord_mem_unit_Icc h0 h12
            (empiricalBitFreq_mem_Icc (List.ofFn hist) i) := by
  ext t hist P y; rw [oneMaxFullKernel]
/-- Pointwise evaluation of `oneMaxFullKernel`. -/
@[simp] lemma oneMaxFullKernel_apply {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) (t : ℕ) (hist : Fin (t + 1) → Population (Fin n → Bool) N)
    (P : Population (Fin n → Bool) N) :
    oneMaxFullKernel α' h0 h12 t hist P =
      marginalPMF (fun i ↦ marginalCoord α' (empiricalBitFreq (List.ofFn hist) i))
        fun i ↦ marginalCoord_mem_unit_Icc h0 h12
          (empiricalBitFreq_mem_Icc (List.ofFn hist) i) := by rw [oneMaxFullKernel]

/-- Full-memory kernel at $t$ equals `genKernelToPMF` of `oneMaxWindowKernel (t + 1)`. -/
theorem oneMaxFullKernel_eq_window {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) (t : ℕ) (hist : Fin (t + 1) → Population (Fin n → Bool) N)
    (P : Population (Fin n → Bool) N) :
    oneMaxFullKernel α' h0 h12 t hist P =
      genKernelToPMF (oneMaxWindowKernel (t + 1) α' h0 h12 hist) P := by
  rw [oneMaxFullKernel_apply, genKernelToPMF_def, oneMaxWindowKernel_apply,
    toPMF_marginalProbDist]

/-- Non-adaptive uniform baseline kernel $G_t \equiv U$ on `Fin n → Bool`. -/
noncomputable def oneMaxUniformKernel {n N : ℕ} :
    Population (Fin n → Bool) N → PMF (Fin n → Bool) := fun _ ↦ uniformPMF (Fin n → Bool)
/-- Unfolding formula for `oneMaxUniformKernel`. -/
lemma oneMaxUniformKernel_def {n N : ℕ} :
    (oneMaxUniformKernel (n := n) (N := N)) = fun _ ↦ uniformPMF (Fin n → Bool) := by
  ext P y; rw [oneMaxUniformKernel]
/-- Pointwise evaluation of `oneMaxUniformKernel`. -/
@[simp] lemma oneMaxUniformKernel_apply {n N : ℕ} (P : Population (Fin n → Bool) N) :
    oneMaxUniformKernel P = uniformPMF (Fin n → Bool) := by rw [oneMaxUniformKernel]

/-- `GenKernelSpace` wrapper for the constant uniform baseline kernel on `Fin n → Bool`. -/
noncomputable def oneMaxUniformGenKernel {n N : ℕ} : GenKernelSpace (Fin n → Bool) N :=
  fun _ ↦ ⟨(uniformPMF (Fin n → Bool)).toProbDist,
    (uniformPMF (Fin n → Bool)).isProbDist_toProbDist⟩
/-- Unfolding formula for `oneMaxUniformGenKernel`. -/
lemma oneMaxUniformGenKernel_def {n N : ℕ} :
    (oneMaxUniformGenKernel (n := n) (N := N)) =
      fun _ ↦ ⟨(uniformPMF (Fin n → Bool)).toProbDist,
        (uniformPMF (Fin n → Bool)).isProbDist_toProbDist⟩ := by
  ext P y; rw [oneMaxUniformGenKernel]
/-- Pointwise evaluation of `oneMaxUniformGenKernel`. -/
@[simp] lemma oneMaxUniformGenKernel_apply {n N : ℕ} (P : Population (Fin n → Bool) N) :
    oneMaxUniformGenKernel P =
      ⟨(uniformPMF (Fin n → Bool)).toProbDist,
        (uniformPMF (Fin n → Bool)).isProbDist_toProbDist⟩ := by rw [oneMaxUniformGenKernel]

/-- Converting `oneMaxUniformGenKernel` via `genKernelToPMF` recovers `oneMaxUniformKernel`. -/
theorem genKernelToPMF_oneMaxUniformGenKernel {n N : ℕ} :
    genKernelToPMF (oneMaxUniformGenKernel (n := n) (N := N)) = oneMaxUniformKernel := by
  ext P y
  rw [genKernelToPMF_def, oneMaxUniformGenKernel_apply, PMF.toPMF_toProbDist,
    oneMaxUniformKernel_apply]

private lemma marginalPMF_half_eq_uniform {n : ℕ} (θhat : Fin n → ℝ)
    (hθ : ∀ i, marginalCoord (1 / 2) (θhat i) ∈ Set.Icc (0 : ℝ) 1) :
    marginalPMF (fun i ↦ marginalCoord (1 / 2) (θhat i)) hθ = uniformPMF (Fin n → Bool) := by
  ext y
  rw [marginalPMF_apply, marginalProb_apply, uniformPMF_apply, card_boolFun]
  have hterm : ∀ i : Fin n, (if y i then marginalCoord (1 / 2) (θhat i)
      else 1 - marginalCoord (1 / 2) (θhat i)) = 1 / 2 := fun i ↦ by
    rw [marginalCoord_half_left]; cases y i <;> norm_num
  simp_rw [hterm]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcast : ((1 / 2 : ℝ) ^ n) = (((2 ^ n : ℕ) : ℝ)⁻¹) := by
    rw [one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, Nat.cast_pow,
    Nat.cast_ofNat]

/-- At $\alpha' = 1 / 2$, `oneMaxSingleKernel` reduces to the uniform baseline kernel. -/
theorem genKernelToPMF_oneMaxSingleKernel_half {n N : ℕ} [NeZero N] :
    genKernelToPMF (oneMaxSingleKernel (n := n) (N := N) (1 / 2) (by norm_num) le_rfl) =
      oneMaxUniformKernel := by
  ext P y
  rw [genKernelToPMF_def, oneMaxSingleKernel_apply, toPMF_marginalProbDist,
    oneMaxUniformKernel_apply, marginalPMF_half_eq_uniform]

/-- At $\alpha' = 1 / 2$, `oneMaxFullKernel` reduces to the uniform baseline kernel. -/
theorem oneMaxFullKernel_half {n N : ℕ} [NeZero N] (t : ℕ)
    (hist : Fin (t + 1) → Population (Fin n → Bool) N) (P : Population (Fin n → Bool) N) :
    oneMaxFullKernel (n := n) (N := N) (1 / 2) (by norm_num) le_rfl t hist P =
      oneMaxUniformKernel P := by
  rw [oneMaxFullKernel_apply, oneMaxUniformKernel_apply, marginalPMF_half_eq_uniform]

/-- Single-step adaptive `OneMax` kernel satisfies `HasUniformFloor ((α') ^ n)`. -/
theorem hasUniformFloor_oneMaxSingleKernel {n N : ℕ} [NeZero N] {α' : ℝ}
    (h0 : 0 < α') (h12 : α' ≤ 1 / 2) (P : Population (Fin n → Bool) N) :
    HasUniformFloor (α' ^ n) (genKernelToPMF (oneMaxSingleKernel α' h0.le h12) P) := by
  rw [genKernelToPMF_def, oneMaxSingleKernel_apply, toPMF_marginalProbDist]
  exact hasUniformFloor_marginalPMF h0 h12 (empiricalBitFreq_mem_Icc [P])

/-- $m$-step adaptive `OneMax` kernel satisfies `HasUniformFloor ((α') ^ n)`. -/
theorem hasUniformFloor_oneMaxWindowKernel {n N : ℕ} [NeZero N] (m : ℕ) {α' : ℝ}
    (h0 : 0 < α') (h12 : α' ≤ 1 / 2) (S : Fin m → Population (Fin n → Bool) N)
    (P : Population (Fin n → Bool) N) :
    HasUniformFloor (α' ^ n) (genKernelToPMF (oneMaxWindowKernel m α' h0.le h12 S) P) := by
  rw [genKernelToPMF_def, oneMaxWindowKernel_apply, toPMF_marginalProbDist]
  exact hasUniformFloor_marginalPMF h0 h12 (empiricalBitFreq_mem_Icc (List.ofFn S))

/-- Full-memory adaptive `OneMax` kernel satisfies `HasUniformFloor ((α') ^ n)`. -/
theorem hasUniformFloor_oneMaxFullKernel {n N : ℕ} [NeZero N] {α' : ℝ}
    (h0 : 0 < α') (h12 : α' ≤ 1 / 2) (t : ℕ)
    (hist : Fin (t + 1) → Population (Fin n → Bool) N) (P : Population (Fin n → Bool) N) :
    HasUniformFloor (α' ^ n) (oneMaxFullKernel α' h0.le h12 t hist P) := by
  rw [oneMaxFullKernel_apply]
  exact hasUniformFloor_marginalPMF h0 h12 (empiricalBitFreq_mem_Icc (List.ofFn hist))

/-- Uniform baseline kernel satisfies `HasUniformFloor ((1 / 2 : ℝ) ^ n)`. -/
theorem hasUniformFloor_oneMaxUniformKernel {n N : ℕ} (P : Population (Fin n → Bool) N) :
    HasUniformFloor ((1 / 2 : ℝ) ^ n) (oneMaxUniformKernel P) := by
  refine hasUniformFloor_iff.mpr ⟨by positivity, fun y ↦ ?_⟩
  rw [oneMaxUniformKernel_apply, toReal_uniformPMF_apply, card_boolFun, one_div, inv_pow,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Measurability of `oneMaxSingleKernel : Population (Fin n → Bool) N → ProbDistSpace ...`. -/
theorem measurable_oneMaxSingleKernel {n N : ℕ} [NeZero N] (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) : Measurable (oneMaxSingleKernel (n := n) (N := N) α' h0 h12) :=
  measurable_of_countable _

/-- Measurability of `oneMaxWindowKernel m : (Fin m → Population ...) → GenKernelSpace ...`. -/
theorem measurable_oneMaxWindowKernel {n N : ℕ} [NeZero N] (m : ℕ) (α' : ℝ) (h0 : 0 ≤ α')
    (h12 : α' ≤ 1 / 2) : Measurable (oneMaxWindowKernel (n := n) (N := N) m α' h0 h12) :=
  measurable_of_countable _

/-- Uncurried measurability of `oneMaxWindowKernel m`. -/
theorem measurable_uncurry_oneMaxWindowKernel {n N : ℕ} [NeZero N] (m : ℕ) (α' : ℝ)
    (h0 : 0 ≤ α') (h12 : α' ≤ 1 / 2) :
    Measurable (Function.uncurry (oneMaxWindowKernel (n := n) (N := N) m α' h0 h12)) :=
  measurable_of_countable _

/-- Exact uniform baseline escape probability $q_k^0 = 2^{-n} \sum_{j = k + 1}^n \binom{n}{j}$
under `uniformPMF (Fin n → Bool)`. -/
theorem toReal_uniformPMF_escapeSet {n : ℕ}
    (k : Fin (numLevels (oneMaxFitness (n := n)))) :
    ((uniformPMF (Fin n → Bool)).toMeasure (escapeSet (oneMaxFitness (n := n)) k)).toReal =
      (1 / 2 : ℝ) ^ n * (∑ j ∈ Finset.Ioc k.1 n, (Nat.choose n j : ℝ)) := by
  classical
  rw [PMF.toMeasure_apply_fintype]
  have hne : ∀ y : Fin n → Bool,
      (escapeSet (oneMaxFitness (n := n)) k).indicator
        (⇑(uniformPMF (Fin n → Bool))) y ≠ ⊤ := fun y ↦ by
    by_cases hy : y ∈ escapeSet (oneMaxFitness (n := n)) k
    · rw [Set.indicator_of_mem hy]; exact (uniformPMF (Fin n → Bool)).apply_ne_top y
    · simp [hy]
  rw [ENNReal.toReal_sum (fun y _ ↦ hne y)]
  have hsum : (∑ y : Fin n → Bool,
      ((escapeSet (oneMaxFitness (n := n)) k).indicator
        (⇑(uniformPMF (Fin n → Bool))) y).toReal) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool ↦ (k.1 : ℝ) < oneMaxFitness y),
        (1 / 2 : ℝ) ^ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (k.1 : ℝ) < oneMaxFitness y
    · have hy' : y ∈ escapeSet (oneMaxFitness (n := n)) k := by
        rw [mem_escapeSet_iff, levelVal_oneMax]; exact hy
      rw [Set.indicator_of_mem hy', ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
        toReal_uniformPMF_apply, card_boolFun, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    · have hy' : y ∉ escapeSet (oneMaxFitness (n := n)) k := by
        rw [mem_escapeSet_iff, levelVal_oneMax]; exact hy
      rw [Set.indicator_of_notMem hy', ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
        ENNReal.toReal_zero]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, card_escapeSet_oneMax, mul_comm, Nat.cast_sum]

/-- Exact uniform baseline escape probability $q_k^0 = 2^{-n} \sum_{j = k + 1}^n \binom{n}{j}$
under `oneMaxUniformKernel P`. -/
theorem toReal_oneMaxUniformKernel_escapeSet {n N : ℕ} (P : Population (Fin n → Bool) N)
    (k : Fin (numLevels (oneMaxFitness (n := n)))) :
    ((oneMaxUniformKernel P).toMeasure (escapeSet (oneMaxFitness (n := n)) k)).toReal =
      (1 / 2 : ℝ) ^ n * (∑ j ∈ Finset.Ioc k.1 n, (Nat.choose n j : ℝ)) := by
  rw [oneMaxUniformKernel_apply, toReal_uniformPMF_escapeSet]

/-- Exact identity $q_k^0 = 2^{-n} |A_k^+|$ matching Corollary `cor:chain` on `OneMax`. -/
theorem toReal_oneMaxUniformKernel_escapeSet_eq_ncard {n N : ℕ}
    (P : Population (Fin n → Bool) N) (k : Fin (numLevels (oneMaxFitness (n := n)))) :
    ((oneMaxUniformKernel P).toMeasure (escapeSet (oneMaxFitness (n := n)) k)).toReal =
      (1 / 2 : ℝ) ^ n * ((escapeSet (oneMaxFitness (n := n)) k).ncard : ℝ) := by
  rw [toReal_oneMaxUniformKernel_escapeSet, ncard_escapeSet_oneMax, Nat.cast_sum]

end AdaptiveOneMaxKernels

/-! ### 4. Concrete non-vacuity check on `Fin 3 → Bool` -/

section Witness

/-- Concrete witness on $X = \{0, 1\}^3$ with $N = 2$, $M = 2$, floor $\alpha' = 1 / 4$,
and `oneMaxSingleKernel`: verifies non-vacuity of the uniform floor $(\alpha')^3 = 1 / 64$,
transient initial level $\ell(P_0) < 3$, and a.s.\ monotonicity under `augmentedChainLaw`. -/
theorem exists_nontrivial_oneMax_witness :
    let U : GenKernelSpace (Fin 3 → Bool) 2 → Population (Fin 3 → Bool) 2 →
        GenKernelSpace (Fin 3 → Bool) 2 :=
      fun _ _ ↦ oneMaxSingleKernel (1 / 4) (by norm_num) (by norm_num)
    let G₀ : GenKernelSpace (Fin 3 → Bool) 2 :=
      oneMaxSingleKernel (1 / 4) (by norm_num) (by norm_num)
    ∃ (P₀ : Population (Fin 3 → Bool) 2) (hU : Measurable (Function.uncurry U)),
      HasUniformFloor ((1 / 4 : ℝ) ^ 3) (genKernelToPMF G₀ P₀) ∧
        levelNat (oneMaxFitness (n := 3)) 0 P₀ <
          (targetLevel (oneMaxFitness (n := 3)) 0).1 ∧
          (∀ᵐ ω ∂(augmentedChainLaw (Measure.dirac (P₀, G₀)) 2
              (defaultTopN (oneMaxFitness (n := 3))) U hU),
            Monotone (fun t ↦ levelNat (oneMaxFitness (n := 3)) 0 (ω t).1)) := by
  let U : GenKernelSpace (Fin 3 → Bool) 2 → Population (Fin 3 → Bool) 2 →
      GenKernelSpace (Fin 3 → Bool) 2 :=
    fun _ _ ↦ oneMaxSingleKernel (1 / 4) (by norm_num) (by norm_num)
  let G₀ : GenKernelSpace (Fin 3 → Bool) 2 :=
    oneMaxSingleKernel (1 / 4) (by norm_num) (by norm_num)
  let x₀ : Fin 3 → Bool := fun _ ↦ false
  let x₁ : Fin 3 → Bool := fun i ↦ decide (i = 0)
  have hne : x₀ ≠ x₁ := by
    intro h; have h0 : x₀ 0 = x₁ 0 := congrFun h 0; simp [x₀, x₁] at h0
  let P₀ : Population (Fin 3 → Bool) 2 := ⟨{x₀, x₁}, Finset.card_pair hne⟩
  have hU : Measurable (Function.uncurry U) := measurable_const
  refine ⟨P₀, hU, hasUniformFloor_oneMaxSingleKernel (by norm_num) (by norm_num) P₀, ?_, ?_⟩
  · have hfit₀ : eliteFitness (oneMaxFitness (n := 3)) P₀ ≤ 1 := by
      rw [eliteFitness_le_iff]; intro y hy
      rcases (by simpa [P₀] using hy : y = x₀ ∨ y = x₁) with rfl | rfl
      · rw [oneMaxFitness_apply, oneMaxWeight_all_false]; norm_num
      · have hw1 : oneMaxWeight x₁ = 1 := by
          have hf : Finset.univ.filter (fun i : Fin 3 ↦ x₁ i = true) = {0} := by ext i; simp [x₁]
          rw [oneMaxWeight_apply, hf, Finset.card_singleton]
        rw [oneMaxFitness_apply, hw1]; norm_num
    have hlt_K : eliteRank (oneMaxFitness (n := 3)) P₀ <
        targetLevel (oneMaxFitness (n := 3)) 0 := by
      rw [lt_targetLevel_iff (oneMaxFitness (n := 3)) le_rfl, levelVal_eliteRank,
        optimalFitness_oneMax]
      norm_num at hfit₀ ⊢; linarith
    rw [levelNat_def, level_def]; exact lt_of_le_of_lt (min_le_right _ _) hlt_K
  · exact (monotone_level_and_absorbing_augmentedChain (oneMaxFitness (n := 3)) 0
      (Measure.dirac (P₀, G₀)) (defaultTopN (oneMaxFitness (n := 3)))
      (isTopN_defaultTopN (oneMaxFitness (n := 3))) U hU).mono fun _ h ↦ h.1

end Witness

end Papers.arxiv_2607_22211
