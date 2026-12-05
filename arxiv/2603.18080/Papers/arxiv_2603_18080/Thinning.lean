module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Model
public import Papers.arxiv_2603_18080.Compression
import Papers.arxiv_2603_18080.ChiSquareBound
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# GRR Non-Optimality, the Thinning Principle, and Optimal GRR Mixtures

Formalization of Section 10 of Alex Shvets, *"Growing Alphabets in
Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
Equivariant Design"* (`arXiv:2603.18080v2`): fixed-composition risk, Definition 10.1
(`augGRRChannel`, `augGRREstimator`), Theorem 10.2 (`grrMixtureChannel`, `grrMixtureEstimator`,
`optimalSignalFrontier`, `optimalMixRisk`), Corollary 10.3 (`calibratedGRRRisk`), Example 10.4,
and Remark 10.5 (`nullRefinedAugGRRChannel`).

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`), Section 10.
-/

public section

open ProbabilityTheory InformationTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2603_18080

/-! ### Fixed-Composition Model and Additive Estimators -/

section FixedComposition

variable {X Y : Type*}

/-- Empirical composition $\theta_a = \frac{1}{n} |\{i : x_i = a\}|$ of input tuple $x$. -/
noncomputable def empiricalComp [DecidableEq X] {n : ℕ} (x : Fin n → X) (a : X) : ℝ :=
  (histOfTuple x a : ℝ) / (n : ℝ)

lemma empiricalComp_def [DecidableEq X] {n : ℕ} (x : Fin n → X) :
    empiricalComp x = fun a ↦ (histOfTuple x a : ℝ) / (n : ℝ) := by rfl

@[simp, grind =] lemma empiricalComp_apply [DecidableEq X] {n : ℕ} (x : Fin n → X) (a : X) :
    empiricalComp x a = (histOfTuple x a : ℝ) / (n : ℝ) := by rfl

/-- For $n \ge 1$, `empiricalComp x` lies in `SimplexSet`. -/
lemma empiricalComp_mem_simplexSet [Fintype X] [DecidableEq X] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) : empiricalComp x ∈ SimplexSet := by
  refine ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp only [empiricalComp_apply, ← Finset.sum_div]
  have hsum : (∑ a : X, (histOfTuple x a : ℝ)) = (n : ℝ) := by exact_mod_cast sum_histOfTuple x
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma empiricalComp_eq_sum_indicator [DecidableEq X] {n : ℕ} (x : Fin n → X) (a : X) :
    empiricalComp x a = (1 / (n : ℝ)) * ∑ i : Fin n, if x i = a then (1 : ℝ) else 0 := by
  rw [empiricalComp_apply, histOfTuple_def, Finset.sum_boole, Finset.card_filter,
    one_div_mul_eq_div]

/-- Tangent space $T_d = \{u \in \mathbb{R}^d : \sum_{a=1}^d u_a = 0\}$. -/
def SimplexTangent (d : ℕ) : Set (Fin d → ℝ) := {u | ∑ a : Fin d, u a = 0}

lemma simplexTangent_def (d : ℕ) : SimplexTangent d = {u | ∑ a : Fin d, u a = 0} := by rfl

@[simp, grind =] lemma mem_simplexTangent_iff {d : ℕ} {u : Fin d → ℝ} :
    u ∈ SimplexTangent d ↔ ∑ a : Fin d, u a = 0 := by rfl

/-- Fixed-composition output tuple distribution $\prod_{i=1}^n W(y_i \mid x_i)$. -/
def fixedCompTupleDist (W : X → Y → ℝ) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, W (x i) (y i)

lemma fixedCompTupleDist_def (W : X → Y → ℝ) {n : ℕ} (x : Fin n → X) :
    fixedCompTupleDist W x = fun y ↦ ∏ i : Fin n, W (x i) (y i) := by rfl

@[simp, grind =] lemma fixedCompTupleDist_apply (W : X → Y → ℝ) {n : ℕ} (x : Fin n → X)
    (y : Fin n → Y) : fixedCompTupleDist W x y = ∏ i : Fin n, W (x i) (y i) := by rfl

/-- Under a discrete Markov kernel `W`, `fixedCompTupleDist W x` is a probability
distribution. -/
theorem isProbDist_fixedCompTupleDist [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {n : ℕ} (x : Fin n → X) :
    IsProbDist (fixedCompTupleDist W x) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.prod_nonneg fun i _ ↦ hW.nonneg (x i) (y i), ?_⟩
  simp only [fixedCompTupleDist_apply]; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ hW.sum_eq_one (x i)

/-- Fixed-composition shuffled histogram law on `ValidHist n`. -/
def fixedCompHistDist [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (N : ValidHist (Y := Y) n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N), fixedCompTupleDist W x y

lemma fixedCompHistDist_def [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (N : ValidHist (Y := Y) n) :
    fixedCompHistDist W x N =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
        fixedCompTupleDist W x y := by rfl

/-- Under a discrete Markov kernel `W`, `fixedCompHistDist W x` is a probability
distribution on `ValidHist n`. -/
theorem isProbDist_fixedCompHistDist [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {n : ℕ} (x : Fin n → X) :
    IsProbDist (fixedCompHistDist W x) :=
  isProbDist_pushforward (isProbDist_fixedCompTupleDist hW x) tupleToHist

/-- Exact fixed-composition expectation of a histogram estimator `est`. -/
noncomputable def fixedCompMean [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (est : ValidHist (Y := Y) n → (X → ℝ)) (a : X) : ℝ :=
  ∑ N : ValidHist (Y := Y) n, fixedCompHistDist W x N * est N a

lemma fixedCompMean_def [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (est : ValidHist (Y := Y) n → (X → ℝ)) (a : X) :
    fixedCompMean W x est a =
      ∑ N : ValidHist (Y := Y) n, fixedCompHistDist W x N * est N a := by rfl

/-- Exact fixed-composition L² estimation risk $\mathbb{E}_x \|\widehat\theta - \theta\|_2^2$.
-/
noncomputable def fixedCompSqRisk [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) {n : ℕ} (x : Fin n → X) (est : ValidHist (Y := Y) n → (X → ℝ)) : ℝ :=
  ∑ N : ValidHist (Y := Y) n,
    fixedCompHistDist W x N * ∑ a : X, (est N a - empiricalComp x a) ^ 2

lemma fixedCompSqRisk_def [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) {n : ℕ} (x : Fin n → X) (est : ValidHist (Y := Y) n → (X → ℝ)) :
    fixedCompSqRisk W x est =
      ∑ N : ValidHist (Y := Y) n,
        fixedCompHistDist W x N * ∑ a : X, (est N a - empiricalComp x a) ^ 2 := by rfl

private lemma fixedCompHistDist_sum [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (F : ValidHist (Y := Y) n → ℝ) :
    ∑ N : ValidHist (Y := Y) n, fixedCompHistDist W x N * F N =
      ∑ y : Fin n → Y, fixedCompTupleDist W x y * F (tupleToHist y) := by
  simp only [fixedCompHistDist_def, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToHist) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hy ↦ by
    rw [(Finset.mem_filter.mp hy).2]

/-- Fixed-composition expectation expressed directly as a tuple sum. -/
theorem fixedCompMean_eq_tupleSum [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) {n : ℕ}
    (x : Fin n → X) (est : ValidHist (Y := Y) n → (X → ℝ)) (a : X) :
    fixedCompMean W x est a =
      ∑ y : Fin n → Y, fixedCompTupleDist W x y * est (tupleToHist y) a :=
  fixedCompHistDist_sum W x _

/-- Fixed-composition L² risk expressed directly as a tuple sum. -/
theorem fixedCompSqRisk_eq_tupleSum [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) {n : ℕ} (x : Fin n → X) (est : ValidHist (Y := Y) n → (X → ℝ)) :
    fixedCompSqRisk W x est =
      ∑ y : Fin n → Y,
        fixedCompTupleDist W x y * ∑ a : X, (est (tupleToHist y) a - empiricalComp x a) ^ 2 :=
  fixedCompHistDist_sum W x _

private lemma sum_fixedCompTupleDist_mul_single [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {n : ℕ} (x : Fin n → X) (i : Fin n) (g : Y → ℝ) :
    ∑ y : Fin n → Y, fixedCompTupleDist W x y * g (y i) = ∑ z : Y, W (x i) z * g z := by
  classical
  let f : Fin n → Y → ℝ := fun j z ↦ if j = i then W (x j) z * g z else W (x j) z
  have hprod : ∀ y, fixedCompTupleDist W x y * g (y i) = ∏ j, f j (y j) := fun y ↦ by
    rw [fixedCompTupleDist_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ W (x j) (y j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (y j)) (Finset.mem_univ i)]
    have h2 : ∏ j ∈ Finset.univ.erase i, f j (y j) =
        ∏ j ∈ Finset.univ.erase i, W (x j) (y j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [f, (Finset.mem_erase.mp hj).1]
    simp only [f, ↓reduceIte, h2]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have htail : ∏ j ∈ Finset.univ.erase i, ∑ z, f j z = 1 := Finset.prod_eq_one fun j hj ↦ by
    simp only [f, (Finset.mem_erase.mp hj).1, ↓reduceIte]; exact hW.sum_eq_one (x j)
  simp only [f, ↓reduceIte, htail, mul_one]

private lemma sum_fixedCompTupleDist_mul_pair_ne [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {n : ℕ} (x : Fin n → X) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (g₁ g₂ : Y → ℝ) :
    ∑ y : Fin n → Y, fixedCompTupleDist W x y * (g₁ (y i₁) * g₂ (y i₂)) =
      (∑ z : Y, W (x i₁) z * g₁ z) * (∑ z : Y, W (x i₂) z * g₂ z) := by
  classical
  let f : Fin n → Y → ℝ := fun j z ↦
    if j = i₁ then W (x j) z * g₁ z else if j = i₂ then W (x j) z * g₂ z else W (x j) z
  have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hprod : ∀ y, fixedCompTupleDist W x y * (g₁ (y i₁) * g₂ (y i₂)) = ∏ j, f j (y j) :=
    fun y ↦ by
      rw [fixedCompTupleDist_apply,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ W (x j) (y j)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun j ↦ W (x j) (y j)) hi₂,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (y j)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun j ↦ f j (y j)) hi₂]
      have h3 : ∏ j ∈ (Finset.univ.erase i₁).erase i₂, f j (y j) =
          ∏ j ∈ (Finset.univ.erase i₁).erase i₂, W (x j) (y j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
      simp only [f, ↓reduceIte, hne.symm, h3]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂]
  have h3 : ∏ j ∈ (Finset.univ.erase i₁).erase i₂, ∑ z, f j z = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp only [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
        (Finset.mem_erase.mp hj).1, ↓reduceIte]; exact hW.sum_eq_one (x j)
  simp only [f, ↓reduceIte, hne.symm, h3, mul_one]

/-- Exact fixed-composition unbiasedness for any per-user additive unbiased estimator. -/
theorem fixedCompMean_additive [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) {n : ℕ} (x : Fin n → X)
    (est : ValidHist (Y := Y) n → (X → ℝ)) (h : Y → X → ℝ)
    (hest : ∀ y : Fin n → Y, ∀ a : X,
      est (tupleToHist y) a = (1 / (n : ℝ)) * ∑ i : Fin n, h (y i) a)
    (hunb : ∀ u a : X, ∑ z : Y, W u z * h z a = if u = a then 1 else 0) (a : X) :
    fixedCompMean W x est a = empiricalComp x a := by
  rw [fixedCompMean_eq_tupleSum]
  have hterm : ∀ y : Fin n → Y, fixedCompTupleDist W x y * est (tupleToHist y) a =
      (1 / (n : ℝ)) * ∑ i : Fin n, fixedCompTupleDist W x y * h (y i) a := fun y ↦ by
    rw [hest, ← mul_assoc, mul_comm (fixedCompTupleDist W x y), mul_assoc, Finset.mul_sum]
  simp_rw [hterm]; rw [← Finset.mul_sum, empiricalComp_eq_sum_indicator]; congr 1
  rw [Finset.sum_comm]; simp_rw [sum_fixedCompTupleDist_mul_single hW x _ (fun z ↦ h z a), hunb]

/-- Exact fixed-composition L² risk formula for any per-user additive unbiased estimator. -/
theorem fixedCompSqRisk_additive [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) {n : ℕ} (x : Fin n → X)
    (est : ValidHist (Y := Y) n → (X → ℝ)) (h : Y → X → ℝ)
    (hest : ∀ y : Fin n → Y, ∀ a : X,
      est (tupleToHist y) a = (1 / (n : ℝ)) * ∑ i : Fin n, h (y i) a)
    (hunb : ∀ u a : X, ∑ z : Y, W u z * h z a = if u = a then 1 else 0) :
    fixedCompSqRisk W x est =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ((∑ z : Y, W (x i) z * ∑ a : X, h z a ^ 2) - 1) := by
  rw [fixedCompSqRisk_eq_tupleSum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hcoord : ∀ a : X,
      ∑ y : Fin n → Y,
          fixedCompTupleDist W x y * (est (tupleToHist y) a - empiricalComp x a) ^ 2 =
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n,
          ((∑ z : Y, W (x i) z * h z a ^ 2) - (if x i = a then (1 : ℝ) else 0)) := fun a ↦ by
    let g : Fin n → Y → ℝ := fun i z ↦ h z a - (if x i = a then (1 : ℝ) else 0)
    have hg_zero : ∀ i : Fin n, ∑ z : Y, W (x i) z * g i z = 0 := fun i ↦ by
      simp only [g, mul_sub, Finset.sum_sub_distrib, hunb, ← Finset.sum_mul,
        hW.sum_eq_one (x i), one_mul, sub_self]
    have hdiff : ∀ y : Fin n → Y,
        fixedCompTupleDist W x y * (est (tupleToHist y) a - empiricalComp x a) ^ 2 =
          (1 / (n : ℝ) ^ 2) * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            fixedCompTupleDist W x y * (g i₁ (y i₁) * g i₂ (y i₂)) := fun y ↦ by
      have h1 : est (tupleToHist y) a - empiricalComp x a =
          (1 / (n : ℝ)) * ∑ i : Fin n, g i (y i) := by
        rw [hest, empiricalComp_eq_sum_indicator, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [h1, mul_pow, one_div_pow, ← mul_assoc, mul_comm (fixedCompTupleDist W x y), mul_assoc]
      congr 1; rw [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₁ _ ↦ by simp_rw [Finset.mul_sum]
    simp_rw [hdiff]; rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hoff : ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ y : Fin n → Y, fixedCompTupleDist W x y * (g i₁ (y i₁) * g i₂ (y i₂)) = 0 :=
      Finset.sum_eq_zero fun i₂ hi₂ ↦ by
        rw [sum_fixedCompTupleDist_mul_pair_ne hW x (Finset.mem_erase.mp hi₂).1.symm,
          hg_zero i₁, zero_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), hoff, add_zero]
    simp_rw [← sq, sum_fixedCompTupleDist_mul_single hW x i₁ (fun z ↦ g i₁ z ^ 2)]
    have hsq : ∀ z, W (x i₁) z * g i₁ z ^ 2 = W (x i₁) z * h z a ^ 2 -
        2 * (if x i₁ = a then (1 : ℝ) else 0) * (W (x i₁) z * h z a) +
        (if x i₁ = a then (1 : ℝ) else 0) ^ 2 * W (x i₁) z := fun z ↦ by dsimp [g]; ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hunb, hW.sum_eq_one (x i₁)]; split_ifs <;> ring
  simp_rw [hcoord]; rw [← Finset.mul_sum, ← Finset.mul_sum (a := 1 / (n : ℝ) ^ 2)]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun a z ↦ W (x i) z * h z a ^ 2)]; simp

private def mapHist [Fintype Y] {Y' : Type*} [Fintype Y'] (e : Y ≃ Y') {n : ℕ}
    (N : ValidHist (Y := Y) n) : ValidHist (Y := Y') n :=
  ⟨fun z ↦ N.1 (e.symm z), by rw [Equiv.sum_comp e.symm]; exact N.2⟩

private lemma mapHist_tupleToHist [Fintype Y] [DecidableEq Y] {Y' : Type*} [Fintype Y']
    [DecidableEq Y'] (e : Y ≃ Y') {n : ℕ} (y : Fin n → Y) :
    mapHist e (tupleToHist y) = tupleToHist (e ∘ y) := by
  ext z; simp [mapHist, tupleToHist_apply, histOfTuple_def, (e.eq_symm_apply).symm]

private lemma fixedCompMean_equiv [Fintype Y] [DecidableEq Y] {Y' : Type*} [Fintype Y']
    [DecidableEq Y'] (e : Y ≃ Y') (W : X → Y' → ℝ) {n : ℕ} (x : Fin n → X)
    (est : ValidHist (Y := Y') n → (X → ℝ)) (a : X) :
    fixedCompMean (fun u z ↦ W u (e z)) x (fun N ↦ est (mapHist e N)) a =
      fixedCompMean W x est a := by
  rw [fixedCompMean_eq_tupleSum, fixedCompMean_eq_tupleSum]; simp_rw [mapHist_tupleToHist]
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ e) _ _ fun _ ↦ rfl

private lemma fixedCompSqRisk_equiv [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Y' : Type*} [Fintype Y'] [DecidableEq Y'] (e : Y ≃ Y') (W : X → Y' → ℝ) {n : ℕ}
    (x : Fin n → X) (est : ValidHist (Y := Y') n → (X → ℝ)) :
    fixedCompSqRisk (fun u z ↦ W u (e z)) x (fun N ↦ est (mapHist e N)) =
      fixedCompSqRisk W x est := by
  rw [fixedCompSqRisk_eq_tupleSum, fixedCompSqRisk_eq_tupleSum]; simp_rw [mapHist_tupleToHist]
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ e) _ _ fun _ ↦ rfl

end FixedComposition

/-! ### Definition 10.1: Augmented GRR Channels -/

section AugmentedGRR

/-- GRR off-diagonal probability $\beta_\lambda = 1 / (\lambda + d - 1)$. -/
noncomputable def grrBeta (d : ℕ) (lam : ℝ) : ℝ := 1 / (lam + (d : ℝ) - 1)
lemma grrBeta_def (d : ℕ) (lam : ℝ) : grrBeta d lam = 1 / (lam + (d : ℝ) - 1) := by rfl

/-- GRR diagonal excess $\eta_\lambda = (\lambda - 1) / (\lambda + d - 1)$. -/
noncomputable def grrEta (d : ℕ) (lam : ℝ) : ℝ := (lam - 1) / (lam + (d : ℝ) - 1)
lemma grrEta_def (d : ℕ) (lam : ℝ) : grrEta d lam = (lam - 1) / (lam + (d : ℝ) - 1) := by rfl

/-- Canonical pairwise $\chi^2$ budget $C_\lambda = (\lambda - 1)^2 (\lambda + 1) /
(\lambda (\lambda + d - 1))$. -/
noncomputable def grrBudget (d : ℕ) (lam : ℝ) : ℝ :=
  (lam - 1) ^ 2 * (lam + 1) / (lam * (lam + (d : ℝ) - 1))
lemma grrBudget_def (d : ℕ) (lam : ℝ) :
    grrBudget d lam = (lam - 1) ^ 2 * (lam + 1) / (lam * (lam + (d : ℝ) - 1)) := by rfl

lemma grrDen_pos {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) : 0 < lam + (d : ℝ) - 1 := by
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

lemma grrBeta_pos {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) : 0 < grrBeta d lam :=
  one_div_pos.mpr (grrDen_pos hd hlam)

lemma grrEta_pos {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 1 < lam) : 0 < grrEta d lam :=
  div_pos (by linarith) (grrDen_pos hd (by linarith))

lemma grrBudget_pos {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 1 < lam) : 0 < grrBudget d lam :=
  div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
    (mul_pos (by linarith) (grrDen_pos hd (by linarith)))

lemma grrBeta_add_grrEta (d : ℕ) (lam : ℝ) :
    grrBeta d lam + grrEta d lam = lam / (lam + (d : ℝ) - 1) := by
  rw [grrBeta_def, grrEta_def, ← add_div]; congr 1; ring

lemma mul_grrBeta_add_grrEta {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    (d : ℝ) * grrBeta d lam + grrEta d lam = 1 := by
  have hden : lam + (d : ℝ) - 1 ≠ 0 := (grrDen_pos hd hlam).ne'
  rw [grrBeta_def, grrEta_def]; field_simp; ring

private lemma sum_grrBlock {d : ℕ} (lam : ℝ) (u : Fin d) (f : Fin d → ℝ) :
    ∑ y : Fin d, (grrBeta d lam + if y = u then grrEta d lam else 0) * f y =
      grrBeta d lam * ∑ y : Fin d, f y + grrEta d lam * f u := by
  simp [add_mul, ite_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma sum_grrBlock_one {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) (u : Fin d) :
    ∑ y : Fin d, (grrBeta d lam + if y = u then grrEta d lam else 0) = 1 := by
  have h := sum_grrBlock lam u (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith [mul_grrBeta_add_grrEta hd hlam]

private lemma sum_fin_ne_pair {d : ℕ} {a b : Fin d} (hab : a ≠ b) (f : Fin d → ℝ)
    (h : ∀ y : Fin d, y ≠ a → y ≠ b → f y = 0) : ∑ y : Fin d, f y = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
    Finset.sum_eq_zero fun y hy ↦ h y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      (Finset.mem_erase.mp hy).1, add_zero]

private lemma sum_centered_indicator_sq {d : ℕ} (hd : 1 ≤ d) (y : Fin d) (c : ℝ) :
    ∑ a : Fin d, (1 / (d : ℝ) + c * ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ))) ^ 2 =
      1 / (d : ℝ) + c ^ 2 * (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ a : Fin d,
      (1 / (d : ℝ) + c * ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ))) ^ 2 =
        (1 / (d : ℝ)) ^ 2 +
          2 * (1 / (d : ℝ)) * c * ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) +
          c ^ 2 * ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 := fun a ↦ by ring
  have h0 : ∑ a : Fin d, ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]; simp [mul_inv_cancel₀ hd0]
  have h2 : ∑ a : Fin d, ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 =
      ((d : ℝ) - 1) / (d : ℝ) := by
    have hsq : ∀ a : Fin d, ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) ^ 2 =
        (if y = a then (1 : ℝ) else 0) -
          2 * (1 / (d : ℝ)) * (if y = a then (1 : ℝ) else 0) + (1 / (d : ℝ)) ^ 2 :=
      fun a ↦ by split_ifs <;> ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; field_simp; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h0, h2, mul_zero, add_zero]; field_simp

/-- Augmented GRR channel $W^{\mathrm{aug}}_{d,p,\lambda} : \mathrm{Fin}\,d \to
\Delta(\mathrm{Option}(\mathrm{Fin}\,d))$ (Definition 10.1). -/
noncomputable def augGRRChannel (d : ℕ) (p lam : ℝ) (x : Fin d) : Option (Fin d) → ℝ
  | some y => p * (if y = x then lam / (lam + (d : ℝ) - 1) else 1 / (lam + (d : ℝ) - 1))
  | none => 1 - p
lemma augGRRChannel_def (d : ℕ) (p lam : ℝ) (x : Fin d) :
    augGRRChannel d p lam x = fun o ↦ match o with
      | some y => p * (if y = x then lam / (lam + (d : ℝ) - 1) else 1 / (lam + (d : ℝ) - 1))
      | none => 1 - p := by rfl
@[simp, grind =] lemma augGRRChannel_some (d : ℕ) (p lam : ℝ) (x y : Fin d) :
    augGRRChannel d p lam x (some y) =
      p * (if y = x then lam / (lam + (d : ℝ) - 1) else 1 / (lam + (d : ℝ) - 1)) := by rfl
@[simp, grind =] lemma augGRRChannel_none (d : ℕ) (p lam : ℝ) (x : Fin d) :
    augGRRChannel d p lam x none = 1 - p := by rfl

private lemma augGRRChannel_some_eq_beta_eta (d : ℕ) (p lam : ℝ) (x y : Fin d) :
    augGRRChannel d p lam x (some y) =
      p * (grrBeta d lam + if y = x then grrEta d lam else 0) := by
  rw [augGRRChannel_some, grrBeta_def, grrEta_def]; split_ifs
  · congr 1; rw [← add_div]; ring
  · simp

/-- `augGRRChannel d p lam` is a discrete Markov kernel for $d \ge 1$, $p \in [0, 1]$,
$\lambda > 0$. -/
theorem augGRRChannel_isDiscreteMarkovKernel {d : ℕ} (hd : 1 ≤ d) {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 < lam) :
    IsDiscreteMarkovKernel (augGRRChannel d p lam) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]; have hden := grrDen_pos hd hlam
  refine ⟨fun x o ↦ ?_, fun x ↦ ?_⟩
  · cases o with
    | none => simp only [augGRRChannel_none]; linarith
    | some y => simp only [augGRRChannel_some]; refine mul_nonneg hp0 ?_; split_ifs <;> positivity
  · rw [Fintype.sum_option, augGRRChannel_none]
    simp_rw [augGRRChannel_some_eq_beta_eta, ← Finset.mul_sum, sum_grrBlock_one hd hlam]; ring

/-- Strict positivity (`HasFullSupport`) of `augGRRChannel d p lam` when $0 < p < 1$,
$\lambda > 0$. -/
theorem augGRRChannel_hasFullSupport {d : ℕ} (hd : 1 ≤ d) {p lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) :
    HasFullSupport (augGRRChannel d p lam) := by
  have hden := grrDen_pos hd hlam; intro x o; cases o with
  | none => simp only [augGRRChannel_none]; linarith
  | some y => simp only [augGRRChannel_some]; refine mul_pos hp0 ?_; split_ifs <;> positivity

/-- Augmented GRR with parameter $\lambda > 1$ is $(\ln \lambda)$-LDP for every $p \in [0, 1]$. -/
theorem augGRRChannel_isLDP {d : ℕ} (hd : 1 ≤ d) {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 1 < lam) :
    IsLDP (augGRRChannel d p lam) (Real.log lam) := by
  refine ⟨augGRRChannel_isDiscreteMarkovKernel hd hp0 hp1 (by linarith), fun x x' o ↦ ?_⟩
  rw [Real.exp_log (by linarith)]; have hden := grrDen_pos hd (by linarith); cases o with
  | none => simp only [augGRRChannel_none]; nlinarith
  | some y =>
    simp only [augGRRChannel_some]; rw [← mul_assoc, mul_comm lam p, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp0; split_ifs
    · exact le_mul_of_one_le_left (by positivity) hlam.le
    · rw [mul_one_div, le_div_iff₀ hden, div_mul_cancel₀ _ hden.ne']
    · rw [div_le_iff₀ hden, mul_assoc, div_mul_cancel₀ _ hden.ne']; nlinarith
    · exact le_mul_of_one_le_left (by positivity) hlam.le

/-- Exact canonical pairwise $\chi^2$ divergence of `augGRRChannel`: $p C_\lambda$ for
$a \ne b$ (Definition 10.1 / Theorem 10.2(i)). -/
theorem augGRRChannel_pairwiseChiSq {d : ℕ} {p lam : ℝ} (hp0 : 0 ≤ p) (hlam : 1 < lam)
    {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq (augGRRChannel d p lam) a b = p * grrBudget d lam := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos a)
  have hden : lam + (d : ℝ) - 1 ≠ 0 := (grrDen_pos hd (by linarith)).ne'
  have hl0 : lam ≠ 0 := by linarith
  rw [pairwiseChiSq_def, Fintype.sum_option]
  simp only [augGRRChannel_none, sub_self, zero_pow two_ne_zero, zero_div, zero_add]
  rw [sum_fin_ne_pair hab _ fun y hya hyb ↦ by simp [augGRRChannel_some, hya, hyb]]
  simp only [augGRRChannel_some, ↓reduceIte, hab, hab.symm, grrBudget_def]
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp
  · field_simp; ring

/-- Compatibility of `augGRRChannel` with `ChiSquareBound` (`maxPairwiseChiSq_le_of_isLDP`). -/
theorem augGRRChannel_maxPairwiseChiSq_le_of_isLDP {d : ℕ} (hd : 2 ≤ d) {p lam ε₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam : 1 < lam) (hle : lam ≤ Real.exp ε₀) :
    maxPairwiseChiSq (augGRRChannel d p lam) ≤ (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hLDP : IsLDP (augGRRChannel d p lam) ε₀ :=
    ⟨augGRRChannel_isDiscreteMarkovKernel hd1 hp0.le hp1.le (by linarith), fun x x' o ↦
      (augGRRChannel_isLDP hd1 hp0.le hp1.le hlam).le_exp_mul x x' o |>.trans <| by
        rw [Real.exp_log (by linarith)]; exact mul_le_mul_of_nonneg_right hle
          ((augGRRChannel_isDiscreteMarkovKernel hd1 hp0.le hp1.le (by linarith)).nonneg x' o)⟩
  exact maxPairwiseChiSq_le_of_isLDP hLDP (augGRRChannel_hasFullSupport hd1 hp0 hp1 (by linarith))

/-- Pushforward likelihood-ratio integral identity for `augGRRChannel` (`Compression`). -/
theorem augGRRChannel_integral_lrPushforwardMeasure {d : ℕ} {p lam : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam : 1 < lam) {a b : Fin d} (hab : a ≠ b)
    (hK : IsDiscreteMarkovKernel (augGRRChannel d p lam)) :
    ∫ r, (r - 1) ^ 2 ∂(lrPushforwardMeasure (augGRRChannel d p lam) hK a b) =
      p * grrBudget d lam := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos a)
  rw [integral_sq_sub_one_lrPushforwardMeasure hK
      (augGRRChannel_hasFullSupport hd hp0 hp1 (by linarith)) a b,
    augGRRChannel_pairwiseChiSq hp0.le hlam hab]

/-- Affine-projected unbiased inverse estimator on `ValidHist (Y := Option (Fin d)) n` for
`augGRRChannel d p lam`. -/
noncomputable def augGRREstimator (d : ℕ) (p lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := Option (Fin d)) n) (a : Fin d) : ℝ :=
  1 / (d : ℝ) + (1 / (p * grrEta d lam)) *
    ((N.1 (some a) : ℝ) / (n : ℝ) -
      (∑ y : Fin d, (N.1 (some y) : ℝ)) / ((n : ℝ) * (d : ℝ)))
lemma augGRREstimator_def (d : ℕ) (p lam : ℝ) {n : ℕ}
    (N : ValidHist (Y := Option (Fin d)) n) (a : Fin d) :
    augGRREstimator d p lam N a =
      1 / (d : ℝ) + (1 / (p * grrEta d lam)) *
        ((N.1 (some a) : ℝ) / (n : ℝ) -
          (∑ y : Fin d, (N.1 (some y) : ℝ)) / ((n : ℝ) * (d : ℝ))) := by rfl

end AugmentedGRR

/-! ### Theorem 10.2(i)–(ii): GRR Mixtures and Projected Inverse Estimator -/

section GRRMixtures

/-- GRR mixture channel on $(\mathrm{Fin}\,m \times \mathrm{Fin}\,d) \oplus Z$ (Theorem 10.2). -/
noncomputable def grrMixtureChannel (d : ℕ) {m : ℕ} {Z : Type*} (p lam : Fin m → ℝ)
    (r : Z → ℝ) (x : Fin d) : (Fin m × Fin d) ⊕ Z → ℝ
  | Sum.inl (i, y) => p i * (grrBeta d (lam i) + if y = x then grrEta d (lam i) else 0)
  | Sum.inr z => r z
lemma grrMixtureChannel_def (d : ℕ) {m : ℕ} {Z : Type*} (p lam : Fin m → ℝ) (r : Z → ℝ)
    (x : Fin d) :
    grrMixtureChannel d p lam r x = fun o ↦ match o with
      | Sum.inl (i, y) => p i * (grrBeta d (lam i) + if y = x then grrEta d (lam i) else 0)
      | Sum.inr z => r z := by rfl
@[simp, grind =] lemma grrMixtureChannel_inl (d : ℕ) {m : ℕ} {Z : Type*} (p lam : Fin m → ℝ)
    (r : Z → ℝ) (x : Fin d) (i : Fin m) (y : Fin d) :
    grrMixtureChannel d p lam r x (Sum.inl (i, y)) =
      p i * (grrBeta d (lam i) + if y = x then grrEta d (lam i) else 0) := by rfl
@[simp, grind =] lemma grrMixtureChannel_inr (d : ℕ) {m : ℕ} {Z : Type*} (p lam : Fin m → ℝ)
    (r : Z → ℝ) (x : Fin d) (z : Z) :
    grrMixtureChannel d p lam r x (Sum.inr z) = r z := by rfl

/-- `grrMixtureChannel` is a discrete Markov kernel. -/
theorem grrMixtureChannel_isDiscreteMarkovKernel {d m : ℕ} {Z : Type*} [Fintype Z]
    (hd : 1 ≤ d) {p lam : Fin m → ℝ} {r : Z → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hlam : ∀ i, 1 < lam i) (hr : ∀ z, 0 ≤ r z)
    (hsum : ∑ i : Fin m, p i + ∑ z : Z, r z = 1) :
    IsDiscreteMarkovKernel (grrMixtureChannel d p lam r) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]; refine ⟨fun x o ↦ ?_, fun x ↦ ?_⟩
  · rcases o with ⟨i, y⟩ | z
    · have hb := grrBeta_pos hd (lam := lam i) (by linarith [hlam i])
      have he := grrEta_pos hd (hlam i); refine mul_nonneg (hp i) ?_; split_ifs <;> linarith
    · exact hr z
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hblk : ∀ i : Fin m, ∑ y : Fin d, grrMixtureChannel d p lam r x (Sum.inl (i, y)) = p i :=
      fun i ↦ by
        simp_rw [grrMixtureChannel_inl, ← Finset.mul_sum,
          sum_grrBlock_one hd (lam := lam i) (by linarith [hlam i]), mul_one]
    simp_rw [hblk, grrMixtureChannel_inr]; exact hsum

/-- `grrMixtureChannel` has full support when all weights $p_i > 0$ and $r_z > 0$. -/
theorem grrMixtureChannel_hasFullSupport {d m : ℕ} (hd : 1 ≤ d) {Z : Type*}
    {p lam : Fin m → ℝ} {r : Z → ℝ} (hp : ∀ i, 0 < p i) (hlam : ∀ i, 1 < lam i)
    (hr : ∀ z, 0 < r z) :
    HasFullSupport (grrMixtureChannel d p lam r) := by
  intro x o; rcases o with ⟨i, y⟩ | z
  · have hb := grrBeta_pos hd (lam := lam i) (by linarith [hlam i])
    have he := grrEta_pos hd (hlam i); refine mul_pos (hp i) ?_; split_ifs <;> linarith
  · exact hr z

/-- **Theorem 10.2(i)**: for $a \ne b$, the pairwise $\chi^2$ divergence
of a GRR mixture equals $\sum_{i=1}^m p_i C_{\lambda_i}$. -/
theorem grrMixtureChannel_pairwiseChiSq {d m : ℕ} {Z : Type*} [Fintype Z]
    {p lam : Fin m → ℝ} (r : Z → ℝ) (hp : ∀ i, 0 ≤ p i) (hlam : ∀ i, 1 < lam i)
    {a b : Fin d} (hab : a ≠ b) :
    pairwiseChiSq (grrMixtureChannel d p lam r) a b = ∑ i : Fin m, p i * grrBudget d (lam i) := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos a)
  rw [pairwiseChiSq_def, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hnull : ∑ z : Z, (grrMixtureChannel d p lam r b (Sum.inr z) -
      grrMixtureChannel d p lam r a (Sum.inr z)) ^ 2 /
        grrMixtureChannel d p lam r a (Sum.inr z) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by simp
  rw [hnull, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : lam i + (d : ℝ) - 1 ≠ 0 := (grrDen_pos hd (by linarith [hlam i])).ne'
  have hl0 : lam i ≠ 0 := by linarith [hlam i]
  rw [sum_fin_ne_pair hab _ fun y hya hyb ↦ by simp [grrMixtureChannel_inl, hya, hyb]]
  simp only [grrMixtureChannel_inl, ↓reduceIte, hab, hab.symm, add_zero]
  rw [grrBeta_add_grrEta, grrBeta_def, grrBudget_def]
  rcases eq_or_lt_of_le (hp i) with hi0 | hipos
  · rw [← hi0]; simp
  · field_simp; ring

/-- Signal coefficient $S = \sum_{i=1}^m p_i \eta_{\lambda_i}^2$ of a GRR mixture. -/
noncomputable def grrMixtureSignal (d : ℕ) {m : ℕ} (p lam : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, p i * (grrEta d (lam i)) ^ 2
lemma grrMixtureSignal_def (d : ℕ) {m : ℕ} (p lam : Fin m → ℝ) :
    grrMixtureSignal d p lam = ∑ i : Fin m, p i * (grrEta d (lam i)) ^ 2 := by rfl

/-- `grrMixtureSignal d p lam > 0` holds iff at least one block has $p_i > 0$. -/
lemma grrMixtureSignal_pos_iff {d m : ℕ} (hd : 1 ≤ d) {p lam : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hlam : ∀ i, 1 < lam i) :
    0 < grrMixtureSignal d p lam ↔ ∃ i : Fin m, 0 < p i := by
  constructor
  · intro hS; by_contra hno; push Not at hno
    have hz : grrMixtureSignal d p lam = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [le_antisymm (hno i) (hp i), zero_mul]
    linarith
  · rintro ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (sq_pos_of_pos (grrEta_pos hd (hlam i₀)))⟩

/-- Affine-projected unbiased inverse estimator $\widetilde\theta$. -/
noncomputable def grrMixtureEstimator (d : ℕ) {m : ℕ} {Z : Type*} [Fintype Z]
    (p lam : Fin m → ℝ) {n : ℕ}
    (N : ValidHist (Y := (Fin m × Fin d) ⊕ Z) n) (a : Fin d) : ℝ :=
  1 / (d : ℝ) + (1 / grrMixtureSignal d p lam) * ∑ i : Fin m, grrEta d (lam i) *
    ((N.1 (Sum.inl (i, a)) : ℝ) / (n : ℝ) -
      (∑ y : Fin d, (N.1 (Sum.inl (i, y)) : ℝ)) / ((n : ℝ) * (d : ℝ)))
lemma grrMixtureEstimator_def (d : ℕ) {m : ℕ} {Z : Type*} [Fintype Z] (p lam : Fin m → ℝ)
    {n : ℕ} (N : ValidHist (Y := (Fin m × Fin d) ⊕ Z) n) (a : Fin d) :
    grrMixtureEstimator d p lam N a =
      1 / (d : ℝ) + (1 / grrMixtureSignal d p lam) * ∑ i : Fin m, grrEta d (lam i) *
        ((N.1 (Sum.inl (i, a)) : ℝ) / (n : ℝ) -
          (∑ y : Fin d, (N.1 (Sum.inl (i, y)) : ℝ)) / ((n : ℝ) * (d : ℝ))) := by rfl

private noncomputable def grrMixtureUserScore (d : ℕ) {m : ℕ} (Z : Type*)
    (p lam : Fin m → ℝ) : (Fin m × Fin d) ⊕ Z → Fin d → ℝ
  | Sum.inl (i, y), a => 1 / (d : ℝ) + (grrEta d (lam i) / grrMixtureSignal d p lam) *
      ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ))
  | Sum.inr _, _ => 1 / (d : ℝ)

private lemma grrMixtureEstimator_tupleToHist {d m : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (p lam : Fin m → ℝ) {n : ℕ} (hn : 1 ≤ n) (y : Fin n → (Fin m × Fin d) ⊕ Z) (a : Fin d) :
    grrMixtureEstimator d p lam (tupleToHist y) a =
      (1 / (n : ℝ)) * ∑ t : Fin n, grrMixtureUserScore d Z p lam (y t) a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : (Fin m × Fin d) ⊕ Z → ℝ := fun o ↦ match o with
    | Sum.inl (i, z) => (grrEta d (lam i) / grrMixtureSignal d p lam) *
        ((if z = a then (1 : ℝ) else 0) - 1 / (d : ℝ))
    | Sum.inr _ => 0
  have hscore : ∀ t : Fin n, grrMixtureUserScore d Z p lam (y t) a = 1 / (d : ℝ) + c (y t) :=
    fun t ↦ by cases y t <;> simp [grrMixtureUserScore, c]
  simp_rw [hscore, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel hn0, one_mul,
    sum_tuple_eq_sum_tupleToHist y c, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hnull : ∑ z : Z, ((tupleToHist y).1 (Sum.inr z) : ℝ) * c (Sum.inr z) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by simp [c]
  rw [hnull, add_zero, grrMixtureEstimator_def, Finset.mul_sum]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [c]
  simp_rw [mul_left_comm _ (grrEta d (lam i) / grrMixtureSignal d p lam), ← Finset.mul_sum,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ← Finset.sum_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma grrMixtureUserScore_unbiased {d m : ℕ} {Z : Type*} [Fintype Z]
    (hd : 1 ≤ d) {p lam : Fin m → ℝ} {r : Z → ℝ} (hlam : ∀ i, 1 < lam i)
    (hsum : ∑ i : Fin m, p i + ∑ z : Z, r z = 1) (hS : grrMixtureSignal d p lam ≠ 0)
    (u a : Fin d) :
    ∑ o : (Fin m × Fin d) ⊕ Z,
      grrMixtureChannel d p lam r u o * grrMixtureUserScore d Z p lam o a =
      if u = a then 1 else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hblk : ∀ i : Fin m, ∑ y : Fin d, grrMixtureChannel d p lam r u (Sum.inl (i, y)) *
      grrMixtureUserScore d Z p lam (Sum.inl (i, y)) a =
      p i * (1 / (d : ℝ)) + p i * (grrEta d (lam i)) ^ 2 / grrMixtureSignal d p lam *
        ((if u = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) := fun i ↦ by
    have hden : lam i + (d : ℝ) - 1 ≠ 0 := (grrDen_pos hd (by linarith [hlam i])).ne'
    simp_rw [grrMixtureChannel_inl, grrMixtureUserScore, mul_assoc, ← Finset.mul_sum,
      sum_grrBlock]
    have h1 : ∑ y : Fin d, (1 / (d : ℝ) + (grrEta d (lam i) / grrMixtureSignal d p lam) *
        ((if y = a then (1 : ℝ) else 0) - 1 / (d : ℝ))) = 1 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div_cancel hd0, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [Finset.sum_ite_eq', mul_inv_cancel₀ hd0]
    rw [h1, grrBeta_def, grrEta_def]; field_simp; ring
  simp_rw [hblk, grrMixtureChannel_inr, grrMixtureUserScore, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_div]
  change (∑ i, p i) * (1 / (d : ℝ)) + grrMixtureSignal d p lam / grrMixtureSignal d p lam *
      ((if u = a then (1 : ℝ) else 0) - 1 / (d : ℝ)) + (∑ z, r z) * (1 / (d : ℝ)) = _
  rw [div_self hS]; linarith [show (∑ i, p i) * (1 / (d : ℝ)) + (∑ z, r z) * (1 / (d : ℝ)) =
    1 / (d : ℝ) by rw [← add_mul, hsum, one_mul]]

private lemma grrMixtureUserScore_sq_sum {d m : ℕ} {Z : Type*} [Fintype Z]
    (hd : 1 ≤ d) {p lam : Fin m → ℝ} {r : Z → ℝ} (hlam : ∀ i, 1 < lam i)
    (hsum : ∑ i : Fin m, p i + ∑ z : Z, r z = 1) (hS : grrMixtureSignal d p lam ≠ 0)
    (u : Fin d) :
    ∑ o : (Fin m × Fin d) ⊕ Z,
      grrMixtureChannel d p lam r u o * ∑ a : Fin d, grrMixtureUserScore d Z p lam o a ^ 2 =
      1 / (d : ℝ) + ((d : ℝ) - 1) / ((d : ℝ) * grrMixtureSignal d p lam) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hblk : ∀ i : Fin m, ∑ y : Fin d, grrMixtureChannel d p lam r u (Sum.inl (i, y)) *
      ∑ a : Fin d, grrMixtureUserScore d Z p lam (Sum.inl (i, y)) a ^ 2 =
      p i * (1 / (d : ℝ) + (grrEta d (lam i) / grrMixtureSignal d p lam) ^ 2 *
        (((d : ℝ) - 1) / (d : ℝ))) := fun i ↦ by
    simp_rw [grrMixtureUserScore, sum_centered_indicator_sq hd, ← Finset.sum_mul,
      grrMixtureChannel_inl, ← Finset.mul_sum,
      sum_grrBlock_one hd (lam := lam i) (by linarith [hlam i]), mul_one]
  simp_rw [hblk, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, grrMixtureChannel_inr,
    grrMixtureUserScore, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul]
  have hsig : ∑ i : Fin m, p i * ((grrEta d (lam i) / grrMixtureSignal d p lam) ^ 2 *
      (((d : ℝ) - 1) / (d : ℝ))) = ((d : ℝ) - 1) / ((d : ℝ) * grrMixtureSignal d p lam) := by
    have hterm : ∀ i : Fin m, p i * ((grrEta d (lam i) / grrMixtureSignal d p lam) ^ 2 *
        (((d : ℝ) - 1) / (d : ℝ))) = (((d : ℝ) - 1) / ((d : ℝ) * grrMixtureSignal d p lam ^ 2)) *
          (p i * grrEta d (lam i) ^ 2) := fun i ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    change (((d : ℝ) - 1) / ((d : ℝ) * grrMixtureSignal d p lam ^ 2)) *
      grrMixtureSignal d p lam = _; field_simp
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (d : ℝ) * (1 / (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by field_simp
  have hpz : (∑ i, p i) * (1 / (d : ℝ)) + (∑ z, r z) * (1 / (d : ℝ)) = 1 / (d : ℝ) := by
    rw [← add_mul, hsum, one_mul]
  rw [h1] at *; linarith

/-- **Theorem 10.2(ii)**:
when $S > 0$, `grrMixtureEstimator` sums to $1$ ($\widetilde\theta - \theta \in T_d$), is
unbiased, and has exact risk $\frac{d - 1}{n d} \left(\frac{1}{S} - 1\right)$. -/
theorem grrMixtureEstimator_properties {d m n : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hd : 1 ≤ d) (hn : 1 ≤ n) {p lam : Fin m → ℝ} {r : Z → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hlam : ∀ i, 1 < lam i) (hr : ∀ z, 0 ≤ r z)
    (hsum : ∑ i : Fin m, p i + ∑ z : Z, r z = 1)
    (hS : 0 < grrMixtureSignal d p lam) (x : Fin n → Fin d) :
    (∀ N : ValidHist (Y := (Fin m × Fin d) ⊕ Z) n,
      (∑ a : Fin d, grrMixtureEstimator d p lam N a = 1) ∧
        (grrMixtureEstimator d p lam N - empiricalComp x ∈ SimplexTangent d)) ∧
    (∀ a : Fin d,
      fixedCompMean (grrMixtureChannel d p lam r) x (grrMixtureEstimator d p lam) a =
        empiricalComp x a) ∧
    fixedCompSqRisk (grrMixtureChannel d p lam r) x (grrMixtureEstimator d p lam) =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / grrMixtureSignal d p lam - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_one : ∀ N : ValidHist (Y := (Fin m × Fin d) ⊕ Z) n,
      ∑ a : Fin d, grrMixtureEstimator d p lam N a = 1 := fun N ↦ by
    simp_rw [grrMixtureEstimator_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hd0, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring, mul_zero, add_zero]
  have hK := grrMixtureChannel_isDiscreteMarkovKernel hd hp hlam hr hsum
  refine ⟨fun N ↦ ⟨hsum_one N, ?_⟩, fun a ↦ ?_, ?_⟩
  · rw [mem_simplexTangent_iff]; simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_one N,
      (empiricalComp_mem_simplexSet hn x).2, sub_self]
  · exact fixedCompMean_additive hK x (grrMixtureEstimator d p lam)
      (grrMixtureUserScore d Z p lam)
      (fun y b ↦ grrMixtureEstimator_tupleToHist p lam hn y b)
      (fun u b ↦ grrMixtureUserScore_unbiased hd hlam hsum hS.ne' u b) a
  · rw [fixedCompSqRisk_additive hK x (grrMixtureEstimator d p lam)
        (grrMixtureUserScore d Z p lam)
        (fun y b ↦ grrMixtureEstimator_tupleToHist p lam hn y b)
        (fun u b ↦ grrMixtureUserScore_unbiased hd hlam hsum hS.ne' u b)]
    simp_rw [grrMixtureUserScore_sq_sum hd hlam hsum hS.ne']
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

private def optToMixEquiv (d : ℕ) : Option (Fin d) ≃ (Fin 1 × Fin d) ⊕ Unit where
  toFun | some y => Sum.inl (0, y) | none => Sum.inr ()
  invFun | Sum.inl (_, y) => some y | Sum.inr () => none
  left_inv o := by cases o <;> rfl
  right_inv o := by
    cases o with | inl p => rcases p with ⟨i, y⟩; rw [Fin.eq_zero i] | inr u => cases u; rfl

/-- Exact unbiasedness, tangent membership, and fixed-composition risk of `augGRREstimator`. -/
theorem augGRREstimator_properties {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {p lam : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hlam : 1 < lam) (x : Fin n → Fin d) :
    (∀ N : ValidHist (Y := Option (Fin d)) n,
      (∑ a : Fin d, augGRREstimator d p lam N a = 1) ∧
        (augGRREstimator d p lam N - empiricalComp x ∈ SimplexTangent d)) ∧
    (∀ a : Fin d, fixedCompMean (augGRRChannel d p lam) x (augGRREstimator d p lam) a =
      empiricalComp x a) ∧
    fixedCompSqRisk (augGRRChannel d p lam) x (augGRREstimator d p lam) =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / (p * (grrEta d lam) ^ 2) - 1) := by
  let pm : Fin 1 → ℝ := fun _ ↦ p; let lm : Fin 1 → ℝ := fun _ ↦ lam
  let rm : Unit → ℝ := fun _ ↦ 1 - p
  have hS : grrMixtureSignal d pm lm = p * (grrEta d lam) ^ 2 := by
    simp [grrMixtureSignal_def, pm, lm]
  have hS_pos : 0 < grrMixtureSignal d pm lm :=
    hS ▸ mul_pos hp0 (sq_pos_of_pos (grrEta_pos hd hlam))
  have hm := grrMixtureEstimator_properties hd hn (p := pm) (lam := lm) (r := rm)
    (fun _ ↦ hp0.le) (fun _ ↦ hlam) (fun _ ↦ by linarith) (by simp [pm, rm]) hS_pos x
  have hch : augGRRChannel d p lam =
      fun u o ↦ grrMixtureChannel d pm lm rm u (optToMixEquiv d o) := by
    ext u o; cases o with
    | none => simp [optToMixEquiv, rm]
    | some y => rw [augGRRChannel_some_eq_beta_eta]; simp [optToMixEquiv, pm, lm]
  have hest : (augGRREstimator d p lam (n := n)) =
      fun N ↦ grrMixtureEstimator d pm lm (mapHist (optToMixEquiv d) N) := by
    ext N a; have he0 := (grrEta_pos hd hlam).ne'; have hp0' := hp0.ne'
    rw [augGRREstimator_def, grrMixtureEstimator_def, hS, Fin.sum_univ_one]
    simp only [mapHist, optToMixEquiv, Equiv.coe_fn_symm_mk, lm]
    rw [← mul_assoc]; congr 1; field_simp
  rw [hch, hest]
  refine ⟨fun N ↦ hm.1 (mapHist (optToMixEquiv d) N), fun a ↦ ?_, ?_⟩
  · rw [fixedCompMean_equiv (optToMixEquiv d)]; exact hm.2.1 a
  · rw [fixedCompSqRisk_equiv (optToMixEquiv d), hm.2.2, hS]

end GRRMixtures

/-! ### Theorem 10.2(iii): Concave Envelope, Optimal Frontier, and Attainment -/

section ThinningFrontier

/-- Critical likelihood-ratio threshold $\lambda_\ast(d) = \sqrt{d - 1}$. -/
noncomputable def lambdaThreshold (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) - 1)
lemma lambdaThreshold_def (d : ℕ) : lambdaThreshold d = Real.sqrt ((d : ℝ) - 1) := by rfl

/-- Critical canonical $\chi^2$ budget $C_\ast(d) = C_{\sqrt{d - 1}}$. -/
noncomputable def criticalBudget (d : ℕ) : ℝ := grrBudget d (lambdaThreshold d)
lemma criticalBudget_def (d : ℕ) : criticalBudget d = grrBudget d (lambdaThreshold d) := by rfl

lemma one_lt_lambdaThreshold {d : ℕ} (hd : 3 ≤ d) : 1 < lambdaThreshold d := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)

lemma sq_lambdaThreshold {d : ℕ} (hd : 1 ≤ d) : (lambdaThreshold d) ^ 2 = (d : ℝ) - 1 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact Real.sq_sqrt (by linarith)

lemma criticalBudget_pos {d : ℕ} (hd : 3 ≤ d) : 0 < criticalBudget d :=
  grrBudget_pos (by omega) (one_lt_lambdaThreshold hd)

/-- Auxiliary positive numerator polynomial in $C_\lambda'$. -/
noncomputable def grrBudgetPoly (d : ℕ) (lam : ℝ) : ℝ :=
  2 * (d : ℝ) * lam ^ 2 + (d : ℝ) * lam + (d : ℝ) + lam ^ 3 - lam ^ 2 + lam - 1
lemma grrBudgetPoly_def (d : ℕ) (lam : ℝ) :
    grrBudgetPoly d lam =
      2 * (d : ℝ) * lam ^ 2 + (d : ℝ) * lam + (d : ℝ) + lam ^ 3 - lam ^ 2 + lam - 1 := by rfl

private lemma grrBudgetPoly_pos {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 1 ≤ lam) :
    0 < grrBudgetPoly d lam := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 1 ≤ lam ^ 2 := by nlinarith
  have h2 : 1 ≤ lam ^ 3 := by nlinarith
  have h3 : 0 ≤ (2 * (d : ℝ) - 1) * lam ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : (2 * (d : ℝ) - 1) * lam ^ 2 = 2 * (d : ℝ) * lam ^ 2 - lam ^ 2 := by ring
  have h5 : 1 ≤ (d : ℝ) * lam := by nlinarith
  rw [h4] at h3; rw [grrBudgetPoly_def]; linarith

lemma hasDerivAt_grrBudget {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (grrBudget d)
      ((lam - 1) * grrBudgetPoly d lam / (lam ^ 2 * (lam + (d : ℝ) - 1) ^ 2)) lam := by
  have hnum : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 * (t + 1))
      ((2 * (lam - 1) * 1) * (lam + 1) + (lam - 1) ^ 2 * 1) lam := by
    convert (((hasDerivAt_id' lam).sub_const 1).fun_pow 2).fun_mul
      ((hasDerivAt_id' lam).add_const 1) using 1
    simp only [Nat.reduceSub, pow_one]; push_cast; ring
  have hden := (hasDerivAt_id' lam).fun_mul (((hasDerivAt_id' lam).add_const (d : ℝ)).sub_const 1)
  have hden0 : lam * (lam + (d : ℝ) - 1) ≠ 0 := (mul_pos hlam (grrDen_pos hd hlam)).ne'
  convert hnum.fun_div hden hden0 using 1
  · ext t; rw [grrBudget_def]
  · rw [grrBudgetPoly_def]; ring

/-- $C_\lambda$ is strictly increasing on $[1, \infty)$ for every $d \ge 1$. -/
theorem grrBudget_strictMonoOn {d : ℕ} (hd : 1 ≤ d) : StrictMonoOn (grrBudget d) (Set.Ici 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (fun x hx ↦ (hasDerivAt_grrBudget hd
      (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_grrBudget hd
      (by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hx1 := Set.mem_Ioi.mp hx
  exact div_pos (mul_pos (by linarith) (grrBudgetPoly_pos hd hx1.le))
    (mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (grrDen_pos hd (by linarith))))

/-- For $d \ge 1$ and $C > 0$, there is a unique $\lambda > 1$ satisfying $C_\lambda = C$. -/
theorem existsUnique_grrBudget_eq {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C) :
    ∃! lam : ℝ, 1 < lam ∧ grrBudget d lam = C := by
  let B : ℝ := max 2 (max (d : ℝ) (8 * C + 8))
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBd : (d : ℝ) ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBC : 8 * C + 8 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hden : 0 < B * (B + (d : ℝ) - 1) := mul_pos (by linarith) (grrDen_pos hd (by linarith))
  have hB_ge : C ≤ grrBudget d B := by
    rw [grrBudget_def, le_div_iff₀ hden]
    have h1 : B ^ 2 ≤ 4 * (B - 1) ^ 2 := by nlinarith
    have h2 : B ^ 3 ≤ 4 * (B - 1) ^ 2 * (B + 1) := by nlinarith
    have h3 : 4 * C * (B * (B + (d : ℝ) - 1)) ≤ 4 * C * (B * (2 * B)) := by gcongr; linarith
    have h4 : 8 * C * B ^ 2 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
    linarith
  have hcont : ContinuousOn (grrBudget d) (Set.Icc 1 B) := fun x hx ↦
    (hasDerivAt_grrBudget hd (by linarith [hx.1])).continuousAt.continuousWithinAt
  have h0 : grrBudget d 1 = 0 := by simp [grrBudget_def]
  obtain ⟨lam, hmem, hlam_eq⟩ :=
    intermediate_value_Icc (by linarith : (1 : ℝ) ≤ B) hcont ⟨by linarith, hB_ge⟩
  have hlam1 : 1 < lam := lt_of_le_of_ne hmem.1 (fun h ↦ by rw [← h, h0] at hlam_eq; linarith)
  refine ⟨lam, ⟨hlam1, hlam_eq⟩, fun lam' ⟨h1, h2⟩ ↦ ?_⟩
  exact (grrBudget_strictMonoOn hd).injOn h1.le hlam1.le (h2.trans hlam_eq.symm)

/-- Calibrated ordinary GRR parameter $\lambda(C) > 1$ satisfying $C_{\lambda(C)} = C$. -/
noncomputable def calibratedLambda (d : ℕ) (C : ℝ) : ℝ :=
  Function.invFunOn (grrBudget d) (Set.Ioi 1) C
lemma calibratedLambda_def (d : ℕ) (C : ℝ) :
    calibratedLambda d C = Function.invFunOn (grrBudget d) (Set.Ioi 1) C := by rfl

lemma one_lt_calibratedLambda {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C) :
    1 < calibratedLambda d C := by
  obtain ⟨lam, ⟨h1, h2⟩, _⟩ := existsUnique_grrBudget_eq hd hC
  exact Set.mem_Ioi.mp (Function.invFunOn_mem ⟨lam, Set.mem_Ioi.mpr h1, h2⟩)

lemma grrBudget_calibratedLambda {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C) :
    grrBudget d (calibratedLambda d C) = C := by
  obtain ⟨lam, ⟨h1, h2⟩, _⟩ := existsUnique_grrBudget_eq hd hC
  exact Function.invFunOn_eq ⟨lam, Set.mem_Ioi.mpr h1, h2⟩

lemma calibratedLambda_eq_of_grrBudget_eq {d : ℕ} (hd : 1 ≤ d) {lam C : ℝ}
    (hlam : 1 < lam) (hC : grrBudget d lam = C) : calibratedLambda d C = lam := by
  have hpos : 0 < C := hC ▸ grrBudget_pos hd hlam
  exact (grrBudget_strictMonoOn hd).injOn (one_lt_calibratedLambda hd hpos).le hlam.le
    ((grrBudget_calibratedLambda hd hpos).trans hC.symm)

/-- Eq `\label{eq:ratio-sc}`: $\eta_\lambda^2 / C_\lambda =
\lambda / ((\lambda + 1)(\lambda + d - 1))$. -/
theorem grrEta_sq_div_grrBudget {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 1 < lam) :
    (grrEta d lam) ^ 2 / grrBudget d lam = lam / ((lam + 1) * (lam + (d : ℝ) - 1)) := by
  have hden := (grrDen_pos hd (by linarith)).ne'; have hl0 : lam ≠ 0 := by linarith
  have hl1 : lam - 1 ≠ 0 := by linarith
  have hl2 : lam + 1 ≠ 0 := by linarith
  rw [grrEta_def, grrBudget_def]; field_simp

/-- Eq `\label{eq:ratio-derivative}`: derivative of $\lambda \mapsto s(\lambda)/c(\lambda)$. -/
theorem hasDerivAt_grrRatio {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ ↦ t / ((t + 1) * (t + (d : ℝ) - 1)))
      (((d : ℝ) - 1 - lam ^ 2) / ((lam + 1) ^ 2 * (lam + (d : ℝ) - 1) ^ 2)) lam := by
  have hden := ((hasDerivAt_id' lam).add_const 1).fun_mul
    (((hasDerivAt_id' lam).add_const (d : ℝ)).sub_const 1)
  have hden0 : (lam + 1) * (lam + (d : ℝ) - 1) ≠ 0 :=
    (mul_pos (by linarith) (grrDen_pos hd hlam)).ne'
  convert (hasDerivAt_id' lam).fun_div hden hden0 using 1; ring

private lemma grrEta_sq_le_low_slope {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} (hlam : 1 < lam) :
    (grrEta d lam) ^ 2 ≤ grrBudget d lam / ((d : ℝ) + 2 * lambdaThreshold d) := by
  have hc := grrBudget_pos (by omega : 1 ≤ d) hlam
  have hratio := grrEta_sq_div_grrBudget (by omega : 1 ≤ d) hlam
  have hs := sq_lambdaThreshold (by omega : 1 ≤ d)
  have hls : 0 < lambdaThreshold d := by linarith [one_lt_lambdaThreshold hd]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcomp : lam / ((lam + 1) * (lam + (d : ℝ) - 1)) ≤
      1 / ((d : ℝ) + 2 * lambdaThreshold d) := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) (grrDen_pos (by omega : 1 ≤ d) (by linarith)))
      (by linarith)]; nlinarith [sq_nonneg (lam - lambdaThreshold d)]
  calc (grrEta d lam) ^ 2
      = grrBudget d lam * ((grrEta d lam) ^ 2 / grrBudget d lam) := by field_simp
    _ ≤ grrBudget d lam * (1 / ((d : ℝ) + 2 * lambdaThreshold d)) := by
        rw [hratio]; exact mul_le_mul_of_nonneg_left hcomp hc.le
    _ = grrBudget d lam / ((d : ℝ) + 2 * lambdaThreshold d) := by rw [mul_one_div]

private lemma criticalBudget_signal_eq {d : ℕ} (hd : 3 ≤ d) :
    (grrEta d (lambdaThreshold d)) ^ 2 =
      criticalBudget d / ((d : ℝ) + 2 * lambdaThreshold d) := by
  have hlam := one_lt_lambdaThreshold hd; have hc := criticalBudget_pos hd
  have hratio := grrEta_sq_div_grrBudget (by omega : 1 ≤ d) hlam
  have hs := sq_lambdaThreshold (by omega : 1 ≤ d)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden1 : (lambdaThreshold d + 1) * (lambdaThreshold d + (d : ℝ) - 1) ≠ 0 :=
    (mul_pos (by linarith) (grrDen_pos (by omega : 1 ≤ d) (by linarith))).ne'
  have hden2 : (d : ℝ) + 2 * lambdaThreshold d ≠ 0 := by linarith
  have heq : lambdaThreshold d / ((lambdaThreshold d + 1) * (lambdaThreshold d + (d : ℝ) - 1)) =
      1 / ((d : ℝ) + 2 * lambdaThreshold d) := by rw [div_eq_div_iff hden1 hden2]; nlinarith
  calc (grrEta d (lambdaThreshold d)) ^ 2
      = criticalBudget d * ((grrEta d (lambdaThreshold d)) ^ 2 / criticalBudget d) := by
        field_simp
    _ = criticalBudget d / ((d : ℝ) + 2 * lambdaThreshold d) := by
        rw [criticalBudget_def, hratio, heq, mul_one_div]

/-- Slope $ds/dc$ along the GRR curve. -/
noncomputable def grrDsDc (d : ℕ) (lam : ℝ) : ℝ :=
  2 * (d : ℝ) * lam ^ 2 / ((lam + (d : ℝ) - 1) * grrBudgetPoly d lam)

/-- Concavity polynomial $P_d(\lambda)$ from `\label{eq:d2sdc2}`. -/
noncomputable def grrConcavityPoly (d : ℕ) (lam : ℝ) : ℝ :=
  (d : ℝ) ^ 2 * lam + 2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) * lam ^ 3 + (d : ℝ) * lam -
    4 * (d : ℝ) - 2 * lam ^ 4 + 2 * lam ^ 3 - 2 * lam + 2
lemma grrConcavityPoly_def (d : ℕ) (lam : ℝ) :
    grrConcavityPoly d lam = (d : ℝ) ^ 2 * lam + 2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) * lam ^ 3 +
      (d : ℝ) * lam - 4 * (d : ℝ) - 2 * lam ^ 4 + 2 * lam ^ 3 - 2 * lam + 2 := by rfl

private lemma hasDerivAt_grrEta_sq {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ ↦ (grrEta d t) ^ 2)
      (2 * (d : ℝ) * (lam - 1) / (lam + (d : ℝ) - 1) ^ 3) lam := by
  have hden0 : lam + (d : ℝ) - 1 ≠ 0 := (grrDen_pos hd hlam).ne'
  convert (((hasDerivAt_id' lam).sub_const 1).fun_div
    (((hasDerivAt_id' lam).add_const (d : ℝ)).sub_const 1) hden0).fun_pow 2 using 1
  · ext t; simp only [grrEta_def]
  · simp only [Nat.reduceSub, pow_one]; push_cast; field_simp; ring

/-- Second-derivative formula for `grrDsDc`. -/
theorem hasDerivAt_grrDsDc {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 1 ≤ lam) :
    HasDerivAt (grrDsDc d) (2 * (d : ℝ) * lam * grrConcavityPoly d lam /
      ((lam + (d : ℝ) - 1) ^ 2 * (grrBudgetPoly d lam) ^ 2)) lam := by
  have hden0 : lam + (d : ℝ) - 1 ≠ 0 := (grrDen_pos hd (by linarith)).ne'
  have hc0 : grrBudgetPoly d lam ≠ 0 := (grrBudgetPoly_pos hd hlam).ne'
  have hc' : HasDerivAt (grrBudgetPoly d)
      (4 * (d : ℝ) * lam + (d : ℝ) + 3 * lam ^ 2 - 2 * lam + 1) lam := by
    convert (((((((((hasDerivAt_id' lam).fun_pow 2).const_mul (2 * (d : ℝ))).fun_add
      ((hasDerivAt_id' lam).const_mul (d : ℝ))).fun_add (hasDerivAt_const lam (d : ℝ))).fun_add
      ((hasDerivAt_id' lam).fun_pow 3)).fun_sub ((hasDerivAt_id' lam).fun_pow 2)).fun_add
      (hasDerivAt_id' lam)).sub_const 1) using 1
    · ext t; rw [grrBudgetPoly_def]
    · simp only [Nat.reduceSub, pow_one]; push_cast; ring
  convert (((hasDerivAt_id' lam).fun_pow 2).const_mul (2 * (d : ℝ))).fun_div
    ((((hasDerivAt_id' lam).add_const (d : ℝ)).sub_const 1).fun_mul hc')
    (mul_ne_zero hden0 hc0) using 1
  · ext t; simp only [grrDsDc, grrBudgetPoly_def]
  · simp only [Nat.reduceSub, pow_one]; push_cast
    rw [grrBudgetPoly_def, grrConcavityPoly_def]; ring

/-- Equations `\label{eq:P-decreasing}` and `\label{eq:P-at-star}`: $P_d'(\lambda) < 0$ and
$P_d(\sqrt{d - 1}) \le 0$ for $d \ge 3$ and $\lambda \ge \sqrt{d - 1}$. -/
theorem grrConcavityPoly_nonpos {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} (hlam : lambdaThreshold d ≤ lam) :
    grrConcavityPoly d lam ≤ 0 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hls := one_lt_lambdaThreshold hd; have hs := sq_lambdaThreshold (by omega : 1 ≤ d)
  have hderiv : ∀ t : ℝ, HasDerivAt (grrConcavityPoly d)
      ((d : ℝ) ^ 2 + (d : ℝ) - 2 - (9 * (d : ℝ) - 6) * t ^ 2 - 8 * t ^ 3) t := fun t ↦ by
    convert ((((((((((hasDerivAt_id' t).const_mul ((d : ℝ) ^ 2)).fun_add
      (hasDerivAt_const t (2 * (d : ℝ) ^ 2))).fun_sub
      (((hasDerivAt_id' t).fun_pow 3).const_mul (3 * (d : ℝ)))).fun_add
      ((hasDerivAt_id' t).const_mul (d : ℝ))).fun_sub
      (hasDerivAt_const t (4 * (d : ℝ)))).fun_sub
      (((hasDerivAt_id' t).fun_pow 4).const_mul 2)).fun_add
      (((hasDerivAt_id' t).fun_pow 3).const_mul 2)).fun_sub
      ((hasDerivAt_id' t).const_mul 2)).fun_add (hasDerivAt_const t 2)) using 1
    · ext s; rw [grrConcavityPoly_def]
    · simp only [Nat.reduceSub]; push_cast; ring
  have hanti : AntitoneOn (grrConcavityPoly d) (Set.Ici (lambdaThreshold d)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx; have hx1 := (Set.mem_Ioi.mp hx).le
    have hx2 : (d : ℝ) - 1 ≤ x ^ 2 := by nlinarith
    have hx3 : ((d : ℝ) - 1) * lambdaThreshold d ≤ x ^ 3 := by nlinarith
    nlinarith
  have hstar : grrConcavityPoly d (lambdaThreshold d) =
      2 * ((d : ℝ) - 1) * lambdaThreshold d * (2 - (d : ℝ)) := by
    rw [grrConcavityPoly_def, show (d : ℝ) = (lambdaThreshold d) ^ 2 + 1 by linarith]; ring
  have hstar_le : grrConcavityPoly d (lambdaThreshold d) ≤ 0 := by
    rw [hstar]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by nlinarith) (by linarith)) (by linarith)
  exact (hanti Set.self_mem_Ici hlam hlam).trans hstar_le

private lemma grrDsDc_antitoneOn {d : ℕ} (hd : 3 ≤ d) :
    AntitoneOn (grrDsDc d) (Set.Ici (lambdaThreshold d)) := by
  have hls := one_lt_lambdaThreshold hd
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx ↦ (hasDerivAt_grrDsDc (by omega : 1 ≤ d)
      (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_grrDsDc (by omega : 1 ≤ d)
      (by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.mp hx])).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hx1 := (Set.mem_Ioi.mp hx).le; have hx0 : 0 ≤ x := by linarith
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (grrConcavityPoly_nonpos hd hx1))
    (mul_pos (sq_pos_of_pos (grrDen_pos (by omega : 1 ≤ d) (by linarith)))
      (sq_pos_of_pos (grrBudgetPoly_pos (by omega : 1 ≤ d) (by linarith)))).le

private lemma grrDsDc_le_ratio {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} (hlam : lambdaThreshold d ≤ lam) :
    grrDsDc d lam ≤ (grrEta d lam) ^ 2 / grrBudget d lam := by
  have hls := one_lt_lambdaThreshold hd; have hl1 : 1 < lam := by linarith
  have hs := sq_lambdaThreshold (by omega : 1 ≤ d)
  rw [grrEta_sq_div_grrBudget (by omega : 1 ≤ d) hl1, grrDsDc, ← sub_nonneg]
  have h10 : lam + 1 ≠ 0 := by linarith
  have h20 : lam + (d : ℝ) - 1 ≠ 0 := (grrDen_pos (by omega : 1 ≤ d) (by linarith)).ne'
  have hc0 : grrBudgetPoly d lam ≠ 0 := (grrBudgetPoly_pos (by omega : 1 ≤ d) hl1.le).ne'
  have hdiff : lam / ((lam + 1) * (lam + (d : ℝ) - 1)) -
      2 * (d : ℝ) * lam ^ 2 / ((lam + (d : ℝ) - 1) * grrBudgetPoly d lam) =
      lam * (lam - 1) * (lam ^ 2 - ((d : ℝ) - 1)) /
        ((lam + 1) * (lam + (d : ℝ) - 1) * grrBudgetPoly d lam) := by
    field_simp; rw [grrBudgetPoly_def]; ring
  rw [hdiff]; have hsq : (d : ℝ) - 1 ≤ lam ^ 2 := by nlinarith
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hsq))
    (mul_pos (mul_pos (by linarith) (grrDen_pos (by omega : 1 ≤ d) (by linarith)))
      (grrBudgetPoly_pos (by omega : 1 ≤ d) hl1.le)).le

private lemma grrEta_sq_le_tangent {d : ℕ} (hd : 3 ≤ d) {lam₀ lam : ℝ}
    (hlam₀ : lambdaThreshold d ≤ lam₀) (hlam : 1 < lam) :
    (grrEta d lam) ^ 2 ≤
      (grrEta d lam₀) ^ 2 + grrDsDc d lam₀ * (grrBudget d lam - grrBudget d lam₀) := by
  have hls := one_lt_lambdaThreshold hd
  let φ : ℝ → ℝ := fun t ↦
    (grrEta d lam₀) ^ 2 + grrDsDc d lam₀ * (grrBudget d t - grrBudget d lam₀) - (grrEta d t) ^ 2
  have hφ_deriv : ∀ t : ℝ, 1 ≤ t → HasDerivAt φ
      ((grrDsDc d lam₀ - grrDsDc d t) *
        ((t - 1) * grrBudgetPoly d t / (t ^ 2 * (t + (d : ℝ) - 1) ^ 2))) t := fun t ht ↦ by
    convert (((hasDerivAt_const t ((grrEta d lam₀) ^ 2)).fun_add
      (((hasDerivAt_grrBudget (by omega : 1 ≤ d) (by linarith)).sub_const
        (grrBudget d lam₀)).const_mul (grrDsDc d lam₀))).fun_sub
      (hasDerivAt_grrEta_sq (by omega : 1 ≤ d) (by linarith))) using 1
    have hden0 := (grrDen_pos (by omega : 1 ≤ d) (by linarith : 0 < t)).ne'
    have ht0 : t ≠ 0 := by linarith
    have hc0 := (grrBudgetPoly_pos (by omega : 1 ≤ d) ht).ne'
    dsimp [grrDsDc]; field_simp; ring
  have hfac_nn : ∀ x : ℝ, 1 ≤ x →
      0 ≤ (x - 1) * grrBudgetPoly d x / (x ^ 2 * (x + (d : ℝ) - 1) ^ 2) := fun x hx1 ↦
    div_nonneg (mul_nonneg (by linarith) (grrBudgetPoly_pos (by omega : 1 ≤ d) hx1).le)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hanti : AntitoneOn φ (Set.Icc (lambdaThreshold d) lam₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hφ_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hφ_deriv x (by rw [interior_Icc] at hx; linarith [hx.1])).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (grrDsDc_antitoneOn hd hx.1.le hlam₀ hx.2.le))
      (hfac_nn x (by linarith [hx.1]))
  have hmono : MonotoneOn φ (Set.Ici lam₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx ↦ (hφ_deriv x
        (by linarith [Set.mem_Ici.mp hx, hlam₀, hls])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hφ_deriv x
        (by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.mp hx, hlam₀, hls])).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx; have hxgt := Set.mem_Ioi.mp hx
    exact mul_nonneg (sub_nonneg.mpr (grrDsDc_antitoneOn hd hlam₀
      (Set.mem_Ici.mpr (hlam₀.trans hxgt.le)) hxgt.le))
      (hfac_nn x (by linarith))
  have hφ0 : φ lam₀ = 0 := by simp [φ]
  have hge_star : 0 ≤ φ (lambdaThreshold d) := by
    rw [← hφ0]; exact hanti (Set.left_mem_Icc.mpr hlam₀) (Set.right_mem_Icc.mpr hlam₀) hlam₀
  have hge : 0 ≤ φ lam := by
    rcases le_or_gt (lambdaThreshold d) lam with hge | hlt
    · rcases le_total lam lam₀ with hle | hge0
      · rw [← hφ0]; exact hanti ⟨hge, hle⟩ (Set.right_mem_Icc.mpr hlam₀) hle
      · rw [← hφ0]; exact hmono Set.self_mem_Ici hge0 hge0
    · let gstar : ℝ := 1 / ((d : ℝ) + 2 * lambdaThreshold d)
      have h1 : (grrEta d lam) ^ 2 ≤ grrBudget d lam * gstar := by
        simpa [div_eq_mul_inv, gstar] using grrEta_sq_le_low_slope hd hlam
      have h2_0 : (grrEta d lam₀) ^ 2 ≤ grrBudget d lam₀ * gstar := by
        simpa [div_eq_mul_inv, gstar] using grrEta_sq_le_low_slope hd (by linarith)
      have h2 : grrDsDc d lam₀ ≤ gstar := (grrDsDc_le_ratio hd hlam₀).trans
        ((div_le_iff₀ (grrBudget_pos (by omega : 1 ≤ d) (by linarith))).mpr (by linarith))
      have h3 : grrBudget d lam ≤ criticalBudget d :=
        (grrBudget_strictMonoOn (by omega : 1 ≤ d)).monotoneOn hlam.le hls.le hlt.le
      have hmul := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h2)
      rw [sub_mul, sub_mul] at hmul
      have hstar_eq : (grrEta d (lambdaThreshold d)) ^ 2 = criticalBudget d * gstar := by
        simpa [div_eq_mul_inv, gstar] using criticalBudget_signal_eq hd
      dsimp [φ] at hge_star ⊢; rw [← criticalBudget_def] at hge_star
      linarith [mul_comm gstar (grrBudget d lam), mul_comm gstar (criticalBudget d)]
  dsimp [φ] at hge; linarith

/-- Optimal signal frontier $S_{\mathrm{opt}}(C)$. -/
noncomputable def optimalSignalFrontier (d : ℕ) (C : ℝ) : ℝ :=
  if C ≤ criticalBudget d then C / ((d : ℝ) + 2 * lambdaThreshold d)
  else (grrEta d (calibratedLambda d C)) ^ 2
lemma optimalSignalFrontier_def (d : ℕ) (C : ℝ) :
    optimalSignalFrontier d C = if C ≤ criticalBudget d then C / ((d : ℝ) + 2 * lambdaThreshold d)
      else (grrEta d (calibratedLambda d C)) ^ 2 := by rfl

/-- Optimal fixed-composition risk $R^{\mathrm{fc}}_{\mathrm{opt}}(C)$. -/
noncomputable def optimalMixRisk (d n : ℕ) (C : ℝ) : ℝ :=
  (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / optimalSignalFrontier d C - 1)
lemma optimalMixRisk_def (d n : ℕ) (C : ℝ) :
    optimalMixRisk d n C =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / optimalSignalFrontier d C - 1) := by rfl

lemma optimalSignalFrontier_pos {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C) :
    0 < optimalSignalFrontier d C := by
  rw [optimalSignalFrontier_def]; split_ifs
  · have := one_lt_lambdaThreshold hd; positivity
  · exact sq_pos_of_pos (grrEta_pos (by omega : 1 ≤ d) (one_lt_calibratedLambda (by omega) hC))

/-- **Theorem 10.2(iii)**: every GRR mixture of canonical budget $C$ obeys
$S \le S_{\mathrm{opt}}(C)$ and risk $\ge R^{\mathrm{fc}}_{\mathrm{opt}}(C)$. -/
theorem grrMixture_optimal_frontier {d m n : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) {p lam : Fin m → ℝ} {r : Z → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hlam : ∀ i, 1 < lam i) (hr : ∀ z, 0 ≤ r z)
    (hsum : ∑ i : Fin m, p i + ∑ z : Z, r z = 1)
    (hCeq : ∑ i : Fin m, p i * grrBudget d (lam i) = C) :
    grrMixtureSignal d p lam ≤ optimalSignalFrontier d C ∧
      (0 < grrMixtureSignal d p lam → ∀ x : Fin n → Fin d,
        optimalMixRisk d n C ≤
          fixedCompSqRisk (grrMixtureChannel d p lam r) x (grrMixtureEstimator d p lam)) := by
  have hS_le : grrMixtureSignal d p lam ≤ optimalSignalFrontier d C := by
    rw [optimalSignalFrontier_def]; split_ifs with hle
    · calc grrMixtureSignal d p lam
          = ∑ i : Fin m, p i * (grrEta d (lam i)) ^ 2 := rfl
        _ ≤ ∑ i : Fin m, p i * (grrBudget d (lam i) / ((d : ℝ) + 2 * lambdaThreshold d)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (grrEta_sq_le_low_slope hd (hlam i)) (hp i)
        _ = C / ((d : ℝ) + 2 * lambdaThreshold d) := by
            simp_rw [mul_div_assoc', ← Finset.sum_div, hCeq]
    · set lam₀ := calibratedLambda d C
      have hlam₀_gt : 1 < lam₀ := one_lt_calibratedLambda (by omega) hC
      have hlam₀_eq : grrBudget d lam₀ = C := grrBudget_calibratedLambda (by omega) hC
      have hls := one_lt_lambdaThreshold hd
      have hlam₀_star : lambdaThreshold d ≤ lam₀ := by
        by_contra hlt; push Not at hlt
        have := (grrBudget_strictMonoOn (by omega : 1 ≤ d)) hlam₀_gt.le hls.le hlt
        rw [hlam₀_eq, ← criticalBudget_def] at this; exact hle this.le
      have hp_sum : ∑ i : Fin m, p i ≤ 1 := by
        have hr0 : 0 ≤ ∑ z : Z, r z := Finset.sum_nonneg fun z _ ↦ hr z
        linarith
      have hintercept : 0 ≤ (grrEta d lam₀) ^ 2 - grrDsDc d lam₀ * C := by
        have hrat := grrDsDc_le_ratio hd hlam₀_star; rw [hlam₀_eq] at hrat
        exact sub_nonneg.mpr ((le_div_iff₀ hC).mp hrat)
      have hpt : ∀ i : Fin m, p i * (grrEta d (lam i)) ^ 2 ≤
          p i * ((grrEta d lam₀) ^ 2 - grrDsDc d lam₀ * C) +
            grrDsDc d lam₀ * (p i * grrBudget d (lam i)) := fun i ↦ by
        have := mul_le_mul_of_nonneg_left (grrEta_sq_le_tangent hd hlam₀_star (hlam i)) (hp i)
        rw [hlam₀_eq] at this; linarith
      calc grrMixtureSignal d p lam
          ≤ ∑ i : Fin m, (p i * ((grrEta d lam₀) ^ 2 - grrDsDc d lam₀ * C) +
              grrDsDc d lam₀ * (p i * grrBudget d (lam i))) := Finset.sum_le_sum fun i _ ↦ hpt i
        _ ≤ 1 * ((grrEta d lam₀) ^ 2 - grrDsDc d lam₀ * C) + grrDsDc d lam₀ * C := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hCeq]; gcongr
        _ = (grrEta d lam₀) ^ 2 := by ring
  refine ⟨hS_le, fun hS x ↦ ?_⟩
  rw [(grrMixtureEstimator_properties (by omega) hn hp hlam hr hsum hS x).2.2, optimalMixRisk_def]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (one_div_le_one_div_of_le hS hS_le) 1)
    (by positivity)

/-- Low-budget attainment: for $0 < C \le C_\ast(d)$, augmented GRR
with $\lambda = \sqrt{d-1}$ and $p = C / C_\ast(d)$ attains $S_{\mathrm{opt}}(C)$ and
$R^{\mathrm{fc}}_{\mathrm{opt}}(C)$. -/
theorem augGRRChannel_attains_optimal_low {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ}
    (hC0 : 0 < C) (hCle : C ≤ criticalBudget d) (x : Fin n → Fin d) :
    let p := C / criticalBudget d
    let lam := lambdaThreshold d
    (0 < p ∧ p ≤ 1 ∧ 1 < lam) ∧
    (∀ a b : Fin d, a ≠ b → pairwiseChiSq (augGRRChannel d p lam) a b = C) ∧
    p * (grrEta d lam) ^ 2 = optimalSignalFrontier d C ∧
    fixedCompSqRisk (augGRRChannel d p lam) x (augGRREstimator d p lam) =
      optimalMixRisk d n C := by
  have hc_pos := criticalBudget_pos hd
  have hp0 : 0 < C / criticalBudget d := div_pos hC0 hc_pos
  have hp1 : C / criticalBudget d ≤ 1 := (div_le_one hc_pos).mpr hCle
  have hlam := one_lt_lambdaThreshold hd
  have hsig : (C / criticalBudget d) * (grrEta d (lambdaThreshold d)) ^ 2 =
      optimalSignalFrontier d C := by
    rw [optimalSignalFrontier_def]; simp only [hCle, ↓reduceIte]
    rw [criticalBudget_signal_eq hd]; field_simp
  refine ⟨⟨hp0, hp1, hlam⟩, fun a b hab ↦ ?_, hsig, ?_⟩
  · rw [augGRRChannel_pairwiseChiSq hp0.le hlam hab, ← criticalBudget_def]; field_simp
  · rw [(augGRREstimator_properties (by omega) hn hp0 hp1 hlam x).2.2, hsig, optimalMixRisk_def]

end ThinningFrontier

section CorollariesAndExamples

/-- Fixed-composition risk of calibrated ordinary GRR ($p = 1$, $\lambda = \lambda(C)$). -/
noncomputable def calibratedGRRRisk (d n : ℕ) (C : ℝ) : ℝ :=
  (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / (grrEta d (calibratedLambda d C)) ^ 2 - 1)
lemma calibratedGRRRisk_def (d n : ℕ) (C : ℝ) :
    calibratedGRRRisk d n C =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (1 / (grrEta d (calibratedLambda d C)) ^ 2 - 1) :=
  by rfl

/-- High-budget attainment: for $C \ge C_\ast(d)$, calibrated ordinary GRR ($p = 1$,
$\lambda = \lambda(C)$) attains `optimalMixRisk d n C`. -/
theorem augGRRChannel_attains_optimal_high {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ}
    (hCge : criticalBudget d ≤ C) (x : Fin n → Fin d) :
    let lam := calibratedLambda d C
    1 < lam ∧
    (∀ a b : Fin d, a ≠ b → pairwiseChiSq (augGRRChannel d 1 lam) a b = C) ∧
    (grrEta d lam) ^ 2 = optimalSignalFrontier d C ∧
    fixedCompSqRisk (augGRRChannel d 1 lam) x (augGRREstimator d 1 lam) =
      optimalMixRisk d n C := by
  have hC0 : 0 < C := lt_of_lt_of_le (criticalBudget_pos hd) hCge
  have hlam := one_lt_calibratedLambda (by omega : 1 ≤ d) hC0
  have heq := grrBudget_calibratedLambda (by omega : 1 ≤ d) hC0
  have hfront : (grrEta d (calibratedLambda d C)) ^ 2 = optimalSignalFrontier d C := by
    rw [optimalSignalFrontier_def]; split_ifs with hle
    · rw [le_antisymm hle hCge, criticalBudget_def,
        calibratedLambda_eq_of_grrBudget_eq (by omega) (one_lt_lambdaThreshold hd) rfl]
      exact criticalBudget_signal_eq hd
    · rfl
  refine ⟨hlam, fun a b hab ↦ ?_, hfront, ?_⟩
  · rw [augGRRChannel_pairwiseChiSq zero_le_one hlam hab, one_mul, heq]
  · rw [(augGRREstimator_properties (by omega) hn zero_lt_one le_rfl hlam x).2.2, one_mul,
      hfront, optimalMixRisk_def]

/-- **Corollary 10.3**: at low budget
$0 < C < C_\ast(d)$, augmented GRR strictly improves over calibrated ordinary GRR. -/
theorem corollary_aug_better {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {C : ℝ}
    (hC0 : 0 < C) (hClt : C < criticalBudget d) :
    optimalMixRisk d n C =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (((d : ℝ) + 2 * lambdaThreshold d) / C - 1) ∧
    calibratedGRRRisk d n C = (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) *
      (((d : ℝ) + calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C) / C - 1) ∧
    optimalMixRisk d n C / calibratedGRRRisk d n C =
      ((d : ℝ) + 2 * lambdaThreshold d - C) /
        ((d : ℝ) + calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C - C) ∧
    optimalMixRisk d n C / calibratedGRRRisk d n C < 1 := by
  have hlam := one_lt_calibratedLambda (by omega : 1 ≤ d) hC0
  have heq := grrBudget_calibratedLambda (by omega : 1 ≤ d) hC0
  have hls := one_lt_lambdaThreshold hd; have hs := sq_lambdaThreshold (by omega : 1 ≤ d)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hopt : optimalMixRisk d n C =
      (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) * (((d : ℝ) + 2 * lambdaThreshold d) / C - 1) := by
    rw [optimalMixRisk_def, optimalSignalFrontier_def]
    simp only [hClt.le, ↓reduceIte, one_div_div]
  have hinv_eta : 1 / (grrEta d (calibratedLambda d C)) ^ 2 =
      ((d : ℝ) + calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C) / C := by
    have hrat := grrEta_sq_div_grrBudget (by omega : 1 ≤ d) hlam; rw [heq] at hrat
    have hrat' := (div_eq_iff hC0.ne').mp hrat
    have hl0 : calibratedLambda d C ≠ 0 := by linarith
    have he0 : grrEta d (calibratedLambda d C) ≠ 0 := (grrEta_pos (by omega) hlam).ne'
    have h1 : C / (grrEta d (calibratedLambda d C)) ^ 2 =
        (calibratedLambda d C + 1) * (calibratedLambda d C + (d : ℝ) - 1) /
          calibratedLambda d C := by rw [hrat']; field_simp
    have h2 : (calibratedLambda d C + 1) * (calibratedLambda d C + (d : ℝ) - 1) /
        calibratedLambda d C =
        (d : ℝ) + calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C := by
      field_simp; ring
    rw [← h2, ← h1]; field_simp
  have hcal : calibratedGRRRisk d n C = (((d : ℝ) - 1) / ((n : ℝ) * (d : ℝ))) *
      (((d : ℝ) + calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C) / C - 1) := by
    rw [calibratedGRRRisk_def, hinv_eta]
  have hlam_lt : calibratedLambda d C < lambdaThreshold d := by
    by_contra hge; push Not at hge
    have := (grrBudget_strictMonoOn (by omega : 1 ≤ d)).monotoneOn hls.le hlam.le hge
    rw [heq, ← criticalBudget_def] at this; linarith
  have hgap :
      2 * lambdaThreshold d < calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C := by
    have hdiff :
        calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C - 2 * lambdaThreshold d =
          (lambdaThreshold d - calibratedLambda d C) ^ 2 / calibratedLambda d C := by
      field_simp [show calibratedLambda d C ≠ 0 by linarith]; linarith
    have hpos : 0 < (lambdaThreshold d - calibratedLambda d C) ^ 2 / calibratedLambda d C :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  have hC_lt_d : C < (d : ℝ) + 2 * lambdaThreshold d := by
    have h1 : (grrEta d (lambdaThreshold d)) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (grrEta_pos (by omega : 1 ≤ d) hls), grrEta_def,
        div_lt_one (grrDen_pos (by omega) (by linarith))]; linarith
    have : criticalBudget d < (d : ℝ) + 2 * lambdaThreshold d := by
      rw [← one_mul ((d : ℝ) + 2 * lambdaThreshold d)]
      calc criticalBudget d = (grrEta d (lambdaThreshold d)) ^ 2 *
          ((d : ℝ) + 2 * lambdaThreshold d) := by rw [criticalBudget_signal_eq hd]; field_simp
        _ < 1 * ((d : ℝ) + 2 * lambdaThreshold d) := by gcongr
    linarith
  have hratio : optimalMixRisk d n C / calibratedGRRRisk d n C =
      ((d : ℝ) + 2 * lambdaThreshold d - C) /
        ((d : ℝ) + calibratedLambda d C + ((d : ℝ) - 1) / calibratedLambda d C - C) := by
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    rw [hopt, hcal]; field_simp
  refine ⟨hopt, hcal, hratio, ?_⟩; rw [hratio, div_lt_one (by linarith)]; linarith

private lemma add_div_antitone {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hkb : a * b ≤ k) :
    b + k / b ≤ a + k / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab; rw [← sub_nonneg]
  have h : a + k / a - (b + k / b) = (b - a) * (k - a * b) / (a * b) := by field_simp; ring
  rw [h]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hkb)) (mul_pos ha hb).le

private lemma calibratedLambda_mem_Ioo {d : ℕ} (hd : 1 ≤ d) {C lo hi : ℝ}
    (hC : 0 < C) (hlo1 : 1 ≤ lo) (hhi1 : 1 ≤ hi)
    (hlo : grrBudget d lo < C) (hhi : C < grrBudget d hi) :
    lo < calibratedLambda d C ∧ calibratedLambda d C < hi := by
  have hlam1 := one_lt_calibratedLambda hd hC
  have heq := grrBudget_calibratedLambda hd hC
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have := (grrBudget_strictMonoOn hd).monotoneOn hlam1.le hlo1 hle
    rw [heq] at this; linarith
  · by_contra hge; push Not at hge
    have := (grrBudget_strictMonoOn hd).monotoneOn hhi1 hlam1.le hge
    rw [heq] at this; linarith

/-- **Example 10.4** (`\label{ex:aug-grr-numbers}`, case $d = 3$, $C = 0.05$). -/
theorem example_ten_four_d3 {n : ℕ} (hn : 1 ≤ n) :
    criticalBudget 3 = (3 - 2 * Real.sqrt 2) / 2 ∧
    ((0.08578 : ℝ) < criticalBudget 3 ∧ criticalBudget 3 < 0.08579) ∧
    (let p := (1 / 20 : ℝ) / criticalBudget 3; (0.58284 : ℝ) < p ∧ p < 0.58285) ∧
    ((77.045 : ℝ) / (n : ℝ) < optimalMixRisk 3 n (1 / 20) ∧
      optimalMixRisk 3 n (1 / 20) < (77.046 : ℝ) / (n : ℝ)) ∧
    ((77.165 : ℝ) / (n : ℝ) < calibratedGRRRisk 3 n (1 / 20) ∧
      calibratedGRRRisk 3 n (1 / 20) < (77.166 : ℝ) / (n : ℝ)) := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (1.41421 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_hi : Real.sqrt 2 < (1.41422 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden1 : Real.sqrt 2 ≠ 0 := by linarith
  have hden2 : Real.sqrt 2 + (3 : ℝ) - 1 ≠ 0 := by linarith
  have hcrit : criticalBudget 3 = (3 - 2 * Real.sqrt 2) / 2 := by
    rw [criticalBudget_def, grrBudget_def, lambdaThreshold_def]; norm_num; field_simp
    nlinarith [hs2_sq]
  have hcrit_bnd : (0.08578 : ℝ) < criticalBudget 3 ∧ criticalBudget 3 < 0.08579 := by
    rw [hcrit]; constructor <;> linarith
  have hp_eq : (1 / 20 : ℝ) / criticalBudget 3 = (3 + 2 * Real.sqrt 2) / 10 := by
    have hden3 : 3 - 2 * Real.sqrt 2 ≠ 0 := by linarith
    rw [hcrit]; field_simp; nlinarith [hs2_sq]
  have hp_bnd : (0.58284 : ℝ) < (1 / 20 : ℝ) / criticalBudget 3 ∧
      (1 / 20 : ℝ) / criticalBudget 3 < 0.58285 := by rw [hp_eq]; constructor <;> linarith
  have hcor := corollary_aug_better (d := 3) (by decide) hn (C := 1 / 20) (by norm_num)
    (by linarith : (1 / 20 : ℝ) < criticalBudget 3)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hopt_eq : optimalMixRisk 3 n (1 / 20) = (118 + 80 * Real.sqrt 2) / (3 * (n : ℝ)) := by
    rw [hcor.1, lambdaThreshold_def]; norm_num; ring
  have hopt_bnd : (77.045 : ℝ) / (n : ℝ) < optimalMixRisk 3 n (1 / 20) ∧
      optimalMixRisk 3 n (1 / 20) < (77.046 : ℝ) / (n : ℝ) := by
    rw [hopt_eq, div_lt_div_iff₀ hn0 (by positivity), div_lt_div_iff₀ (by positivity) hn0]
    constructor <;> nlinarith
  set lam := calibratedLambda 3 (1 / 20)
  obtain ⟨hlam_lo, hlam_hi⟩ := calibratedLambda_mem_Ioo (d := 3) (C := 1 / 20) (hi := 1.3061)
    (by omega) (by norm_num) (by norm_num : (1 : ℝ) ≤ 1.3058) (by norm_num : (1 : ℝ) ≤ 1.3061)
    (by norm_num [grrBudget_def]) (by norm_num [grrBudget_def])
  have hanti1 := add_div_antitone (k := 2) (by norm_num) hlam_lo.le (by nlinarith)
  have hanti2 := add_div_antitone (k := 2) (by linarith) hlam_hi.le (by nlinarith)
  have hcal_eq : calibratedGRRRisk 3 n (1 / 20) =
      ((2 / 3) * (20 * (3 + lam + 2 / lam) - 1)) / (n : ℝ) := by
    rw [hcor.2.1]; norm_num; ring
  have hcal_lo : (77.165 : ℝ) < (2 / 3) * (20 * (3 + (1.3061 : ℝ) + 2 / 1.3061) - 1) := by
    norm_num
  have hcal_hi : (2 / 3) * (20 * (3 + (1.3058 : ℝ) + 2 / 1.3058) - 1) < 77.166 := by norm_num
  refine ⟨hcrit, hcrit_bnd, hp_bnd, hopt_bnd, ?_⟩
  rw [hcal_eq, div_lt_div_iff₀ hn0 hn0, div_lt_div_iff₀ hn0 hn0]
  constructor <;> nlinarith

/-- **Example 10.4** (`\label{ex:aug-grr-numbers}`, case $d = 10$, $C = 0.1$). -/
theorem example_ten_four_d10 {n : ℕ} (hn : 1 ≤ n) :
    criticalBudget 10 = 4 / 9 ∧
    (1 / 10 : ℝ) / criticalBudget 10 = 9 / 40 ∧
    optimalMixRisk 10 n (1 / 10) = 143.1 / (n : ℝ) ∧
    ((149.714 : ℝ) / (n : ℝ) < calibratedGRRRisk 10 n (1 / 10) ∧
      calibratedGRRRisk 10 n (1 / 10) < (149.716 : ℝ) / (n : ℝ)) := by
  have hlt10 : lambdaThreshold 10 = 3 := by
    rw [lambdaThreshold_def]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcrit : criticalBudget 10 = 4 / 9 := by
    rw [criticalBudget_def, hlt10, grrBudget_def]; norm_num
  have hp_eq : (1 / 10 : ℝ) / criticalBudget 10 = 9 / 40 := by rw [hcrit]; norm_num
  have hcor := corollary_aug_better (d := 10) (by decide) hn (C := 1 / 10) (by norm_num)
    (by rw [hcrit]; norm_num)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hopt : optimalMixRisk 10 n (1 / 10) = 143.1 / (n : ℝ) := by
    rw [hcor.1, hlt10]; field_simp; norm_num
  set lam := calibratedLambda 10 (1 / 10)
  obtain ⟨hlam_lo, hlam_hi⟩ := calibratedLambda_mem_Ioo (d := 10) (C := 1 / 10) (hi := 1.83780)
    (by omega) (by norm_num) (by norm_num : (1 : ℝ) ≤ 1.83775) (by norm_num : (1 : ℝ) ≤ 1.83780)
    (by norm_num [grrBudget_def]) (by norm_num [grrBudget_def])
  have hanti1 := add_div_antitone (k := 9) (by norm_num) hlam_lo.le (by nlinarith)
  have hanti2 := add_div_antitone (k := 9) (by linarith) hlam_hi.le (by nlinarith)
  have hcal_eq : calibratedGRRRisk 10 n (1 / 10) =
      ((9 / 10) * (10 * (10 + lam + 9 / lam) - 1)) / (n : ℝ) := by
    rw [hcor.2.1]; norm_num; ring
  have hcal_lo : (149.714 : ℝ) < (9 / 10) * (10 * (10 + (1.83780 : ℝ) + 9 / 1.83780) - 1) := by
    norm_num
  have hcal_hi : (9 / 10) * (10 * (10 + (1.83775 : ℝ) + 9 / 1.83775) - 1) < 149.716 := by
    norm_num
  refine ⟨hcrit, hp_eq, hopt, ?_⟩
  rw [hcal_eq, div_lt_div_iff₀ hn0 hn0, div_lt_div_iff₀ hn0 hn0]
  constructor <;> nlinarith

/-- Null-refined augmented GRR channel replacing `none` with $k$ uniform null symbols
(Remark 10.5). -/
noncomputable def nullRefinedAugGRRChannel (d k : ℕ) (p lam : ℝ) :
    Fin d → (Fin 1 × Fin d) ⊕ Fin k → ℝ :=
  grrMixtureChannel d (fun _ ↦ p) (fun _ ↦ lam) (fun _ ↦ (1 - p) / (k : ℝ))
lemma nullRefinedAugGRRChannel_def (d k : ℕ) (p lam : ℝ) :
    nullRefinedAugGRRChannel d k p lam =
      grrMixtureChannel d (fun _ ↦ p) (fun _ ↦ lam) (fun _ ↦ (1 - p) / (k : ℝ)) := by rfl

/-- Null-refined projected inverse estimator matching `nullRefinedAugGRRChannel`. -/
noncomputable def nullRefinedAugGRREstimator (d k : ℕ) (p lam : ℝ) {n : ℕ} :
    ValidHist (Y := (Fin 1 × Fin d) ⊕ Fin k) n → Fin d → ℝ :=
  grrMixtureEstimator d (fun _ ↦ p) (fun _ ↦ lam)
lemma nullRefinedAugGRREstimator_def (d k : ℕ) (p lam : ℝ) {n : ℕ} :
    nullRefinedAugGRREstimator (n := n) d k p lam =
      grrMixtureEstimator d (fun _ ↦ p) (fun _ ↦ lam) := by rfl

/-- **Remark 10.5**: splitting the null symbol into $k \ge 1$
symbols of probability $(1 - p)/k$ leaves both pairwise $\chi^2$ divergence and fixed-composition
risk unchanged. -/
theorem nullRefinedAugGRR_invariance {d k n : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hlam : 1 < lam) (x : Fin n → Fin d) :
    IsDiscreteMarkovKernel (nullRefinedAugGRRChannel d k p lam) ∧
    (∀ a b : Fin d, a ≠ b → pairwiseChiSq (nullRefinedAugGRRChannel d k p lam) a b =
      pairwiseChiSq (augGRRChannel d p lam) a b) ∧
    fixedCompSqRisk (nullRefinedAugGRRChannel d k p lam) x
        (nullRefinedAugGRREstimator d k p lam) =
      fixedCompSqRisk (augGRRChannel d p lam) x (augGRREstimator d p lam) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr : ∀ z : Fin k, 0 ≤ (1 - p) / (k : ℝ) := fun _ ↦
    div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _)
  have hsum : ∑ _i : Fin 1, p + ∑ _z : Fin k, (1 - p) / (k : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hS : grrMixtureSignal d (fun _ : Fin 1 ↦ p) (fun _ ↦ lam) = p * (grrEta d lam) ^ 2 := by
    simp [grrMixtureSignal_def]
  have hS_pos : 0 < grrMixtureSignal d (fun _ : Fin 1 ↦ p) (fun _ ↦ lam) :=
    hS ▸ mul_pos hp0 (sq_pos_of_pos (grrEta_pos hd hlam))
  refine ⟨grrMixtureChannel_isDiscreteMarkovKernel hd (fun _ ↦ hp0.le) (fun _ ↦ hlam) hr hsum,
    fun a b hab ↦ ?_, ?_⟩
  · rw [nullRefinedAugGRRChannel_def, grrMixtureChannel_pairwiseChiSq _ (fun _ ↦ hp0.le)
      (fun _ ↦ hlam) hab, augGRRChannel_pairwiseChiSq hp0.le hlam hab]; simp
  · rw [nullRefinedAugGRRChannel_def, nullRefinedAugGRREstimator_def,
      (grrMixtureEstimator_properties hd hn (fun _ ↦ hp0.le) (fun _ ↦ hlam) hr hsum hS_pos x).2.2,
      (augGRREstimator_properties hd hn hp0 hp1 hlam x).2.2, hS]

end CorollariesAndExamples

end Papers.arxiv_2603_18080
