module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humeyra Bodur, Frederik Walter, and Antonia Wachter-Zeh, "Probabilistic GC-Constraints for
Composite DNA", arXiv:2610.09998 (v1), https://arxiv.org/abs/2610.09998. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2610_09998.Defs

/-!
# Global Composition Types, Exact Convolution PMF, and Type-Dependent Compliance

This module formalizes Section III.A (Definition 7, Proposition 8, and Proposition 9) and the
corresponding proofs in Appendix A of H. Bodur, F. Walter, and A. Wachter-Zeh,
*"Probabilistic GC-Constraints for Composite DNA"* (`arXiv:2610.09998v1`):

1. **Sequence types and type-classes** (Definition 7): empirical bin-count vector `seqType`,
   valid composition types `IsCompositionType` and `compositionTypes`, polynomial upper bound
   `card_compositionTypes_le`, and type-class partition `typeClass`, `pairwiseDisjoint_typeClass`,
   `biUnion_typeClass`.
2. **Exact GC count distribution and PMF via iterated binomial convolution** (Proposition 8):
   discrete PMF convolution `pmfConv`, per-bin binomial laws `typeBinomialMeasure` and
   `typeBinomialPMF`, iterated convolutions `iterMeasureConv` and `iterPMFConv`, total GC count
   distribution `typeGCCountMeasure` and PMF `typeGCPMF`, and exact equality on every type-class
   (`gcCountMeasure_eq_typeGCCountMeasure`, `gcCountMeasure_real_singleton_eq_typeGCPMF`).
3. **Type-dependent compliance** (Proposition 9): type-level violation probability
   `typeGCViolationProb` and type-class invariance `compliesProbGC_iff_of_mem_typeClass`.

## Source correspondence

* Section III.A & Appendix A:
  * Definition 7: `seqType`, `IsCompositionType`, `compositionTypes`,
    `card_compositionTypes_le`, `typeClass`, `pairwiseDisjoint_typeClass`, `biUnion_typeClass`.
  * Proposition 8: `pmfConv`, `typeBinomialMeasure`, `typeBinomialPMF`,
    `iterMeasureConv`, `iterPMFConv`, `typeGCCountMeasure`, `typeGCPMF`,
    `gcCountMeasure_eq_typeGCCountMeasure`, `gcCountMeasure_real_singleton_eq_typeGCPMF`.
  * Proposition 9: `typeGCViolationProb`,
    `gcViolationProb_eq_typeGCViolationProb`, `compliesProbGC_iff_of_mem_typeClass`.

## Formalization Notes

None for the results in this module. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_09998

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Nat ProbabilityTheory unitInterval

/-! ### 1. Sequence Types and Type-Classes (Definition 7) -/

/-- The composition type $\mathbf{t}(\mathbf{S}) = (t_0(\mathbf{S}), \dots, t_k(\mathbf{S}))$ of a
composite DNA sequence $\mathbf{S} \in \mathcal{A}_k^n$, where $t_i(\mathbf{S})$ counts the number
of positions $j \in \{0, \dots, n-1\}$ assigned to probability bin $\mathcal{B}_i$. -/
def seqType {k n : ℕ} (S : Fin n → CompositeSymbol k) (i : Fin (k + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (S j).binIndex = i).card

/-- Definitional formula for `seqType`. -/
theorem seqType_def {k n : ℕ} (S : Fin n → CompositeSymbol k) (i : Fin (k + 1)) :
    seqType S i = (Finset.univ.filter fun j : Fin n ↦ (S j).binIndex = i).card := rfl

/-- Pointwise evaluation formula for `seqType`. -/
theorem seqType_apply {k n : ℕ} (S : Fin n → CompositeSymbol k) (i : Fin (k + 1)) :
    seqType S i = (Finset.univ.filter fun j : Fin n ↦ (S j).binIndex = i).card := rfl

/-- The $i$-th component of `seqType S` equals the number of sequence positions whose composite
symbol belongs to probability bin $\mathcal{B}_i$. -/
theorem seqType_eq_card_mem_probabilityBin {k n : ℕ} (S : Fin n → CompositeSymbol k)
    (i : Fin (k + 1)) :
    seqType S i = (Finset.univ.filter fun j : Fin n ↦ S j ∈ probabilityBin k i).card := by
  simp only [seqType_def, mem_probabilityBin]

/-- The bin counts $t_0(\mathbf{S}), \dots, t_k(\mathbf{S})$ of any length-$n$ composite DNA
sequence sum to $n$. -/
@[simp]
theorem sum_seqType {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    ∑ i : Fin (k + 1), seqType S i = n := by
  simp only [seqType_def]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun j : Fin n ↦ (S j).binIndex) (s := Finset.univ) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ _)
  simpa using h.symm

/-- Each individual bin count $t_i(\mathbf{S})$ of a length-$n$ sequence is at most $n$. -/
theorem seqType_le {k n : ℕ} (S : Fin n → CompositeSymbol k) (i : Fin (k + 1)) :
    seqType S i ≤ n :=
  (Finset.single_le_sum (f := seqType S) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
    (sum_seqType S)

/-- A vector $\mathbf{t} = (t_0, \dots, t_k) \in \mathbb{N}^{k+1}$ is a valid length-$n$
composition type at resolution $k$ if $\sum_{i=0}^k t_i = n$. -/
def IsCompositionType (k n : ℕ) (t : Fin (k + 1) → ℕ) : Prop :=
  ∑ i : Fin (k + 1), t i = n

/-- Definitional expansion of `IsCompositionType`. -/
theorem isCompositionType_def (k n : ℕ) (t : Fin (k + 1) → ℕ) :
    IsCompositionType k n t = (∑ i : Fin (k + 1), t i = n) := rfl

@[simp, grind =]
theorem isCompositionType_iff {k n : ℕ} {t : Fin (k + 1) → ℕ} :
    IsCompositionType k n t ↔ ∑ i : Fin (k + 1), t i = n := Iff.rfl

/-- Every component $t_i$ of a valid length-$n$ composition type is at most $n$. -/
theorem IsCompositionType.le {k n : ℕ} {t : Fin (k + 1) → ℕ} (ht : IsCompositionType k n t)
    (i : Fin (k + 1)) :
    t i ≤ n := by
  rw [← ht]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The empirical type `seqType S` of any length-$n$ sequence is a valid length-$n$ composition
type. -/
theorem isCompositionType_seqType {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    IsCompositionType k n (seqType S) :=
  sum_seqType S

/-- The finite set of all length-$n$ composition types $\mathbf{t} = (t_0, \dots, t_k)$ at
resolution $k$. -/
def compositionTypes (k n : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  Finset.univ.piAntidiag n

/-- Definitional formula for `compositionTypes`. -/
theorem compositionTypes_def (k n : ℕ) :
    compositionTypes k n = Finset.univ.piAntidiag n := rfl

@[simp]
theorem mem_compositionTypes {k n : ℕ} {t : Fin (k + 1) → ℕ} :
    t ∈ compositionTypes k n ↔ IsCompositionType k n t := by
  simp [compositionTypes_def, isCompositionType_iff]

/-- The empirical type `seqType S` of any length-$n$ sequence belongs to `compositionTypes k n`. -/
theorem seqType_mem_compositionTypes {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    seqType S ∈ compositionTypes k n :=
  mem_compositionTypes.mpr (isCompositionType_seqType S)

/-- The number of length-$n$ composition types at resolution $k$ is at most $(n + 1)^{k + 1}$. -/
theorem card_compositionTypes_le (k n : ℕ) :
    (compositionTypes k n).card ≤ (n + 1) ^ (k + 1) := by
  let f : (compositionTypes k n) → (Fin (k + 1) → Fin (n + 1)) :=
    fun t i ↦ ⟨t.1 i, Nat.lt_succ_of_le ((mem_compositionTypes.mp t.2).le i)⟩
  have hf : Function.Injective f := by
    intro t₁ t₂ h
    ext i
    exact congrArg Fin.val (congrFun h i)
  calc
    (compositionTypes k n).card = Fintype.card (compositionTypes k n) :=
      (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin (k + 1) → Fin (n + 1)) := Fintype.card_le_of_injective f hf
    _ = (n + 1) ^ (k + 1) := by simp

/-- The type-class $\mathcal{T}_{\mathbf{t}} = \{\mathbf{S} \in \mathcal{A}_k^n :
\mathbf{t}(\mathbf{S}) = \mathbf{t}\}$ of all length-$n$ composite sequences having composition
type $\mathbf{t}$. -/
def typeClass {k n : ℕ} (t : Fin (k + 1) → ℕ) : Finset (Fin n → CompositeSymbol k) :=
  Finset.univ.filter fun S ↦ seqType S = t

/-- Definitional formula for `typeClass`. -/
theorem typeClass_def {k n : ℕ} (t : Fin (k + 1) → ℕ) :
    typeClass (k := k) (n := n) t = Finset.univ.filter fun S ↦ seqType S = t := rfl

@[simp]
theorem mem_typeClass {k n : ℕ} {t : Fin (k + 1) → ℕ} {S : Fin n → CompositeSymbol k} :
    S ∈ typeClass t ↔ seqType S = t := by
  simp [typeClass_def]

/-- Distinct composition types define disjoint type-classes. -/
theorem disjoint_typeClass {k n : ℕ} {t₁ t₂ : Fin (k + 1) → ℕ} (h : t₁ ≠ t₂) :
    Disjoint (typeClass (k := k) (n := n) t₁) (typeClass t₂) := by
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  rw [mem_typeClass] at hS₁ hS₂
  exact h (hS₁.symm.trans hS₂)

/-- The type-classes $\mathcal{T}_{\mathbf{t}}$ over $\mathbf{t} \in \mathrm{compositionTypes}(k,n)$
are pairwise disjoint. -/
theorem pairwiseDisjoint_typeClass (k n : ℕ) :
    ((compositionTypes k n : Finset (Fin (k + 1) → ℕ)) : Set (Fin (k + 1) → ℕ)).PairwiseDisjoint
      (typeClass (k := k) (n := n)) :=
  fun _ _ _ _ hne ↦ disjoint_typeClass hne

/-- The disjoint union of all type-classes $\mathcal{T}_{\mathbf{t}}$ over
$\mathbf{t} \in \mathrm{compositionTypes}(k,n)$ is the entire space $\mathcal{A}_k^n$. -/
theorem biUnion_typeClass (k n : ℕ) :
    (compositionTypes k n).biUnion (typeClass (k := k) (n := n)) = Finset.univ := by
  ext S
  simp only [Finset.mem_biUnion, mem_compositionTypes, mem_typeClass, Finset.mem_univ, iff_true]
  exact ⟨seqType S, isCompositionType_seqType S, rfl⟩

/-- If $\mathbf{t}$ is not a valid length-$n$ composition type, its type-class
$\mathcal{T}_{\mathbf{t}}$ is empty. -/
theorem typeClass_eq_empty_of_not_isCompositionType {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : ¬ IsCompositionType k n t) :
    typeClass (k := k) (n := n) t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_typeClass] at hS
  exact ht (hS ▸ isCompositionType_seqType S)

/-- If $\mathbf{t}$ is not a valid length-$n$ composition type, its type-class has cardinality
$0$. -/
theorem card_typeClass_eq_zero_of_not_isCompositionType {k n : ℕ} {t : Fin (k + 1) → ℕ}
    (ht : ¬ IsCompositionType k n t) :
    (typeClass (k := k) (n := n) t).card = 0 := by
  rw [typeClass_eq_empty_of_not_isCompositionType ht, Finset.card_empty]

/-! ### 2. Exact GC Count Distribution and PMF via Convolution (Proposition 8) -/

/-- Discrete convolution $(f * g)(z) = \sum_{x=0}^z f(x)\,g(z - x)$ of two functions
$f, g : \mathbb{N} \to \mathbb{R}$. -/
def pmfConv (f g : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (z + 1), f x * g (z - x)

/-- Definitional formula for `pmfConv`. -/
theorem pmfConv_def (f g : ℕ → ℝ) (z : ℕ) :
    pmfConv f g z = ∑ x ∈ Finset.range (z + 1), f x * g (z - x) := rfl

@[simp]
theorem pmfConv_apply (f g : ℕ → ℝ) (z : ℕ) :
    pmfConv f g z = ∑ x ∈ Finset.range (z + 1), f x * g (z - x) := rfl

private lemma measureReal_finset_eq_sum {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measureReal_union (Set.disjoint_singleton_left.mpr (by simpa using ha))
        MeasurableSet.of_discrete,
      Finset.sum_insert ha, ih]

/-- For any two finite measures $\mu, \nu$ on $\mathbb{N}$, the real singleton mass of their
additive convolution $\mu * \nu$ at $z \in \mathbb{N}$ is the discrete convolution `pmfConv` of
their singleton masses. -/
theorem measureReal_conv_singleton (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (z : ℕ) :
    (μ ∗ ν).real {z} = pmfConv (fun x ↦ μ.real {x}) (fun y ↦ ν.real {y}) z := by
  rw [Measure.conv, map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete]
  have hpre : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {z} = (Finset.antidiagonal z : Set (ℕ × ℕ)) := by
    ext p; simp [Finset.mem_antidiagonal]
  rw [hpre, measureReal_finset_eq_sum, pmfConv_def,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ μ.real {x} * ν.real {y}) z]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hprod : ({p} : Set (ℕ × ℕ)) = ({p.1} : Set ℕ) ×ˢ ({p.2} : Set ℕ) := by
    ext q; simp [Prod.ext_iff]
  rw [hprod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]

/-- The binomial GC count distribution $Y_i \sim \mathrm{Bin}(t_i, i / k)$ contributed by the
$t_i$ symbols in probability bin $\mathcal{B}_i$ for a sequence of composition type $\mathbf{t}$. -/
noncomputable def typeBinomialMeasure (k : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    Measure ℕ :=
  binomial (t i) (binProbUnit k i)

/-- Definitional formula for `typeBinomialMeasure`. -/
theorem typeBinomialMeasure_def (k : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    typeBinomialMeasure k t i = binomial (t i) (binProbUnit k i) := rfl

/-- The per-bin binomial GC count measure `typeBinomialMeasure k t i` is a probability measure on
$\mathbb{N}$. -/
instance isProbabilityMeasure_typeBinomialMeasure (k : ℕ) (t : Fin (k + 1) → ℕ)
    (i : Fin (k + 1)) :
    IsProbabilityMeasure (typeBinomialMeasure k t i) := by
  rw [typeBinomialMeasure_def]; infer_instance

/-- The probability mass function $f_i(y) = \Pr(Y_i = y)$ of the per-bin binomial GC count
$Y_i \sim \mathrm{Bin}(t_i, i / k)$. -/
noncomputable def typeBinomialPMF (k : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) (y : ℕ) : ℝ :=
  (typeBinomialMeasure k t i).real {y}

/-- Definitional formula for `typeBinomialPMF`. -/
theorem typeBinomialPMF_def (k : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) (y : ℕ) :
    typeBinomialPMF k t i y = (typeBinomialMeasure k t i).real {y} := rfl

@[simp]
theorem typeBinomialPMF_apply (k : ℕ) (t : Fin (k + 1) → ℕ) (i : Fin (k + 1)) (y : ℕ) :
    typeBinomialPMF k t i y = (typeBinomialMeasure k t i).real {y} := rfl

/-- Iterated additive convolution $\mu_0 * \mu_1 * \cdots * \mu_{m-1}$ of a finite tuple of
measures on $\mathbb{N}$. -/
noncomputable def iterMeasureConv : ∀ (m : ℕ), (Fin m → Measure ℕ) → Measure ℕ
  | 0, _ => Measure.dirac 0
  | m + 1, μ => iterMeasureConv m (fun i ↦ μ i.castSucc) ∗ μ (Fin.last m)

@[simp]
theorem iterMeasureConv_zero (μ : Fin 0 → Measure ℕ) :
    iterMeasureConv 0 μ = Measure.dirac 0 := rfl

@[simp]
theorem iterMeasureConv_succ (m : ℕ) (μ : Fin (m + 1) → Measure ℕ) :
    iterMeasureConv (m + 1) μ =
      iterMeasureConv m (fun i ↦ μ i.castSucc) ∗ μ (Fin.last m) := rfl

/-- The iterated convolution of probability measures on $\mathbb{N}$ is a probability measure. -/
instance isProbabilityMeasure_iterMeasureConv (m : ℕ) (μ : Fin m → Measure ℕ)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (iterMeasureConv m μ) := by
  induction m with
  | zero => rw [iterMeasureConv_zero]; infer_instance
  | succ m ih =>
    rw [iterMeasureConv_succ]
    have : IsProbabilityMeasure (iterMeasureConv m (fun i ↦ μ i.castSucc)) :=
      ih (fun i ↦ μ i.castSucc)
    have : IsProbabilityMeasure (μ (Fin.last m)) := hμ (Fin.last m)
    infer_instance

/-- Iterated discrete PMF convolution $f_0 * f_1 * \cdots * f_{m-1}$ of a finite tuple of functions
$\mathbb{N} \to \mathbb{R}$. -/
def iterPMFConv : ∀ (m : ℕ), (Fin m → ℕ → ℝ) → ℕ → ℝ
  | 0, _ => fun z ↦ if z = 0 then 1 else 0
  | m + 1, f => pmfConv (iterPMFConv m (fun i ↦ f i.castSucc)) (f (Fin.last m))

@[simp]
theorem iterPMFConv_zero (f : Fin 0 → ℕ → ℝ) :
    iterPMFConv 0 f = fun z ↦ if z = 0 then 1 else 0 := rfl

@[simp]
theorem iterPMFConv_succ (m : ℕ) (f : Fin (m + 1) → ℕ → ℝ) :
    iterPMFConv (m + 1) f =
      pmfConv (iterPMFConv m (fun i ↦ f i.castSucc)) (f (Fin.last m)) := rfl

/-- The real singleton mass of an iterated measure convolution `iterMeasureConv m μ` equals the
iterated discrete PMF convolution `iterPMFConv m` of the individual singleton masses. -/
theorem iterMeasureConv_real_singleton (m : ℕ) (μ : Fin m → Measure ℕ)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] (z : ℕ) :
    (iterMeasureConv m μ).real {z} = iterPMFConv m (fun i y ↦ (μ i).real {y}) z := by
  induction m generalizing z with
  | zero =>
    rw [iterMeasureConv_zero, iterPMFConv_zero, measureReal_def,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hz : z = 0 <;> simp [hz]
  | succ m ih =>
    rw [iterMeasureConv_succ, iterPMFConv_succ]
    have : IsProbabilityMeasure (iterMeasureConv m (fun i ↦ μ i.castSucc)) :=
      isProbabilityMeasure_iterMeasureConv m (fun i ↦ μ i.castSucc)
    have : IsProbabilityMeasure (μ (Fin.last m)) := hμ (Fin.last m)
    rw [measureReal_conv_singleton]
    simp only [pmfConv_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih (fun i ↦ μ i.castSucc) x]

/-- On $[-1, 1]$, the probability-generating function of an iterated measure convolution
`iterMeasureConv m μ` is the product of the individual probability-generating functions. -/
theorem pgf_iterMeasureConv (m : ℕ) (μ : Fin m → Measure ℕ)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (iterMeasureConv m μ) z = ∏ i : Fin m, pgf id (μ i) z := by
  induction m with
  | zero => rw [iterMeasureConv_zero, Fin.prod_univ_zero, pgf_def]; simp
  | succ m ih =>
    rw [iterMeasureConv_succ]
    have : IsProbabilityMeasure (iterMeasureConv m (fun i ↦ μ i.castSucc)) :=
      isProbabilityMeasure_iterMeasureConv m (fun i ↦ μ i.castSucc)
    have : IsProbabilityMeasure (μ (Fin.last m)) := hμ (Fin.last m)
    rw [Measure.pgf_conv_of_abs_le_one _ _ hz, ih (fun i ↦ μ i.castSucc), Fin.prod_univ_castSucc]

/-- The total physical GC count distribution of a sequence of composition type $\mathbf{t}$,
defined as the iterated convolution of the per-bin binomial laws
$\mathrm{Bin}(t_i, i / k)$ for $i = 0, \dots, k$. -/
noncomputable def typeGCCountMeasure {k : ℕ} (t : Fin (k + 1) → ℕ) : Measure ℕ :=
  iterMeasureConv (k + 1) (typeBinomialMeasure k t)

/-- Definitional formula for `typeGCCountMeasure`. -/
theorem typeGCCountMeasure_def {k : ℕ} (t : Fin (k + 1) → ℕ) :
    typeGCCountMeasure t = iterMeasureConv (k + 1) (typeBinomialMeasure k t) := rfl

/-- The type-level GC count distribution `typeGCCountMeasure t` is a probability measure on
$\mathbb{N}$. -/
instance isProbabilityMeasure_typeGCCountMeasure {k : ℕ} (t : Fin (k + 1) → ℕ) :
    IsProbabilityMeasure (typeGCCountMeasure t) := by
  rw [typeGCCountMeasure_def]; infer_instance

/-- The exact probability mass function $f_Y = f_0 * f_1 * \cdots * f_k$ of the total physical GC
count for a sequence of composition type $\mathbf{t}$, obtained by iterated discrete convolution of
the per-bin binomial PMFs $f_i$. -/
noncomputable def typeGCPMF {k : ℕ} (t : Fin (k + 1) → ℕ) : ℕ → ℝ :=
  iterPMFConv (k + 1) (typeBinomialPMF k t)

/-- Definitional formula for `typeGCPMF`. -/
theorem typeGCPMF_def {k : ℕ} (t : Fin (k + 1) → ℕ) :
    typeGCPMF t = iterPMFConv (k + 1) (typeBinomialPMF k t) := rfl

/-- The real singleton mass of `typeGCCountMeasure t` at $z \in \mathbb{N}$ equals the iterated
discrete convolution `typeGCPMF t z`. -/
@[simp]
theorem typeGCCountMeasure_real_singleton {k : ℕ} (t : Fin (k + 1) → ℕ) (z : ℕ) :
    (typeGCCountMeasure t).real {z} = typeGCPMF t z := by
  rw [typeGCCountMeasure_def, typeGCPMF_def, iterMeasureConv_real_singleton]; rfl

/-- On $[-1, 1]$, the probability-generating function of `typeGCCountMeasure t` is
$\prod_{i=0}^k (1 - \frac{i}{k} + \frac{i}{k} z)^{t_i}$. -/
theorem pgf_typeGCCountMeasure {k : ℕ} (t : Fin (k + 1) → ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (typeGCCountMeasure t) z =
      ∏ i : Fin (k + 1), (1 - (binProbUnit k i : ℝ) + (binProbUnit k i : ℝ) * z) ^ t i := by
  rw [typeGCCountMeasure_def, pgf_iterMeasureConv _ _ hz]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [typeBinomialMeasure_def, pgf_binomial]

/-- The physical GC count measure `gcCountMeasure S` of any composite DNA sequence $\mathbf{S}$
equals the iterated binomial convolution `typeGCCountMeasure (seqType S)` associated with its
composition type. -/
theorem gcCountMeasure_eq_typeGCCountMeasure_seqType {k n : ℕ} (S : Fin n → CompositeSymbol k) :
    gcCountMeasure S = typeGCCountMeasure (seqType S) := by
  apply measure_eq_of_pgf_eqOn
  intro z hz
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  rw [gcCountMeasure_def, pgf_poissonBinomialMeasure, pgf_typeGCCountMeasure _ hz_abs]
  simp only [CompositeSymbol.gcProbUnit_eq_binProbUnit]
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun j : Fin n ↦ (S j).binIndex)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  calc
    ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (S j).binIndex = i),
        (1 - (binProbUnit k (S j).binIndex : ℝ) + (binProbUnit k (S j).binIndex : ℝ) * z) =
      ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ (S j).binIndex = i),
        (1 - (binProbUnit k i : ℝ) + (binProbUnit k i : ℝ) * z) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj; rw [hj.2]
    _ = (1 - (binProbUnit k i : ℝ) + (binProbUnit k i : ℝ) * z) ^ seqType S i := by
      rw [Finset.prod_const, seqType_def]

/-- **Proposition 8 (Exact PMF via Convolution, Measure Form)**: For any sequence
$\mathbf{S} \in \mathcal{T}_{\mathbf{t}}$ of composition type $\mathbf{t}$, the distribution
`gcCountMeasure S` of the total physical GC count $Y$ equals the iterated convolution
`typeGCCountMeasure t` of the per-bin binomial laws $\mathrm{Bin}(t_i, i / k)$. -/
theorem gcCountMeasure_eq_typeGCCountMeasure {k n : ℕ} {t : Fin (k + 1) → ℕ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ typeClass t) :
    gcCountMeasure S = typeGCCountMeasure t := by
  rw [mem_typeClass] at hS
  rw [gcCountMeasure_eq_typeGCCountMeasure_seqType, hS]

/-- **Proposition 8 (Exact PMF via Convolution, PMF Form)**: For any sequence
$\mathbf{S} \in \mathcal{T}_{\mathbf{t}}$ of composition type $\mathbf{t}$, the PMF of its total
physical GC count $Y$ is the iterated discrete convolution $f_0 * f_1 * \cdots * f_k$ of the
per-bin binomial PMFs $f_i$. -/
theorem gcCountMeasure_real_singleton_eq_typeGCPMF {k n : ℕ} {t : Fin (k + 1) → ℕ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ typeClass t) (z : ℕ) :
    (gcCountMeasure S).real {z} = typeGCPMF t z := by
  rw [gcCountMeasure_eq_typeGCCountMeasure hS, typeGCCountMeasure_real_singleton]

/-- The PMF of the total physical GC count of a sequence $\mathbf{S}$ equals the iterated binomial
convolution `typeGCPMF (seqType S)` evaluated at its empirical composition type. -/
theorem gcCountMeasure_real_singleton_eq_typeGCPMF_seqType {k n : ℕ}
    (S : Fin n → CompositeSymbol k) (z : ℕ) :
    (gcCountMeasure S).real {z} = typeGCPMF (seqType S) z :=
  gcCountMeasure_real_singleton_eq_typeGCPMF (mem_typeClass.mpr rfl) z

/-! ### 3. Type-Dependent Compliance (Proposition 9) -/

/-- The GC constraint violation probability $\Pr(Y_{\mathbf{t}} < n\alpha) +
\Pr(Y_{\mathbf{t}} > n\beta)$ associated with a composition type $\mathbf{t}$. -/
noncomputable def typeGCViolationProb {k : ℕ} (n : ℕ) (α β : ℝ) (t : Fin (k + 1) → ℕ) : ℝ :=
  (typeGCCountMeasure t).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} +
    (typeGCCountMeasure t).real {y : ℕ | (n : ℝ) * β < (y : ℝ)}

/-- Definitional formula for `typeGCViolationProb`. -/
theorem typeGCViolationProb_def {k : ℕ} (n : ℕ) (α β : ℝ) (t : Fin (k + 1) → ℕ) :
    typeGCViolationProb n α β t =
      (typeGCCountMeasure t).real {y : ℕ | (y : ℝ) < (n : ℝ) * α} +
        (typeGCCountMeasure t).real {y : ℕ | (n : ℝ) * β < (y : ℝ)} := rfl

/-- The type-level GC violation probability is nonnegative. -/
theorem typeGCViolationProb_nonneg {k : ℕ} (n : ℕ) (α β : ℝ) (t : Fin (k + 1) → ℕ) :
    0 ≤ typeGCViolationProb n α β t :=
  add_nonneg measureReal_nonneg measureReal_nonneg

/-- The GC violation probability of any sequence $\mathbf{S} \in \mathcal{A}_k^n$ equals the
type-level GC violation probability of its composition type `seqType S`. -/
theorem gcViolationProb_eq_typeGCViolationProb_seqType {k n : ℕ} (α β : ℝ)
    (S : Fin n → CompositeSymbol k) :
    gcViolationProb α β S = typeGCViolationProb n α β (seqType S) := by
  rw [gcViolationProb_def, typeGCViolationProb_def, gcCountMeasure_eq_typeGCCountMeasure_seqType]

/-- For any sequence $\mathbf{S} \in \mathcal{T}_{\mathbf{t}}$, its GC violation probability equals
`typeGCViolationProb n α β t`. -/
theorem gcViolationProb_eq_typeGCViolationProb {k n : ℕ} (α β : ℝ) {t : Fin (k + 1) → ℕ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ typeClass t) :
    gcViolationProb α β S = typeGCViolationProb n α β t := by
  rw [mem_typeClass] at hS
  rw [gcViolationProb_eq_typeGCViolationProb_seqType, hS]

/-- A sequence $\mathbf{S} \in \mathcal{A}_k^n$ complies with the global $\epsilon$-probabilistic
GC constraint if and only if the violation probability of its type `seqType S` is at most
$\epsilon$. -/
theorem compliesProbGC_iff_typeGCViolationProb_seqType_le {k n : ℕ} (α β ε : ℝ)
    (S : Fin n → CompositeSymbol k) :
    CompliesProbGC α β ε S ↔ typeGCViolationProb n α β (seqType S) ≤ ε := by
  rw [compliesProbGC_iff, gcViolationProb_eq_typeGCViolationProb_seqType]

/-- A sequence $\mathbf{S} \in \mathcal{T}_{\mathbf{t}}$ complies with the global
$\epsilon$-probabilistic GC constraint if and only if `typeGCViolationProb n α β t ≤ ε`. -/
theorem compliesProbGC_iff_typeGCViolationProb_le {k n : ℕ} (α β ε : ℝ) {t : Fin (k + 1) → ℕ}
    {S : Fin n → CompositeSymbol k} (hS : S ∈ typeClass t) :
    CompliesProbGC α β ε S ↔ typeGCViolationProb n α β t ≤ ε := by
  rw [compliesProbGC_iff, gcViolationProb_eq_typeGCViolationProb α β hS]

/-- **Proposition 9 (Type-Dependent Compliance)**: For any two composite DNA sequences
$\mathbf{S}_1, \mathbf{S}_2 \in \mathcal{T}_{\mathbf{t}}$ belonging to the same type-class,
$\mathbf{S}_1$ complies with the global $\epsilon$-probabilistic GC constraint if and only if
$\mathbf{S}_2$ complies. -/
theorem compliesProbGC_iff_of_mem_typeClass {k n : ℕ} (α β ε : ℝ) {t : Fin (k + 1) → ℕ}
    {S₁ S₂ : Fin n → CompositeSymbol k} (hS₁ : S₁ ∈ typeClass t) (hS₂ : S₂ ∈ typeClass t) :
    CompliesProbGC α β ε S₁ ↔ CompliesProbGC α β ε S₂ := by
  rw [compliesProbGC_iff_typeGCViolationProb_le α β ε hS₁,
    compliesProbGC_iff_typeGCViolationProb_le α β ε hS₂]

end Papers.arxiv_2610_09998
end
